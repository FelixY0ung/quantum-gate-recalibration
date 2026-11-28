"""Kernel-conditioned gate repair from finite-shot diagnostic and Pauli data.

This module is deployable: it receives only an instrument, a public nominal
model, and a resource budget. Hidden drift and true fidelity are never inputs.
"""
from __future__ import annotations

from dataclasses import dataclass
import numpy as np
from scipy.linalg import block_diag

from common import physical_family_basis, clip_correction, base
from design import select, greedy_d_opt

PHASE_SHOTS = 512
PAULI_SHOTS = 120_000
PAULI_COUNT = 12
PRIOR_PHYSICAL_STD = 0.02
PRIOR_BOUNDARY_STD = 0.02 / np.sqrt(3)


@dataclass(frozen=True)
class Decision:
    correction: np.ndarray
    candidate: np.ndarray
    action: str
    risk_mean: float
    risk_upper: float
    model_gain: float
    physical_coefficient_norm: float
    posterior_gate_variance: float
    selected: np.ndarray


def design_indices(model, family, kind):
    if kind == "split":
        return select(model, family, PAULI_SHOTS, visible_count=5, null_count=7)
    if kind == "full_d_opt":
        response = model.full_rows @ family
        return np.asarray(greedy_d_opt(response, PAULI_COUNT, PAULI_SHOTS), int)
    if kind == "gate_risk":
        response = model.full_rows @ family
        covariance = PRIOR_PHYSICAL_STD**2 * np.eye(family.shape[1])
        weight = family.T @ model.b.T @ model.b @ family / model.nominal_unitary.shape[0]
        forbidden = set()
        output = []
        for _ in range(PAULI_COUNT):
            projected = response @ covariance
            numerator = np.einsum("ij,jk,ik->i", projected, weight, projected)
            denominator = np.einsum("ij,ij->i", projected, response) + 1 / PAULI_SHOTS
            score = numerator / denominator
            if forbidden:
                score[np.fromiter(forbidden, dtype=int)] = -np.inf
            index = int(np.argmax(score))
            output.append(index)
            forbidden.add(index)
            h = response[index]
            ch = covariance @ h
            covariance -= np.outer(ch, ch) / (h @ ch + 1 / PAULI_SHOTS)
            covariance = .5 * (covariance + covariance.T)
        return np.asarray(output, int)
    raise ValueError(kind)


def posterior(model, family, selected, diagnostic, pauli):
    boundary = np.zeros((model.dimension, 1))
    boundary[-1, 0] = 1
    control_basis = np.column_stack((family, boundary))
    response = np.vstack((model.a @ control_basis,
                          model.full_rows[selected] @ control_basis))
    observations = np.concatenate((diagnostic,
                                   pauli - model.nominal_expectations[selected]))
    prior = np.diag([PRIOR_PHYSICAL_STD**2] * family.shape[1] +
                    [PRIOR_BOUNDARY_STD**2])
    noise = block_diag(base.diagnostic_noise_covariance(model.name, PHASE_SHOTS),
                       np.eye(len(selected)) / PAULI_SHOTS)
    innovation = response @ prior @ response.T + noise
    gain = prior @ response.T @ np.linalg.solve(innovation, np.eye(len(innovation)))
    mean = gain @ observations
    covariance = prior - gain @ response @ prior
    covariance = .5 * (covariance + covariance.T)
    assert np.isfinite(mean).all() and np.isfinite(covariance).all()
    return control_basis, mean, covariance


def model_loss(model, residual):
    return float(1 - model.process_fidelity(model.unitary(residual, 0.0),
                                            model.target_unitary))


def decide(model, control_basis, mean, covariance, selected, guarded=True):
    drift_estimate = control_basis @ mean
    candidate = clip_correction(drift_estimate)
    weight = model.b.T @ model.b / model.nominal_unitary.shape[0]
    posterior_cov = control_basis @ covariance @ control_basis.T
    risk_mean = float(candidate @ weight @ candidate - 2 * drift_estimate @ weight @ candidate)
    risk_sd = float(2 * np.sqrt(max(candidate @ weight @ posterior_cov @ weight @ candidate, 0.0)))
    risk_upper = risk_mean + base.RISK_Z * risk_sd
    before = model_loss(model, drift_estimate)
    after = model_loss(model, drift_estimate - candidate)
    gain = before - after
    if guarded and (risk_mean >= 0 or risk_upper > base.RISK_TOLERANCE or gain <= 0):
        correction, action = np.zeros(model.dimension), "risk_stop"
    else:
        correction, action = candidate, "deploy"
    assert np.linalg.norm(correction[:-1]) <= base.PHYSICAL_CAP + 1e-12
    assert abs(correction[-1]) <= base.BOUNDARY_CAP + 1e-12
    return Decision(correction, candidate, action, risk_mean, risk_upper, gain,
                    float(np.linalg.norm(mean[:-1])),
                    float(np.trace(weight @ posterior_cov)), selected)


def run(instrument, model, design_kind: str, guarded: bool = True):
    family = physical_family_basis(model)
    selected = design_indices(model, family, design_kind)
    diagnostic = instrument.phase_diagnostic(np.zeros(model.dimension), PHASE_SHOTS)
    pauli = instrument.pauli(np.zeros(model.dimension), selected, PAULI_SHOTS)
    control_basis, mean, covariance = posterior(model, family, selected, diagnostic, pauli)
    decision = decide(model, control_basis, mean, covariance, selected, guarded)
    return decision
