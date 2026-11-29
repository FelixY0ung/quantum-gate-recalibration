"""Construct the feasible candidate and its nominal-channel risk bound."""
from __future__ import annotations

from dataclasses import dataclass
import numpy as np
from common import clip_correction, base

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


def model_loss(model, residual):
    return float(1 - model.process_fidelity(model.unitary(residual, 0.0),
                                            model.target_unitary))


def decide(model, control_basis, mean, covariance, selected, guarded=True):
    drift_estimate = control_basis @ mean
    candidate = clip_correction(drift_estimate)
    weight = model.b.T @ model.b / model.target_unitary.shape[0]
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
