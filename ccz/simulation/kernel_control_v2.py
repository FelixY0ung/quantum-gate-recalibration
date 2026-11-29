"""Direct ideal-target chance guard for the fixed gate-risk measurement arm."""
from __future__ import annotations

from dataclasses import dataclass
import numpy as np

from common import base
import kernel_control as v1

FD_STEP = 0.001


@dataclass(frozen=True)
class DecisionV2:
    correction: np.ndarray
    candidate: np.ndarray
    action: str
    quadratic_risk_upper: float
    target_change_mean: float
    target_change_sd: float
    target_change_upper: float
    selected: np.ndarray
    posterior_mean: np.ndarray
    posterior_covariance: np.ndarray


def target_change(model, basis, coefficients, candidate):
    physical = basis @ coefficients
    return v1.model_loss(model, physical - candidate) - v1.model_loss(model, physical)


def target_screen(model, basis, mean, covariance, candidate):
    change = target_change(model, basis, mean, candidate)
    gradient = np.empty(len(mean))
    for i in range(len(mean)):
        displacement = np.zeros(len(mean))
        displacement[i] = FD_STEP
        gradient[i] = (target_change(model, basis, mean + displacement, candidate) -
                       target_change(model, basis, mean - displacement, candidate)) / (2 * FD_STEP)
    sd = float(np.sqrt(max(gradient @ covariance @ gradient, 0.0)))
    upper = change + base.RISK_Z * sd
    return change, sd, upper


def decide(model, basis, mean, covariance, selected):
    initial = v1.decide(model, basis, mean, covariance, selected, guarded=False)
    candidate = initial.candidate
    change, sd, upper = target_screen(model, basis, mean, covariance, candidate)
    if initial.risk_mean < 0 and initial.risk_upper <= base.RISK_TOLERANCE and upper < 0:
        correction, action = candidate.copy(), "deploy"
    else:
        correction, action = np.zeros(model.dimension), "chance_stop"
    return DecisionV2(correction, candidate, action, initial.risk_upper,
                      change, sd, upper, selected, mean, covariance)
