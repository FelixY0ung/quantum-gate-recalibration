"""Second CCZ candidate from the same seven-coordinate estimate as the first."""
from functools import lru_cache

import numpy as np
from scipy.optimize import minimize

from common import base
from env import MODEL, read


@lru_cache(maxsize=1)
def nominal_coefficients():
    values = read(MODEL / 'target_taylor.json')
    return tuple(np.asarray(values[k]) for k in ('gradient', 'hessian', 'W'))


def fallback_candidate(mean, covariance):
    target_gradient, hessian, _ = nominal_coefficients()
    linear = target_gradient + hessian @ mean[:6]
    hessian = (hessian + hessian.T) / 2
    risk = hessian @ covariance[:6, :6] @ hessian
    cap = base.PHYSICAL_CAP

    def objective(u):
        c = cap * u
        sd = np.sqrt(max(c @ risk @ c, 0.0))
        return 1e6 * (0.5 * c @ hessian @ c - linear @ c + base.RISK_Z * sd)

    def jacobian(u):
        c = cap * u
        sd = np.sqrt(max(c @ risk @ c, 0.0))
        gradient = hessian @ c - linear
        if sd > 1e-15:
            gradient += base.RISK_Z * (risk @ c) / sd
        return 1e6 * cap * gradient

    projected = mean[:6] * min(1.0, cap / max(np.linalg.norm(mean[:6]), 1e-30))
    starts = [np.zeros(6), projected / cap, linear / max(np.linalg.norm(linear), 1e-30)]
    constraint = {'type': 'ineq', 'fun': lambda u: 1.0 - u @ u, 'jac': lambda u: -2 * u}
    candidates = [(0.0, np.zeros(6))]
    for start in starts:
        fit = minimize(objective, start, jac=jacobian, method='SLSQP',
                       constraints=[constraint], bounds=[(-1.0, 1.0)] * 6,
                       options={'ftol': 1e-10, 'maxiter': 300})
        u = np.asarray(fit.x)
        norm = np.linalg.norm(u)
        if np.isfinite(u).all() and norm <= 1.0 + 1e-7:
            u *= min(1.0, 1.0 / max(norm, 1e-30))
            candidates.append((objective(u), u))
    best_value, best = min(candidates, key=lambda entry: entry[0])
    if best_value >= -1e-9:
        return np.zeros(7)
    return np.r_[cap * best, np.clip(mean[6], -base.BOUNDARY_CAP, base.BOUNDARY_CAP)]


def channel_check(mean, covariance, candidate, weight):
    change = candidate @ weight @ candidate - 2 * mean @ weight @ candidate
    sd = 2 * np.sqrt(max(0.0, candidate @ weight @ covariance @ weight @ candidate))
    upper = change + base.RISK_Z * sd
    return change, upper, bool(change < 0.0 and upper <= base.RISK_TOLERANCE)
