"""Additional candidate built only from the measured posterior and nominal model."""

import numpy as np
from scipy.optimize import minimize


from env import MODEL, read
from target_fallback import nominal_coefficients
from common import base

SETTINGS = read(MODEL.parent / "data" / "scenario_protocol.json")["optimization"]


def joint_candidate(mu, covariance):
    gradient, hessian, weights = nominal_coefficients()
    settings = SETTINGS
    risk_z = base.RISK_Z
    hessian = (hessian + hessian.T) / 2
    # The last coordinate is a measurement frame; its channel weight is exactly zero.
    assert np.all(weights[6] == 0) and np.all(weights[:, 6] == 0)
    weights = weights[:6, :6]
    mean = np.asarray(mu[:6])
    cov = np.asarray(covariance[:6, :6])
    linear = gradient + hessian @ mean
    target_variance = hessian @ cov @ hessian
    channel_variance = weights @ cov @ weights
    cap = settings["max_physical_norm"]
    scale = settings["target_objective_scale"]
    tol = settings["channel_upper_cap"]
    slack = settings["numerical_interior"]

    def sd_grad(c, variance):
        v = variance @ c
        sd = np.sqrt(max(float(c @ v), 0.0))
        return sd, v / sd if sd > 1e-19 else np.zeros_like(c)

    def target(u):
        c = cap * u
        sd, grad = sd_grad(c, target_variance)
        val = 0.5 * c @ hessian @ c - linear @ c + risk_z * sd
        jac = hessian @ c - linear + risk_z * grad
        return scale * val, scale * cap * jac

    def channel(u):
        c = cap * u
        mean_change = c @ weights @ c - 2 * mean @ weights @ c
        mean_gradient = 2 * weights @ (c - mean)
        sd, grad = sd_grad(c, channel_variance)
        upper = mean_change + 2 * risk_z * sd
        upper_gradient = mean_gradient + 2 * risk_z * grad
        vals = np.array(
            [1.0 - u @ u, scale * (-slack - mean_change), scale * (tol - slack - upper)]
        )
        jac = np.vstack(
            [-2 * u, -scale * cap * mean_gradient, -scale * cap * upper_gradient]
        )
        return vals, jac

    direction = mean / max(np.linalg.norm(mean), cap)
    options = {"maxiter": settings["slsqp_iterations"], "ftol": settings["slsqp_ftol"]}
    admissible = [(0.0, np.zeros(6))]
    attempts = []
    for fraction in settings["feasible_start_fractions"]:
        start = fraction * direction
        fit = minimize(
            target,
            start,
            method="SLSQP",
            jac=True,
            bounds=[(-1.0, 1.0)] * 6,
            constraints=[
                {
                    "type": "ineq",
                    "fun": lambda u: channel(u)[0],
                    "jac": lambda u: channel(u)[1],
                }
            ],
            options=options,
        )
        u = np.asarray(fit.x)
        valid = bool(np.isfinite(u).all() and np.linalg.norm(u) <= 1.0 + 1e-8)
        if valid:
            u = u / max(1.0, np.linalg.norm(u))
            vals, _ = channel(u)
            valid = bool(np.min(vals[1:]) >= -0.5 * scale * slack)
        if valid:
            admissible.append((float(target(u)[0]), u.copy()))
        attempts.append(
            dict(
                success=bool(fit.success),
                status=int(fit.status),
                iterations=int(fit.nit),
                feasible=valid,
            )
        )
    value, u = min(admissible, key=lambda pair: pair[0])
    if value >= 0:
        return np.zeros(7), dict(quadratic_upper=0.0, attempts=attempts)
    return np.r_[
        cap * u, np.clip(mu[6], -settings["boundary_limit"], settings["boundary_limit"])
    ], dict(quadratic_upper=value / scale, attempts=attempts)
