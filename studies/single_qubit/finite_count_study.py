"""Finite-count physical witness for an observation-constrained last guard.

This is a declared one-qubit mechanism experiment, NOT a CCZ benchmark.
Truth is used only to generate counts and independently score the selected
action.  The guard receives counts, known eta, a prior radius, and a fixed
candidate cap.  Ordinary floating-point results are checked separately by
exact rational arithmetic for one concrete count realization.
"""
from __future__ import annotations

from dataclasses import dataclass
from math import asin, atan2, cos, exp, isfinite, log, pi, sin, sqrt
from pathlib import Path
import json
import numpy as np
from scipy.optimize import minimize_scalar


@dataclass(frozen=True)
class Model:
    eta: float = .95
    radius: float = .2
    candidate_cap: float = .04
    delta: float = .05

    def __post_init__(self):
        if not (0 < self.eta <= 1 and 0 < self.radius < 2
                and 0 < self.candidate_cap < pi/2 and 0 < self.delta < 1):
            raise ValueError("Outside the declared theorem domain")

    @property
    def probability_remainder(self):
        return self.eta*self.radius**3/(6*sqrt(2))

    @property
    def h(self):
        return self.eta*self.radius**2/8

    @property
    def q(self):
        return self.eta*sqrt(3)*self.radius**3/4

    @property
    def A(self):
        return self.eta/2-self.h

    @property
    def intrinsic_threshold(self):
        return self.probability_remainder+self.h+self.q

    @property
    def probability_range(self):
        # The prior ball attains both extrema at y=0, z=±min(R, pi/2).
        contrast = self.eta * sin(min(self.radius, pi / 2))
        return (1 - contrast) / 2, (1 + contrast) / 2

    def has_compatible_drift(self, observed, half_width):
        lower, upper = self.probability_range
        return observed - half_width <= upper and observed + half_width >= lower


def probability(theta, eta):
    x, y, z = np.asarray(theta, float)
    return (1+eta*np.sin(z)*np.cos(y))/2


def loss(theta, eta):
    x, y, z = np.asarray(theta, float)
    amplitude = (np.cos(x/2)*np.cos(y/2)*np.cos(z/2)
                 + np.sin(x/2)*np.sin(y/2)*np.sin(z/2))
    return eta*(1-amplitude**2)+3*(1-eta)/4


def constants(k, n, model, epsilon=None):
    if n < 1 or not 0 <= k <= n:
        raise ValueError("Invalid counts")
    standard_width = sqrt(log(2/model.delta)/(2*n))
    eps = standard_width if epsilon is None else float(epsilon)
    if not isfinite(eps) or eps < standard_width:
        raise ValueError("The prescribed half-width must be finite and at least the Hoeffding half-width")
    B = k/n-.5-eps-model.probability_remainder-model.h
    return eps, B


def upper(s, k, n, model, epsilon=None):
    """Analytical bound over prior ball intersected with the Born interval."""
    if not 0 <= s <= model.candidate_cap:
        raise ValueError("Outside candidate ray")
    eps, B = constants(k, n, model, epsilon)
    return model.A*2*sin(s/2)**2-B*sin(s)+model.q*s


def closed_step(k, n, model, epsilon=None, admissible_cap=None):
    """Unique best score on a declared admissible interval, with hold at 0.

    The two original proposal/proxy gates remain a separate contract.  If
    they yield [0,cap], pass that cap; this function never changes a proposal.
    """
    eps, B = constants(k, n, model, epsilon)
    if not model.has_compatible_drift(k / n, eps) or B <= model.q:
        return 0.
    cap = model.candidate_cap if admissible_cap is None else min(
        model.candidate_cap, max(0., float(admissible_cap)))
    raw = atan2(B, model.A)-asin(model.q/sqrt(model.A**2+B**2))
    return min(cap, max(0., raw))


def working_proxy(k, n, model):
    """Declared CSTYLE toy working estimate, not confidence coverage.

    It is used only to demonstrate explicit preservation of both original
    proxy gates.  The safety argument uses the Born interval, not this
    scalar delta-method covariance.  This is not the six-coordinate CCZ
    inference pipeline.
    """
    phat = k/n
    t = float(np.clip((2*phat-1)/model.eta, -.999999, .999999))
    mu = asin(t)
    variance = 4*phat*(1-phat)/(n*model.eta**2*(1-t*t))
    sigma = sqrt(max(0., variance))
    gamma, z95 = 1e-6, 1.6448536269514722
    if mu <= 0:
        cap = 0.
    else:
        a = mu-z95*sigma
        second_cap = a+sqrt(a*a+4*gamma)
        cap = min(model.candidate_cap, 2*mu, second_cap)
    return mu, variance, cap


def proxies_pass(s, mu, variance):
    if s == 0:
        return True
    mean = s*s/4-mu*s/2
    sd = s*sqrt(variance)/2
    return mean < 0 and mean+1.6448536269514722*sd <= 1e-6+1e-16


def summarize(rows):
    gain = np.asarray([r["actual_gain"] for r in rows])
    return {
        "trials": len(rows),
        "accepted": sum(r["s"] > 0 for r in rows),
        "coverage_failures": sum(not r["truth_in_interval"] for r in rows),
        "harmful_executions": int(np.sum(gain < -1e-14)),
        "mean_gain_all_tasks": float(gain.mean()),
        "mean_certified_gain_all_tasks": float(np.mean([r["certified_gain"] for r in rows])),
        "mean_s_all_tasks": float(np.mean([r["s"] for r in rows])),
        "prior_only_accepted": 0,
        "prior_only_gain": 0.,
    }


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path, help="Directory for regenerated files")
    out = parser.parse_args().out
    if out.resolve() == Path(__file__).resolve().parent / "data":
        parser.error("Choose an output directory distinct from the archived inputs.")
    out.mkdir(parents=True, exist_ok=True)
    model = Model()
    # One predeclared realization.  There is no seed scan or count selection.
    witness_seed, witness_n = 20261021, 10000
    witness_truth = np.array([0., 0., .1])
    witness_p = float(probability(witness_truth, model.eta))
    witness_k = int(np.random.default_rng(witness_seed).binomial(witness_n, witness_p))
    rational_epsilon = .014  # 2 exp(-2*10000*.014^2) < .05, verified exactly.
    witness_s = closed_step(witness_k, witness_n, model, rational_epsilon)
    witness_u = upper(witness_s, witness_k, witness_n, model, rational_epsilon)
    witness_mu, witness_var, witness_proxy_cap = working_proxy(witness_k, witness_n, model)
    witness_gain = float(loss(witness_truth, model.eta)
                         - loss(witness_truth-[0, 0, witness_s], model.eta))
    assert witness_s > 0 and witness_u < 0
    assert witness_s <= witness_proxy_cap and proxies_pass(witness_s, witness_mu, witness_var)
    diff = witness_p-.5-model.intrinsic_threshold
    n_sufficient = 2*log(2/model.delta)/(diff*diff)
    witness = {
        "seed": witness_seed, "n": witness_n, "k": witness_k,
        "truth_for_generation_and_scoring_only": witness_truth.tolist(),
        "true_probability": witness_p, "epsilon": rational_epsilon,
        "hoeffding_failure_upper": 2*exp(-2*witness_n*rational_epsilon**2),
        "theta_prior_radius": model.radius, "eta": model.eta,
        "candidate_cap": model.candidate_cap,
        "s": witness_s, "alpha": witness_s/model.candidate_cap,
        "working_upper": witness_u, "actual_gain": witness_gain,
        "prior_zero_point_loss_increase": model.eta*sin(witness_s/2)**2,
        "prior_only_nonzero_acceptance_impossible": True,
        "original_toy_proxies_pass": proxies_pass(witness_s, witness_mu, witness_var),
        "probability_remainder": model.probability_remainder,
        "paired_remainder_slope": model.q, "quadratic_support_coefficient": model.h,
        "intrinsic_threshold": model.intrinsic_threshold,
        "sufficient_n_for_acceptance_on_coverage_event": n_sufficient,
    }
    (out/"witness.json").write_text(json.dumps(witness, indent=2)+"\n")

    budgets = [512, 1024, 2048, 4096, 10000]
    states = {"positive_axis": [0., 0., .1],
              "positive_off_axis": [.08, .06, .1],
              "zero_drift": [0., 0., 0.],
              "negative_axis": [0., 0., -.1]}
    repetitions = 512
    rows, summary, formula_errors = [], {}, []
    rng = np.random.default_rng(20861021)
    for name, theta_list in states.items():
        theta = np.asarray(theta_list)
        assert np.linalg.norm(theta) < model.radius
        p = float(probability(theta, model.eta))
        summary[name] = {}
        for n in budgets:
            block = []
            for repetition, k_np in enumerate(rng.binomial(n, p, size=repetitions)):
                k = int(k_np)
                eps, B = constants(k, n, model)
                mu, variance, cap = working_proxy(k, n, model)
                s = closed_step(k, n, model, admissible_cap=cap)
                if not proxies_pass(s, mu, variance):
                    raise AssertionError("The declared original proxy gates were bypassed")
                value = upper(s, k, n, model)
                if s == 0:
                    value = 0.
                assert s == 0 or value < 0
                gain = float(loss(theta, model.eta)-loss(theta-[0., 0., s], model.eta))
                inside = abs(k/n-p) <= eps
                # The theorem permits a harmful execution only on failure of
                # the declared simultaneous event.  This checks actual losses.
                assert not (inside and s > 0 and gain < -1e-12)
                row = {"scenario": name, "n": n, "repetition": repetition,
                       "k": k, "s": s, "alpha": s/model.candidate_cap,
                       "upper": value, "certified_gain": max(0., -value),
                       "actual_gain": gain, "truth_in_interval": inside,
                       "proxy_cap": cap, "B": B}
                block.append(row)
                rows.append(row)
            summary[name][str(n)] = summarize(block)
            # Independent scalar numerical minimization is a check of the
            # closed formula, not an input to action selection.
            for row in block[:3]:
                k, cap = row["k"], row["proxy_cap"]
                half_width, _ = constants(k, n, model)
                if cap > 0 and model.has_compatible_drift(k / n, half_width):
                    res = minimize_scalar(lambda s: upper(s, k, n, model),
                                          bounds=(0., cap), method="bounded",
                                          options={"xatol": 1e-14})
                    numerical_min = min(0., upper(cap, k, n, model), res.fun)
                    formula_errors.append(abs(row["upper"]-numerical_min))
    (out/"counts.jsonl").write_text("".join(json.dumps(r, sort_keys=True)+"\n" for r in rows))
    result = {
        "status": "constructed_finite_count_mechanism_study_not_CCZ",
        "fixed_seed": 20861021, "trials_per_cell": repetitions,
        "independent_count_draws": len(rows), "known_model": model.__dict__,
        "states_for_generation_and_scoring": states, "summary": summary,
        "closed_formula_max_score_error_against_scalar_minimizer": max(formula_errors),
        "original_proxy_violations": 0,
        "safety_on_coverage_event_violations": 0,
        "selection_uses_truth": False,
        "performance_is_not_a_new_CCZ_confirmation": True,
    }
    (out/"summary.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"witness": witness, "summary": summary,
                      "formula_max_error": max(formula_errors)}, indent=2))


if __name__ == "__main__":
    main()
