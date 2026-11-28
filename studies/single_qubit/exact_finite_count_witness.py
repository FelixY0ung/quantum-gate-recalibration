"""Standard-library exact rational audit of the recorded finite-count case.

This encloses mathematical constants and the actual selected score.  It does
not claim that binary floating-point routines certify the original CCZ plant.
The analytic theorem in the report supplies the uniform Born / loss bounds.
"""
from fractions import Fraction as F
from math import factorial, isqrt
from pathlib import Path
import json


def point(x):
    x = F(x)
    return x, x


def add(a, b): return a[0]+b[0], a[1]+b[1]
def neg(a): return -a[1], -a[0]
def sub(a, b): return add(a, neg(b))


def mul(a, b):
    vals = [x*y for x in a for y in b]
    return min(vals), max(vals)


def scale(a, q): return mul(a, point(q))


def trig(kind, x):
    x = F(x)
    assert 0 <= x <= 1 and kind in ("sin", "cos")
    total = F(0)
    for j in range(26):
        power = 2*j+(kind == "sin")
        total += (-1)**j*x**power/factorial(power)
        if j == 24:
            hi = total
    return total, hi


def exp_minus(x):
    x = F(x)
    assert 0 <= x <= 1
    total = F(0)
    for j in range(34):
        total += (-x)**j/factorial(j)
        if j == 32:
            hi = total
    return total, hi


def sqrt_int(n):
    den = 10**80
    a = isqrt(n*den*den)
    assert a*a <= n*den*den < (a+1)*(a+1)
    return F(a, den), F(a+1, den)


def decimal_out(q, places, up):
    scale10 = 10**places
    n = q.numerator*scale10
    k = -((-n)//q.denominator) if up else n//q.denominator
    sign = "-" if k < 0 else ""
    k = abs(k)
    return f"{sign}{k//scale10}.{k%scale10:0{places}d}"


def enclosure(a):
    return {"lower": decimal_out(a[0], 35, False),
            "upper": decimal_out(a[1], 35, True)}


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path, help="Directory for regenerated files")
    archived = Path(__file__).resolve().parent / "data"
    parser.add_argument("--witness", type=Path, default=archived / "witness.json",
                        help="Floating-point witness to verify (default: archived realization)")
    args = parser.parse_args()
    output = args.out
    if output.resolve() == archived:
        parser.error("Choose an output directory distinct from the archived inputs.")
    output.mkdir(parents=True, exist_ok=True)
    witness = json.loads(args.witness.read_text(encoding="utf-8"))
    n, k = int(witness["n"]), int(witness["k"])
    eta, R, eps, s = F(".95"), F(".2"), F(".014"), F(".04")
    assert n == 10000 and k == 5446 and witness["seed"] == 20261021
    assert all(F(str(witness[key])) == value for key, value in
               (("eta", eta), ("theta_prior_radius", R), ("epsilon", eps),
                ("s", s), ("candidate_cap", s)))
    rho_p = scale(sqrt_int(2), eta*R**3/12)
    q = scale(sqrt_int(3), eta*R**3/4)
    h = eta*R**2/8
    A = eta/2-h
    B = sub(point(F(k, n)-F(1, 2)-eps-h), rho_p)
    sn, cs = trig("sin", s), trig("cos", s)
    score = add(sub(scale(sub(point(1), cs), A), mul(B, sn)), scale(q, s))
    derivative_at_cap = add(sub(scale(sn, A), mul(B, cs)), q)
    actual_gain = scale(mul(trig("sin", s/2), trig("sin", F(".1")-s/2)), eta)
    zero_harm = scale(sub(point(1), cs), eta/2)
    true_p = add(point(F(1, 2)), scale(trig("sin", F(".1")), eta/2))
    lower_slack = sub(true_p, point(F(k, n)-eps))
    upper_slack = sub(point(F(k, n)+eps), true_p)
    # 2 exp(-3.92) = 2 [exp(-.98)]^4.  Alternating terms decrease.
    fail_one = exp_minus(F(".98"))
    fail_two = mul(fail_one, fail_one)
    failure = scale(mul(fail_two, fail_two), 2)
    checks = {
        "confidence_failure_strictly_below_point05": failure[1] < F(".05"),
        "candidate_satisfies_slope_acceptance_threshold": sub(B, q)[0] > 0,
        "certificate_strictly_negative": score[1] < 0,
        "score_decreasing_at_cap_so_cap_is_optimum": derivative_at_cap[1] < 0,
        "truth_inside_observation_interval": lower_slack[0] > 0 and upper_slack[0] > 0,
        "truth_actual_improvement_positive": actual_gain[0] > 0,
        "zero_drift_is_harmed_by_this_step": zero_harm[0] > 0,
        "prior_domain_full_dimensional": R > 0,
        # asin(t)>=t, sqrt(1-t^2)>.99, and 4*p*(1-p)<=1 give
        # mu-z95*sigma >= t-1.645/(100*eta*.99) > s/2.
        "both_declared_toy_proxies_strictly_pass": (
            (2*F(k, n)-1)/eta-F("1.645")/(100*eta*F(".99")) > s/2
            and 0 < (2*F(k, n)-1)/eta < F(".1")),
    }
    assert all(checks.values()), checks
    result = {"method": "Fraction, alternating sin/cos/exp, integer square roots",
              "count_source": "First fixed-seed draw in finite_count_study.py; no scan",
              "counts": {"n": n, "k": k, "seed": 20261021},
              "checks": checks,
              "enclosures": {"certificate_score": enclosure(score),
                             "actual_gain_at_declared_truth": enclosure(actual_gain),
                             "prior_zero_harm": enclosure(zero_harm),
                             "confidence_failure_upper_expression": enclosure(failure),
                             "score_derivative_at_cap": enclosure(derivative_at_cap),
                             "truth_lower_interval_slack": enclosure(lower_slack),
                             "truth_upper_interval_slack": enclosure(upper_slack)}}
    (output/"exact_witness.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
