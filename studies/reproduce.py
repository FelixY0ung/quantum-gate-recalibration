"""Recalculate the data behind Figs. 1(b-d), 2, 3, 5 and Table I."""
import argparse
import csv
import gzip
import json
from collections import defaultdict
from pathlib import Path

import numpy as np
from scipy.linalg import block_diag, null_space

from single_qubit import finite_count_study as finite


HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
SINGLE = HERE / "single_qubit" / "data"
KINDS = ("kernel_qr", "full_response_qr", "gate_weighted")
SHOTS_PER_BATCH = 10_000


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def read_csv(name):
    with (DATA / name).open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream))


def check_gates():
    witness = read_json(DATA / "figure1_witness.json")
    ranks = {}
    for gate in ("three_qubit_ccz", "two_qubit_cz"):
        with np.load(DATA / f"{gate}_responses.npz", allow_pickle=False) as geometry:
            a, b = geometry["A"], geometry["B"]
            spectrum = np.linalg.svd(b @ null_space(a, rcond=1e-10), compute_uv=False)
            ranks[gate] = {
                "diagnostic_rank": int(np.linalg.matrix_rank(a, tol=1e-8)),
                "hidden_rank": int(np.sum(spectrum > max(1e-8, 1e-10 * spectrum[0]))),
            }
            if gate == "three_qubit_ccz":
                ccz_spectrum = spectrum
                params = np.append(witness["direction"], 0.0)
                assert np.linalg.norm(a @ params) < 1e-10
                gate_norm = np.linalg.norm(b @ params)
                for r in witness["nullspace_rows"]:
                    expected = (r["amplitude"] * gate_norm)**2 / 8
                    np.testing.assert_allclose(expected, r["quadratic_prediction"], rtol=1e-10)
                curves, endpoints = posterior_curves(geometry)
    assert [r["hidden_rank"] for r in ranks.values()] == [251, 6]
    assert all(r["diagnostic_rank"] == 2 for r in ranks.values())
    with np.load(DATA / "unitary_ccz_responses.npz", allow_pickle=False) as reference:
        a, b = reference["A"], reference["B"]
        # The zero-dissipation study uses a Lie-coordinate gate Jacobian and a fixed rank tolerance.
        spectrum = np.linalg.svd(b @ null_space(a), compute_uv=False)
        ranks["unitary_ccz"] = {"diagnostic_rank": int(np.linalg.matrix_rank(a, tol=1e-9)),
                                "hidden_rank": int(np.count_nonzero(spectrum > 1e-9))}
    assert ranks["unitary_ccz"] == {"diagnostic_rank": 2, "hidden_rank": 62}
    for kind, setting_count in zip(KINDS, (8, 8, 4)):
        endpoint = endpoints[kind]
        assert endpoint["settings"] == setting_count and endpoint["batches"] == 36
        assert endpoint["supplemental_shots"] == 360_000 and endpoint["ccz_calls"] == 1_440_000
    np.testing.assert_allclose([curves[k][-1] for k in KINDS], [0.437, 0.442, 0.411], atol=0.0005, rtol=0)
    rows = sorted(witness["nullspace_rows"], key=lambda r: r["amplitude"])
    witness_distances = {str(r["amplitude"]): r["nominal_channel_distance"] for r in (rows[0], rows[-1])}
    return witness, ccz_spectrum, curves, {"ranks": ranks, "witness_D0_at_endpoints": witness_distances,
                                           "normalized_variance": curves, "design_endpoints": endpoints}


def posterior_curves(geometry):
    def variance(indices, shots):
        h = np.vstack([a, *responses[indices]])
        noise = block_diag(rdiag, *[covariances[i] / n for i, n in zip(indices, shots)])
        gain = np.linalg.solve(h @ prior @ h.T + noise, h @ prior).T
        posterior = prior - gain @ h @ prior
        return np.trace(weight @ ((posterior + posterior.T) / 2))

    a, b, rdiag = (geometry[k] for k in ("A", "B", "Rdiag"))
    weight = b.T @ b / 8
    prior = np.diag(geometry["prior_variances"])
    settings = read_csv("figure2_selected_settings.csv")
    np.testing.assert_array_equal([int(r["source_setting_index"]) for r in settings],
                                  geometry["source_setting_indices"])
    responses, covariances = geometry["response"], geometry["covariance"]
    phi0 = variance([], [])
    curves = {}
    endpoints = {}
    depths = np.array([int(row["depth"]) for row in settings])
    for kind in KINDS:
        shots = np.array([int(row[kind + "_shots"]) for row in settings])
        assert np.all(shots >= 0) and np.all(shots % SHOTS_PER_BATCH == 0)
        support = np.flatnonzero(shots)
        curves[kind] = [1.0]
        for n in range(1, len(support) + 1):
            indices = support[:n]
            curves[kind].append(float(variance(indices, shots[indices]) / phi0))
        endpoints[kind] = {"settings": len(support), "batches": int(shots.sum() // SHOTS_PER_BATCH),
                           "supplemental_shots": int(shots.sum()), "ccz_calls": int(shots @ depths),
                           "normalized_variance": curves[kind][-1]}
    return curves, endpoints


def mechanism():
    dev = read_csv("figure3_development.csv")
    ref = read_csv("figure3_reference.csv")
    by_seed = defaultdict(list)
    for r in dev:
        accepted = int(r["deployed"])
        before = float(r["loss_before"])
        full = float(r["candidate_loss"]) if accepted else before
        visible = float(r["visible_candidate_loss"]) if accepted else before
        np.testing.assert_allclose(full, float(r["deployed_loss"]), rtol=0, atol=1e-15)
        by_seed[int(r["seed"])].append([visible, full])
    assert len(by_seed) == 32 and all(len(pair) == 2 for pair in by_seed.values())
    paired = np.array([np.mean(tasks, axis=0) for tasks in by_seed.values()])
    upper = np.array([float(r["posterior_upper_change"]) for r in ref])
    delta = np.array([float(r["candidate_loss"]) - float(r["loss_before"]) for r in ref])
    accepted = np.array([bool(int(r["deployed"])) for r in ref])
    assert len(ref) == 40 and len({r["seed"] for r in ref}) == 20
    assert int(accepted.sum()) == 21 and np.all(delta[accepted] < 0)
    return paired, (upper, delta, accepted), {
        "development_tasks": len(dev), "development_seeds": len(by_seed),
        "visible_and_full_mean_target_losses": paired.mean(axis=0).tolist(),
        "reference_updates": int(accepted.sum()), "reference_holds": int((~accepted).sum()),
        "beneficial_held_candidates": int(np.sum(delta[~accepted] < 0)),
    }


def table1():
    inference = read_csv("table1_inference.csv")
    out = {}
    for estimator in ("plug_in", "joint_bayes", "sequential_bayes"):
        rows = [r for r in inference if r["estimator"] == estimator]
        assert len(rows) == 40 and len({r["seed"] for r in rows}) == 20
        out[estimator] = {name: float(np.mean([float(r[field]) for r in rows]))
                          for name, field in (("D0", "post_infidelity"), ("target_loss", "post_target_infidelity"))}
    out["sequential_vs_joint_max_abs_difference"] = {
        field: max(abs(float(r[field])) for r in inference if r["estimator"] == "sequential_bayes")
        for field in ("mean_difference_from_joint", "covariance_difference_from_joint")
    }
    assert max(out["sequential_vs_joint_max_abs_difference"].values()) < 1e-15
    np.testing.assert_allclose(list(out["joint_bayes"].values()), list(out["sequential_bayes"].values()),
                               rtol=0, atol=1e-15)
    rows = read_csv("table1_deployments.csv")
    for model, baseline, seed in (("three_qubit_ccz", "no_update", 2026091974),
                                  ("two_qubit_cz", "original_only_guarded", 2026092975)):
        pairs = defaultdict(dict)
        for r in rows:
            if r["model"] == model:
                pairs[(int(r["seed"]), r["scenario"])][r["method"]] = r
        clustered = defaultdict(list)
        values = []
        harms = [0, 0]
        for (s, _), methods in sorted(pairs.items()):
            base, qr = methods[baseline], methods["full_response_qr_guarded"]
            a, b = float(base["nominal_distance_deployed"]), float(qr["nominal_distance_deployed"])
            values.append((a, b))
            clustered[s].append(b - a)
            harms[0] += b - float(qr["nominal_distance_before"]) > 1e-6
            harms[1] += float(qr["target_loss_deployed"]) - float(qr["target_loss_before"]) > 1e-6
        assert len(pairs) == 240 and len(clustered) == 120 and all(len(v) == 2 for v in clustered.values())
        seed_means = np.array([np.mean(v) for v in clustered.values()])
        draws = np.random.default_rng(seed).choice(seed_means, size=(20000, len(clustered))).mean(axis=1)
        out[model] = {"baseline_and_QR_D0": np.mean(values, axis=0).tolist(),
                      "paired_difference": float(seed_means.mean()),
                      "CI95": np.quantile(draws, [.025, .975]).tolist(),
                      "QR_increases_over_1e-6_D0_and_target_loss": harms}
    return out


def check_compatibility_guard():
    model = finite.Model()
    for k in (0, 512):
        width, _ = finite.constants(k, 512, model)
        assert not model.has_compatible_drift(k / 512, width)
        assert finite.closed_step(k, 512, model) == 0
    assert finite.closed_step(5600, 10000, model) > 0
    width, _ = finite.constants(5600, 10000, model)
    for invalid in (np.nextafter(width, 0.), np.nan, np.inf):
        with np.testing.assert_raises(ValueError):
            finite.closed_step(5600, 10000, model, epsilon=invalid)
    # Touching either endpoint of the closed model range is feasible.
    for edge in model.probability_range:
        assert model.has_compatible_drift(edge, 0.)
    lower, upper = model.probability_range
    assert model.has_compatible_drift(1., 1. - upper)
    assert not model.has_compatible_drift(np.nextafter(lower, -np.inf), 0.)
    assert not model.has_compatible_drift(np.nextafter(upper, np.inf), 0.)
    # When the ball includes pi/2, the extrema occur inside the ball.
    large_ball = finite.Model(eta=1., radius=1.9)
    assert large_ball.probability_range == (0., 1.)
    assert large_ball.has_compatible_drift(1., 0.)


def count_study(replay_dir=None):
    check_compatibility_guard()
    reference = read_json(SINGLE / "summary.json")
    model = finite.Model(**reference["known_model"])
    groups = defaultdict(list)
    seen = set()
    harmful_updates = []
    if replay_dir:
        regenerated = {}
        for line in (replay_dir / "counts.jsonl").read_text(encoding="utf-8").splitlines():
            record = json.loads(line)
            key = (record["scenario"], record["n"], record["repetition"])
            if key in regenerated:
                raise ValueError(f"Duplicate regenerated count at {key}")
            regenerated[key] = record["k"]
        archived_witness = read_json(SINGLE / "witness.json")
        new_witness = read_json(replay_dir / "witness.json")
        for field in archived_witness:
            np.testing.assert_allclose(new_witness[field], archived_witness[field], rtol=1e-10, atol=2e-14)
        if read_json(replay_dir / "exact_witness.json") != read_json(SINGLE / "exact_witness.json"):
            raise ValueError("Regenerated rational certificate differs from the archived certificate")
    with gzip.open(SINGLE / "counts.csv.gz", "rt", encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream):
            scenario, n, k = row["scenario"], int(row["n"]), int(row["k"])
            key = (scenario, n, int(row["repetition"]))
            assert key not in seen
            seen.add(key)
            if replay_dir and regenerated.pop(key) != k:
                raise ValueError(f"Regenerated binomial count differs at {key}")
            eps, _ = finite.constants(k, n, model)
            mu, variance, cap = finite.working_proxy(k, n, model)
            s = finite.closed_step(k, n, model, admissible_cap=cap)
            assert finite.proxies_pass(s, mu, variance)
            upper = finite.upper(s, k, n, model)
            theta = np.array(reference["states_for_generation_and_scoring"][scenario])
            gain = float(finite.loss(theta, model.eta) - finite.loss(theta - [0., 0., s], model.eta))
            inside = bool(abs(k / n - finite.probability(theta, model.eta)) <= eps)
            assert not (inside and s > 0 and gain < -1e-12)
            if gain < -1e-14:
                harmful_updates.append({"scenario": scenario, "shots": n, "repetition": key[2],
                                        "success_count": k, "truth_in_interval": inside, "loss_increase": -gain})
            groups[scenario, n].append({"s": s, "actual_gain": gain, "certified_gain": max(0., -upper),
                                        "truth_in_interval": inside})
    assert len(groups) == 20 and len(seen) == 10240
    assert len(harmful_updates) == 1
    event = harmful_updates[0]
    assert event["scenario"] == "zero_drift" and event["shots"] == 1024 and not event["truth_in_interval"]
    np.testing.assert_allclose(event["loss_increase"], 2.97483e-5, rtol=2e-6, atol=0)
    if replay_dir and regenerated:
        raise ValueError("Extra count records in regenerated output")
    summary = {}
    for (scenario, n), rows in groups.items():
        assert len(rows) == 512
        result = finite.summarize(rows)
        for key, value in result.items():
            np.testing.assert_allclose(value, reference["summary"][scenario][str(n)][key], atol=2e-14)
        summary.setdefault(scenario, {})[n] = result
    theta = np.array(reference["states_for_generation_and_scoring"]["positive_axis"])
    margin = finite.probability(theta, model.eta) - 0.5 - model.intrinsic_threshold
    assert margin > 0
    # Eq. (36) requires a strict inequality for the standard Hoeffding width.
    threshold = int(np.floor(2 * np.log(2 / model.delta) / margin**2)) + 1
    assert threshold == 4982
    return summary, harmful_updates, threshold


def plots(out, witness, spectrum, curves, paired, reference, finite_results, threshold):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    fig, axes = plt.subplots(1, 4, figsize=(14, 3.4), layout="constrained")
    for sign in (-1, 1):
        rows = sorted((r for r in witness["nullspace_rows"] if r["amplitude"] * sign > 0),
                      key=lambda r: abs(r["amplitude"]))
        x = [abs(r["amplitude"]) for r in rows]
        axes[0].loglog(x, [np.linalg.norm(r["diagnostic_residual"]) for r in rows], "o-", label=f"sign {sign:+d}")
        axes[1].loglog(x, [r["nominal_channel_distance"] for r in rows], "o-")
    axes[1].loglog(x, [r["quadratic_prediction"] for r in rows], "k--", label="Quadratic prediction")
    for ax, title in zip(axes[:2], ("Diagnostic change (rad)", "Nominal channel distance")):
        ax.set(xlabel="Normalized amplitude |t|", ylabel=title)
        ax.legend(fontsize=8)
    for method, label in (("physical_boundary_cycle", "Physical boundary"),
                          ("observation_minimum_norm_subspace", "Minimum norm")):
        rows = [r for r in witness["boundary_rows"] if r["method"] == method]
        x = [r["boundary_offset_rad"] for r in rows]
        for ax, field in zip(axes[2:], ("nominal_channel_distance", "residual_norm")):
            y = np.array([r[field] for r in rows])
            # A true zero has no position on a logarithmic axis.
            ax.semilogy(x, np.ma.masked_less_equal(y, 0), "o-", label=label)
    for ax, title in zip(axes[2:], ("Nominal channel distance", "Diagnostic residual (rad)")):
        ax.set(xlabel="Boundary offset (rad)", ylabel=title)
    axes[2].legend(fontsize=8)
    fig.savefig(out / "figure1_numeric.png", dpi=160)
    plt.close(fig)

    fig, (ax, bx) = plt.subplots(1, 2, figsize=(9, 3.8), layout="constrained")
    modes = np.arange(1, len(spectrum) + 1)
    ax.semilogy(modes, spectrum, color="tab:blue")
    ax.set(xlabel="Blind-mode index", ylabel=r"Singular value of $\sqrt{D/2}\,BN$",
           title="(a) Spectrum of unresolved gate responses", xlim=(1, len(spectrum)),
           xticks=(1, 64, 128, 192, len(spectrum)))
    cx = ax.twinx()
    cx.plot(modes, np.cumsum(spectrum**2) / np.sum(spectrum**2), "k--")
    cx.set(ylabel="Cumulative squared spectral weight", ylim=(0, 1.03), yticks=(0, 0.5, 1))
    for kind, label, style, color in zip(KINDS, ("Kernel QR", "Full-response QR", "Gate-weighted design"),
                                         ("o--", "s:", "D-"), ("tab:orange", "seagreen", "tab:blue")):
        y = curves[kind]
        bx.plot(range(len(y)), y, style, color=color, markerfacecolor="white", label=label)
    bx.set(xlabel="Number of supplemental settings", ylabel="Normalized posterior gate-response variance",
           title="(b) CCZ supplemental information")
    bx.legend(fontsize=8)
    fig.savefig(out / "figure2_design.png", dpi=160)
    plt.close(fig)

    fig, (ax, bx) = plt.subplots(1, 2, figsize=(9, 3.8), layout="constrained")
    ax.plot([0, 1], paired.T * 1e4, color=".7", lw=.8)
    ax.plot([0, 1], paired.mean(axis=0) * 1e4, "o-", color="black")
    ax.set(xticks=[0, 1], xticklabels=["Visible only", "Full correction"], ylabel="Target loss (units of 1e-4)")
    x, y, updates = reference
    for mask, label in ((updates, "Update"), (~updates, "Hold")):
        bx.scatter(x[mask] * 1e6, y[mask] * 1e6, label=label, s=20)
    lo, hi = min(x.min(), y.min()) * 1e6, max(x.max(), y.max()) * 1e6
    bx.plot([lo, hi], [lo, hi], "k--")
    bx.set(xlabel="Posterior upper change (units of 1e-6)", ylabel="Actual candidate change (units of 1e-6)")
    bx.legend()
    fig.savefig(out / "figure3_mechanism.png", dpi=160)
    plt.close(fig)

    fig, (ax, bx) = plt.subplots(1, 2, figsize=(9, 3.6), layout="constrained")
    budgets = sorted(finite_results["positive_axis"])
    for scenario in ("positive_axis", "positive_off_axis"):
        ax.plot(budgets, [finite_results[scenario][n]["accepted"] / 512 for n in budgets],
                "o-", label=scenario.replace("_", " "))
    for field, label in (("mean_gain_all_tasks", "Actual gain"), ("mean_certified_gain_all_tasks", "Certified gain")):
        bx.plot(budgets, [finite_results["positive_axis"][n][field] * 1e3 for n in budgets], "o-", label=label)
    ax.set_title("(a) Retaining observed information")
    bx.set_title("(b) Positive-axis drift")
    for panel, y_label in ((ax, "Acceptance fraction"), (bx, "Mean gain (units of 1e-3)")):
        panel.axhline(0, color=".4", linestyle=":", label="Whole-prior guard")
        panel.axvline(threshold, color=".5", linestyle="--", label=f"Positive-axis budget ({threshold:,})")
        panel.set(xscale="log", xlabel="Shots per task", ylabel=y_label, xticks=budgets, xticklabels=budgets)
        panel.legend(fontsize=8)
    fig.savefig(out / "figure5_counts.png", dpi=160)
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="Write recalculated summaries and plots to this directory")
    parser.add_argument("--replay-dir", type=Path, help="Additionally compare regenerated counts and rational witness against the archive")
    args = parser.parse_args()
    witness, spectrum, curves, geometry_summary = check_gates()
    paired, ref, mechanism_summary = mechanism()
    table = table1()
    counts, harmful_updates, threshold = count_study(args.replay_dir)
    np.testing.assert_allclose(np.array(table["three_qubit_ccz"]["CI95"]) * 1e6,
                               [-0.3643, -0.2138], atol=0.00005, rtol=0)
    np.testing.assert_allclose(np.array(table["two_qubit_cz"]["CI95"]) * 1e6,
                               [-271.8, -234.5], atol=0.05, rtol=0)
    assert table["three_qubit_ccz"]["QR_increases_over_1e-6_D0_and_target_loss"] == [2, 71]
    result = {"geometry": geometry_summary, "mechanism": mechanism_summary, "table1": table,
              "single_qubit": counts, "single_qubit_sufficient_budget": threshold,
              "single_qubit_harmful_updates": harmful_updates}
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        (args.out / "study_summary.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
        plots(args.out, witness, spectrum, curves, paired, ref, counts, threshold)
    print("Verified three hidden ranks, three designs, 104 mechanism tasks, three Table I rows and 10,240 count draws.")


if __name__ == "__main__":
    main()

