"""Reconstruct the CCZ tables and figure from signed, paired simulation outcomes."""

import argparse
import csv
import gzip
import json
import os
from pathlib import Path

for variable in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[variable] = "1"
import numpy as np

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"
PROTOCOL = json.loads((DATA / "scenario_protocol.json").read_bytes())
METHODS = ("Constrained", "ORBIT", "SVD", "GSC", "Original")
LABEL = dict(zip(METHODS, ("Our method", "ORBIT", "SVD", "GSC", "Provisional update")))
COST = {
    "Constrained": (2, 360000, 1440000),
    "Original": (2, 360000, 1440000),
    "ORBIT": (4, 680000, 1360000),
    "SVD": (4, 680000, 1360000),
    "GSC": (4, 360000, 1440000),
}
BOUNDS = PROTOCOL["boundaries"]


def read_scores(filename):
    with gzip.open(DATA / filename, "rt", encoding="utf-8-sig", newline="") as stream:
        return list(csv.DictReader(stream))


def write_csv(path, rows):
    with path.open("w", encoding="utf8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def bootstrap_weights(n):
    draws = PROTOCOL["bootstrap_draws"]
    rng = np.random.default_rng(PROTOCOL["bootstrap_seed"])
    weights = np.zeros((draws, n))
    for first in range(0, draws, 1000):
        count = min(1000, draws - first)
        sampled = rng.integers(0, n, (count, n))
        np.add.at(
            weights[first : first + count], (np.arange(count)[:, None], sampled), 1
        )
    return weights / n


def summarize(rows, seeds, conditions, weights):
    ids = list(conditions)
    gains = np.full((len(ids), len(seeds), 2, len(METHODS)), np.nan)
    stages = np.empty(gains.shape, dtype=object)
    before = np.full(gains.shape[:-1], np.nan)
    for row in rows:
        cell, seed = int(row["cell"]), int(row["seed"])
        spec = conditions[cell]
        assert (float(row["r"]), row["model"], row["direction"]) == (
            spec["radius"],
            spec["model"],
            spec["direction"],
        )
        i, j, b, m = (
            ids.index(cell),
            seeds.index(seed),
            BOUNDS.index(row["boundary"]),
            METHODS.index(row["method"]),
        )
        gain, loss, after = (float(row[k]) for k in ("gain", "before", "after"))
        assert np.isnan(gains[i, j, b, m]) and abs((loss - after) - gain) < 2e-16
        assert np.isnan(before[i, j, b]) or before[i, j, b] == loss
        assert row["stage"] != "hold" or gain == 0
        assert (
            tuple(
                int(row[k])
                for k in ("settings", "supplemental_shots", "supplemental_calls")
            )
            == COST[row["method"]]
        )
        gains[i, j, b, m], stages[i, j, b, m], before[i, j, b] = (
            gain,
            row["stage"],
            loss,
        )
    assert np.isfinite(gains).all()
    estimates, totals, scenarios = [], [], []
    for i, cell in enumerate(ids):
        by_seed = gains[i].mean(axis=1)
        values = np.column_stack((by_seed, by_seed[:, [0]] - by_seed[:, 1:]))
        intervals = np.quantile(weights @ values, [0.025, 0.975], axis=0)
        names = METHODS + (
            "new_minus_orbit",
            "new_minus_svd",
            "new_minus_gsc",
            "new_minus_old",
        )
        spec = conditions[cell]
        header = dict(
            cell=cell,
            r=spec["radius"],
            direction=spec["direction"],
            model=spec["model"],
            physical_seeds=len(seeds),
            tasks=2 * len(seeds),
        )
        for k, series in enumerate(names):
            estimates.append(
                dict(
                    **header,
                    series=series,
                    mean_1e6=1e6 * values[:, k].mean(),
                    low95_1e6=1e6 * intervals[0, k],
                    high95_1e6=1e6 * intervals[1, k],
                )
            )
        for k, method in enumerate(METHODS):
            val = gains[i, :, :, k]
            settings, shots, calls = COST[method]
            totals.append(
                dict(
                    **header,
                    method=method,
                    mean_gain_1e6=1e6 * val.mean(),
                    positive=int((val > 0).sum()),
                    negative=int((val < 0).sum()),
                    hold=int((stages[i, :, :, k] == "hold").sum()),
                    loss_increase_over_1e_minus5=int((val < -1e-5).sum()),
                    new_candidate_selected=int(
                        (stages[i, :, :, k] == "joint_candidate").sum()
                    ),
                    settings=settings,
                    supplemental_shots=shots,
                    supplemental_calls=calls,
                    total_shots=16384 + shots,
                    total_CCZ_calls=61440 + calls,
                )
            )
        # Average the two offsets before jointly resampling the physical seeds.
        loss_before = before[i]
        loss_after = loss_before - gains[i, :, :, 0]
        seed_losses = np.column_stack(
            (loss_before.mean(axis=1), loss_after.mean(axis=1))
        )
        loss_intervals = np.quantile(weights @ seed_losses, [0.025, 0.975], axis=0)
        # Three external adaptations are columns 1--3. The last column is the ablation.
        better_than_all = (gains[i, :, :, :1] > gains[i, :, :, 1:4]).all(axis=-1)
        scenarios.append(
            dict(
                **header,
                **{
                    method: 1e6 * by_seed[:, k].mean()
                    for k, method in enumerate(METHODS)
                },
                mean_before=loss_before.mean(),
                before_low95=loss_intervals[0, 0],
                before_high95=loss_intervals[1, 0],
                mean_after=loss_after.mean(),
                after_low95=loss_intervals[0, 1],
                after_high95=loss_intervals[1, 1],
                tasks_beating_all_adaptations=int(better_than_all.sum()),
                highest_four=METHODS[int(np.argmax(by_seed[:, :4].mean(axis=0)))],
            )
        )
    return estimates, totals, scenarios


def mechanism(weights, scan_rows):
    scores = read_scores("nominal_scoring.csv.gz")
    lookup = {
        (int(row["cell"]), int(row["seed"]), row["boundary"], row["method"]): float(
            row["gain"]
        )
        for row in scan_rows
    }
    per_seed = []
    for seed in range(7624101, 7624141):
        selected = [row for row in scores if int(row["seed"]) == seed]
        assert (
            len(selected) == 12
            and len({(r["cell"], r["boundary"]) for r in selected}) == 12
        )
        seed_values = []
        for row in selected:
            idx = int(row["cell"]), seed, row["boundary"]
            for m in ("Constrained", "Original"):
                assert abs(float(row[m + "_ideal_gain"]) - lookup[(*idx, m)]) < 2e-11
            seed_values.append(
                [
                    float(row["Constrained_" + k]) - float(row["Original_" + k])
                    for k in ("ideal_gain", "nominal_target_component")
                ]
                + [
                    float(row[m + "_nominal_channel_restoration"])
                    for m in ("Constrained", "Original")
                ]
                + [float(row["extra_nominal_calls"])]
            )
        per_seed.append(np.mean(seed_values, axis=0))
    means = np.mean(per_seed, axis=0)
    intervals = np.quantile(weights @ np.asarray(per_seed), [0.025, 0.975], axis=0)
    return dict(
        additional_gain_1e6=means[0] * 1e6,
        interval_1e6=(intervals[:, 0] * 1e6).tolist(),
        fraction_from_nominal_pulse=means[1] / means[0],
        mean_extra_nominal_evaluations=means[4],
        channel_restoration_1e6={
            "selected": means[2] * 1e6,
            "provisional": means[3] * 1e6,
        },
    )


def run(out):
    out.mkdir(parents=True, exist_ok=True)
    benchmark = read_scores("benchmark_tasks.csv.gz")
    scan = read_scores("scan_tasks.csv.gz")
    cells = {s["id"]: s for s in PROTOCOL["conditions"]}
    spec = {0: dict(radius=0.03, model="matched", direction="random")}
    weights = bootstrap_weights(40)
    main_est, main_counts, main = summarize(
        benchmark, range(64101, 64301), spec, bootstrap_weights(200)
    )
    scan_est, scan_counts, scenarios = summarize(
        scan, range(7624101, 7624141), cells, weights
    )
    for name, rows in (
        ("benchmark_estimates", main_est),
        ("scan_estimates", scan_est),
        ("table_II_A", main_counts),
        ("scan_counts", scan_counts),
        ("all_scenarios", scenarios),
    ):
        write_csv(out / (name + ".csv"), rows)
    by_id = {row["cell"]: row for row in scenarios}
    write_csv(out / "table_II_B.csv", [by_id[i] for i in PROTOCOL["main_table_order"]])
    small = mechanism(weights, scan)
    with (DATA / "choi_remainder.csv").open(encoding="utf-8-sig", newline="") as f:
        check = [r for r in csv.DictReader(f) if float(r["radius"]) == 0.00638]
    assert len(check) == 10
    small["absolute_Choi_remainder_at_0.00638"] = max(
        float(r["absolute_remainder"]) for r in check
    )
    small["counts_per_radius"] = len(check)
    small["benchmark_mean_loss_before"] = main[0]["mean_before"]
    small["benchmark_mean_loss_after"] = main[0]["mean_after"]
    small["scenarios_led_by_our_method"] = sum(
        1
        for row in scenarios
        if row["Constrained"] > max(row[m] for m in ("ORBIT", "SVD", "GSC"))
    )
    small["tasks_beating_all_adaptations"] = sum(
        row["tasks_beating_all_adaptations"] for row in scenarios
    )
    small["validation_tasks"] = sum(row["tasks"] for row in scenarios)
    (out / "mechanism.json").write_text(
        json.dumps(small, indent=2) + "\n", encoding="utf8"
    )
    from plot_figure import render

    render(out, main_est, main_counts, scan_est, scenarios)
    return main_counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    run(parser.parse_args().out)
