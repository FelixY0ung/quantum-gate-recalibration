"""Reproduce Fig. 4(d,e), the dissipation-rate comparisons and the tolerance replay."""
import argparse
import csv
import sys
from collections import defaultdict
from pathlib import Path
from statistics import mean

import numpy as np

HERE = Path(__file__).resolve().parent
CCZ = HERE.parent / "ccz"
sys.path.insert(0, str(CCZ))
from records import canonical_groups

RADII = (0.01, 0.03, 0.06, 0.10)
DIRECTIONS = ("random", "blind_plus", "blind_minus")
NOMINAL_RATE = 0.002
# Independent exact propagation of the nominal pulse for Fig. 4(e).
NOMINAL_LOSS = 0.006628365854286278


def scan_cells():
    groups = defaultdict(list)
    with (HERE / "scan_tasks.csv").open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream):
            key = (float(row["radius"]), row["direction"],
                   float(row["true_gamma1_T"]), float(row["true_gammaphi_T"]))
            groups[key].append(row)

    expected = {(r, d, NOMINAL_RATE, NOMINAL_RATE) for r in RADII for d in DIRECTIONS}
    expected.update({(.03, "random", .004, .002), (.03, "random", .002, .004)})
    assert groups.keys() == expected
    cells = []
    for (radius, direction, damping, dephasing), rows in sorted(groups.items()):
        assert sorted(int(r["seed"]) for r in rows) == list(range(9812401, 9812413))
        gains, losses, errors = [], [], []
        for row in rows:
            assert row["deployed"] in ("True", "False")
            after = float(row["candidate_loss"] if row["deployed"] == "True" else row["before_loss"])
            gains.append(float(row["before_loss"]) - after)
            losses.append(after)
            if damping == dephasing == NOMINAL_RATE:
                errors.append(float(row["choi_residual"]) / float(row["choi_signal"]))
        cells.append(dict(radius=radius, direction=direction, gamma1_T=damping, gammaphi_T=dephasing,
                          tasks=len(rows), harmful_deployments=sum(g < 0 for g in gains),
                          mean_gain=mean(gains), mean_relative_error=mean(errors) if errors else None,
                          loss_minus_nominal=mean(losses)-NOMINAL_LOSS if errors else None))
    return cells


def fixed_candidate_replay():
    with np.load(CCZ / "model/public_model.npz", allow_pickle=False) as model:
        factor = model["open_gate_factor"]
        weight = factor.T @ factor / 8

    tolerances = (0., 1e-7, 1e-6, 1e-5)
    gains = {t: [] for t in tolerances}
    deployed = {t: set() for t in tolerances}
    harmful = {t: set() for t in tolerances}
    cases = {}
    for group in canonical_groups():
        key = (group["seed"], group["scene"])
        row = group["rows"]["Proposed"]
        details = row["details"]
        candidate = np.asarray(details["candidate"])
        posterior_mean = np.asarray(details["mean"])
        proxy_mean = float((candidate - 2 * posterior_mean) @ (weight @ candidate))
        candidate_gain = row["before"] - row["policies"]["raw"]["loss"]
        assert key not in cases
        cases[key] = candidate_gain
        for t in tolerances:
            deploy = proxy_mean < 0 and details["quadratic_upper"] <= t and details["target_upper"] < 0
            if t == 1e-6:
                assert deploy == row["policies"]["dual_guard"]["deploy"]
            gains[t].append(candidate_gain if deploy else 0.)
            if deploy:
                deployed[t].add(key)
                if candidate_gain < 0:
                    harmful[t].add(key)

    assert len(cases) == 400 and len({seed for seed, _ in cases}) == 200
    assert [len(deployed[t]) for t in tolerances] == [260, 261, 263, 263]
    assert deployed[1e-5] == deployed[1e-6]
    assert all(cases[key] > 0 for key in deployed[1e-6] - deployed[0.])
    assert len(harmful[0.]) == 1 and all(harmful[t] == harmful[0.] for t in tolerances)
    return [dict(tolerance=t, deployments=len(deployed[t]), harmful=len(harmful[t]), mean_gain=mean(gains[t]))
            for t in tolerances]


def write_table(path, rows):
    with path.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)



def plot_drift(records, path):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.ticker import FixedLocator

    styles = [
        ("random", "Random directions", "#285c8f", "-", "D", 3.7, "#285c8f"),
        ("blind_plus", "Blind direction (+)", "#25795c", "-", "o", 5.3, "white"),
        ("blind_minus", "Blind direction (−)", "#b4622b", "--", "s", 2.5, "#b4622b"),
    ]
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 8, "pdf.fonttype": 42,
                         "axes.linewidth": 0.6, "xtick.major.width": 0.6, "ytick.major.width": 0.6})
    fig, axes = plt.subplots(1, 2, figsize=(7, 2.33))
    fig.subplots_adjust(left=0.092, right=0.979, top=0.82, bottom=0.335, wspace=0.43)
    axes[1].axhline(0, lw=0.75, ls=":", color="#737a80")
    for key, name, color, linestyle, marker, size, fill in styles:
        cells = sorted((r for r in records if r["direction"] == key and
                        r["gamma1_T"] == r["gammaphi_T"] == NOMINAL_RATE),
                       key=lambda r: r["radius"])
        assert tuple(r["radius"] for r in cells) == RADII
        error = [100 * r["mean_relative_error"] for r in cells]
        residual = [1e6 * r["loss_minus_nominal"] for r in cells]
        for ax, values in zip(axes, (error, residual)):
            ax.plot(RADII, values, label=name, color=color, ls=linestyle, lw=1.35,
                    marker=marker, ms=size, mfc=fill, mec=color, mew=0.8)
    for ax, title in zip(axes, ("(d) First-order Choi prediction", "(e) Target loss after the deployment decision")):
        ax.set_title(title, loc="left", fontsize=8.6, weight="bold", pad=6)
        ax.set_xlim(0.005, 0.105)
        ax.set_xticks(RADII, ["0.01", "0.03", "0.06", "0.10"])
        ax.set_xlabel("Normalized drift norm", labelpad=2)
        ax.grid(axis="y", color="#d6dce1", linewidth=0.5, alpha=0.9)
        ax.set_axisbelow(True)
        ax.spines[["top", "right"]].set_visible(False)
        ax.spines[["bottom", "left"]].set_color("#858c92")
        ax.tick_params(length=2.7, pad=2)
    axes[0].set_ylim(-0.04, 1.83)
    axes[0].yaxis.set_major_locator(FixedLocator([0, 0.5, 1, 1.5]))
    axes[0].set_ylabel("Mean relative error (%)", labelpad=3)
    axes[1].set_ylim(-12, 123)
    axes[1].yaxis.set_major_locator(FixedLocator([0, 40, 80, 120]))
    axes[1].set_ylabel(r"Loss minus nominal ($10^{-6}$)", labelpad=3)
    fig.legend(*axes[0].get_legend_handles_labels(), loc="lower center", bbox_to_anchor=(0.5, 0.035),
               ncol=3, frameon=False, fontsize=8, handlelength=2, columnspacing=2)
    fig.savefig(path,
                bbox_inches="tight", pad_inches=0.03, metadata={"Creator": "Matplotlib", "CreationDate": None})
    plt.close(fig)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="Write scan cells, the tolerance table and Fig. 4(d,e)")
    args = parser.parse_args()
    cells = scan_cells()
    replay = fixed_candidate_replay()
    for cell in cells:
        print(f"{cell['radius']:.2f} {cell['direction']:10s} "
              f"rates ({cell['gamma1_T']}, {cell['gammaphi_T']}) mean gain {cell['mean_gain']:.9g}")
    for row in replay:
        print(f"tolerance {row['tolerance']:.1e}: {row['deployments']} deployed, "
              f"{row['harmful']} harmful, mean gain {row['mean_gain']:.9g}")
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        write_table(args.out / "scan_cells.csv", cells)
        write_table(args.out / "tolerance_replay.csv", replay)
        plot_drift(cells, args.out / "drift_amplitude_scan.pdf")


if __name__ == "__main__":
    main()
