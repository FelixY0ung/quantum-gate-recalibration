"""Reproduce Fig. 3 and verify its channel-tolerance estimates from the paired records."""
import argparse
import csv
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

INK = "#233647"
BLUE = "#245E9B"
GRAY = "#75828F"
GRID = "#E3E8ED"
STEM = "figure_3_ccz_tolerance"

def axes_style(ax, grid=True):
    ax.spines[["top", "right"]].set_visible(False)
    for side in ("bottom", "left"):
        ax.spines[side].set_color("#A4AFB9")
        ax.spines[side].set_linewidth(0.65)
    ax.tick_params(width=0.65, length=2.6, pad=2, color="#74828C")
    ax.set_axisbelow(True)
    if grid:
        ax.grid(axis="y", color=GRID, linewidth=0.55)

def label_panel(ax, title, subtitle):
    ax.text(0, 1.24, title, transform=ax.transAxes, ha="left", va="baseline",
            fontsize=8.3, fontweight="bold", color=INK, clip_on=False)
    ax.text(0, 1.11, subtitle, transform=ax.transAxes, ha="left", va="baseline",
            fontsize=6.9, color="#586D80", clip_on=False)

def ablation(ax, rows):
    values = np.array([[r["visible"], r["full"]] for r in rows]) * 1e4
    means = values.mean(axis=0)
    axes_style(ax)
    label_panel(ax, "(a) Blind-component ablation", "Initial candidate, 64 development tasks")
    for pair in values:
        ax.plot([0, 1], pair, color="#CCD7E1", alpha=0.70, lw=0.57, zorder=1)
    ax.scatter(np.zeros(len(rows)), values[:, 0], facecolors="white",
               edgecolors=GRAY, s=11, linewidths=0.65, zorder=2)
    ax.scatter(np.ones(len(rows)), values[:, 1], color=BLUE, alpha=0.79,
               s=11, linewidths=0, zorder=2)
    ax.plot([0, 1], means, color=INK, lw=1.3, zorder=3)
    ax.scatter([0, 1], means, marker="D", c=[GRAY, BLUE], edgecolors="white",
               linewidths=0.7, s=26, zorder=4)
    ax.set_xlim(-0.27, 1.27)
    ax.set_ylim(66.19, 66.65)
    ax.set_yticks([66.2, 66.3, 66.4, 66.5, 66.6])
    ax.set_xticks([0, 1], ["Visible only", "Full correction"])
    ax.set_ylabel(r"Ideal-target loss ($10^{-4}$)")
    ax.set_xlabel(f"Mean  {means[0]:.3f} → {means[1]:.3f}", color=INK)
    return means

def candidate_risk(ax, rows):
    bound = np.array([r["upper"] for r in rows]) * 1e6
    loss_change = np.array([r["actual"] for r in rows]) * 1e6
    deployed = np.array([r["deployed"] for r in rows], dtype=bool)
    low = min(bound.min(), loss_change.min())
    high = max(bound.max(), loss_change.max())
    margin = 0.08 * (high - low)
    limits = (low - margin, high + margin)
    axes_style(ax, grid=False)
    label_panel(ax, "(b) Candidate risk prediction", "Initial candidate, 40 reference tasks")
    ax.plot(limits, limits, color=GRAY, ls="--", lw=0.7, zorder=0)
    ax.axvline(0, color="#AAB6C1", lw=0.55, zorder=0)
    ax.axhline(0, color="#AAB6C1", lw=0.55, zorder=0)
    ax.scatter(bound[~deployed], loss_change[~deployed], s=12, color=GRAY,
               alpha=0.78, linewidths=0, label=f"Hold ({(~deployed).sum()})")
    ax.scatter(bound[deployed], loss_change[deployed], s=15, color=BLUE,
               alpha=0.88, marker="s", linewidths=0, label=f"Update ({deployed.sum()})")
    handles, labels = ax.get_legend_handles_labels()
    ax.legend(handles[::-1], labels[::-1], loc="upper left", frameon=False,
              handlelength=0.9, handletextpad=0.35, labelspacing=0.24, borderpad=0.05)
    ax.set(xlim=limits, ylim=limits, xticks=[-40, -20, 0, 10],
           yticks=[-40, -20, 0, 10], xlabel=r"Posterior upper bound ($10^{-6}$)",
           ylabel=r"Candidate loss change ($10^{-6}$)")
    return int(deployed.sum())

def channel_tolerance(ax, rows):
    axes_style(ax)
    label_panel(ax, "(c) Channel tolerance", "Full rule, 400 benchmark tasks")
    for i, r in enumerate(rows):
        mean = float(r["mean_gain_1e6"])
        low = float(r["gain_low95_1e6"])
        high = float(r["gain_high95_1e6"])
        default = float(r["tolerance"]) == 1e-6
        ax.errorbar(i, mean, yerr=[[mean - low], [high - mean]], color=BLUE,
                    marker="D" if default else "o", ms=4.4 if default else 3.8,
                    mfc=BLUE if default else "white", mew=0.8,
                    elinewidth=0.85, capsize=2.1, zorder=3)
        ax.annotate(f"{mean:.2f}", (i, mean), xytext=(3.7, 0),
                    textcoords="offset points", ha="left", va="center",
                    fontsize=6.3, color=INK)
    ax.set_ylim(14.82, 20.15)
    ax.set_yticks([15, 16, 17, 18, 19, 20])
    ax.set_xlim(-0.38, 3.8)
    ax.set_xticks(range(4), ["0", r"$10^{-7}$", r"$10^{-6}$", r"$10^{-5}$"])
    ax.get_xticklabels()[2].set_color(BLUE)
    ax.text(2, -0.258, "default", transform=ax.get_xaxis_transform(),
            ha="center", fontsize=6.8, color=INK)
    ax.set_ylabel(r"Mean net gain ($10^{-6}$)")

def verify_tolerance_scan(data_dir, summary, tolerances):
    protocol = json.loads((data_dir / "protocol.json").read_text(encoding="utf-8"))
    if protocol["tolerances"] != tolerances:
        raise ValueError("The protocol and the summary list different channel tolerances.")

    # Pair the four decisions by measurement record, physical seed, and boundary offset.
    tasks = {}
    observed_hashes = {}
    with (data_dir / "paired_tasks.csv").open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream):
            key = (int(row["seed"]), row["boundary"])
            tolerance = float(row["tolerance"])
            original = observed_hashes.setdefault(key, row["observation_sha256"])
            if original != row["observation_sha256"]:
                raise ValueError(f"Different observations for paired task {key}")
            decisions = tasks.setdefault(key, {})
            if tolerance in decisions:
                raise ValueError(f"Duplicate decision for task {key} at {tolerance}")
            gain = float(row["loss_before"]) - float(row["loss_after"])
            deployed = int(row["deployed"])
            if not deployed and gain != 0:
                raise ValueError(f"Nonzero gain for retained pulse at {key}")
            decisions[tolerance] = (gain, deployed)

    seeds = range(protocol["seed_first"], protocol["seed_last"] + 1)
    keys = [(seed, offset) for seed in seeds for offset in protocol["boundaries"]]
    if set(keys) != set(tasks) or any(set(tasks[k]) != set(tolerances) for k in keys):
        raise ValueError("Paired tasks do not cover the protocol grid.")
    gains = np.array([[tasks[k][t][0] for t in tolerances] for k in keys])
    deployed = np.array([[tasks[k][t][1] for t in tolerances] for k in keys])
    by_seed = gains.reshape(len(seeds), len(protocol["boundaries"]), len(tolerances)).mean(axis=1)

    rng = np.random.default_rng(protocol["bootstrap_seed"])
    means = np.empty((protocol["bootstrap_draws"], len(tolerances)))
    for start in range(0, len(means), 1000):
        end = min(start + 1000, len(means))
        draws = rng.integers(len(seeds), size=(end - start, len(seeds)))
        means[start:end] = by_seed[draws].mean(axis=1) * 1e6
    estimates = np.vstack((gains.mean(axis=0) * 1e6, np.quantile(means, [0.025, 0.975], axis=0)))
    fields = ("mean_gain_1e6", "gain_low95_1e6", "gain_high95_1e6")
    archived = np.array([[float(row[field]) for row in summary] for field in fields])
    np.testing.assert_allclose(estimates, archived, rtol=0, atol=2e-11)
    np.testing.assert_array_equal(deployed.sum(axis=0), [int(row["deployed"]) for row in summary])
    np.testing.assert_array_equal((gains < 0).sum(axis=0), [int(row["harmful"]) for row in summary])





def render(data_dir, output_dir):
    original = json.loads((data_dir / "candidate_panels.json").read_text(encoding="utf-8"))
    summary = data_dir / "tolerance_summary.csv"
    with summary.open(encoding="utf-8", newline="") as stream:
        rows = sorted(csv.DictReader(stream), key=lambda r: float(r["tolerance"]))
    assert [float(r["tolerance"]) for r in rows] == [0, 1e-7, 1e-6, 1e-5]
    assert all(int(r["total_tasks"]) == 400 and int(r["physical_seeds"]) == 200 for r in rows)
    assert len(original["seed_pairs"]) == 32 and len(original["reference"]) == 40
    verify_tolerance_scan(data_dir, rows, [float(row["tolerance"]) for row in rows])

    rc = {"font.family": "DejaVu Sans", "font.size": 7.2, "axes.labelsize": 7.3,
          "axes.labelpad": 2.8, "xtick.labelsize": 6.9, "ytick.labelsize": 6.9,
          "legend.fontsize": 6.6, "pdf.fonttype": 42, "ps.fonttype": 42,
          "savefig.facecolor": "white"}
    with plt.rc_context(rc):
        fig, axes = plt.subplots(1, 3, figsize=(7.15, 2.19))
        fig.subplots_adjust(left=0.076, right=0.985, bottom=0.248, top=0.741,
                            wspace=0.45)
        means = ablation(axes[0], original["seed_pairs"])
        deployed = candidate_risk(axes[1], original["reference"])
        channel_tolerance(axes[2], rows)
        assert [f"{v:.3f}" for v in means] == ["66.350", "66.283"] and deployed == 21
        output_dir.mkdir(exist_ok=True, parents=True)
        fig.savefig(output_dir / f"{STEM}.pdf",
                    metadata={"Title": "CCZ candidate assessment and deployment", "CreationDate": None, "ModDate": None})
        fig.savefig(output_dir / f"{STEM}.png", dpi=360)
        plt.close(fig)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--output-dir", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    render(args.data_dir, args.output_dir)
