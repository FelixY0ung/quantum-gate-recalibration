"""Render Fig. 4 from task-paired gains and absolute target losses."""

import os

os.environ.setdefault("MPLBACKEND", "Agg")
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.ticker import FormatStrFormatter, MaxNLocator, NullLocator

METHODS = ("Constrained", "ORBIT", "SVD", "GSC")
SHORT = ("Ours", "ORBIT", "SVD", "GSC")
COLORS = ("#125B79", "#A05A21", "#88567E", "#1A7E65")
MARKERS = ("o", "s", "x", "D")
LINES = ("-", "-.", ":", "--")
STYLES = dict(zip(METHODS, zip(COLORS, MARKERS, LINES)))


def point(ax, x, y, lo, hi, method, connect=False):
    color, marker, line = STYLES[method]
    ax.errorbar(
        x,
        y,
        yerr=np.vstack((np.maximum(0, y - lo), np.maximum(0, hi - y))),
        marker=marker,
        ls=line if connect else "none",
        color=color,
        lw=0.92,
        ms=3.4,
        mfc="white" if marker in ("o", "s") else color,
        mew=0.75,
        elinewidth=0.58,
        capsize=1.3,
        zorder=4 if method == "Constrained" else 3,
    )


def axes_style(ax, ticks=4, *, zero_line=True):
    ax.spines[["top", "right"]].set_visible(False)
    ax.spines[["bottom", "left"]].set_color("#89959B")
    ax.spines[["bottom", "left"]].set_linewidth(0.55)
    ax.tick_params(length=2.1, width=0.55, pad=1.5, color="#67777F")
    ax.grid(axis="y", lw=0.35, color="#E2E7E9")
    if zero_line:
        ax.axhline(0, color="#66747A", lw=0.6)
    ax.set_axisbelow(True)
    ax.yaxis.set_major_locator(MaxNLocator(nbins=ticks, integer=True))


def extract(data, key, direction):
    rows = sorted(
        (
            r
            for r in data
            if r["series"] == key
            and r["model"] == "matched"
            and r["direction"] == direction
        ),
        key=lambda r: r["r"],
    )
    return np.array(
        [[r[k] for r in rows] for k in ("r", "mean_1e6", "low95_1e6", "high95_1e6")]
    )


def drift_axis(ax, ticks):
    ax.set_xscale("log")
    ax.set_xlim(0.00345, 0.114)
    ax.axvline(0.00638, color="#737F85", ls=(0, (1, 2)), lw=0.68)
    ax.set_xticks(ticks, [f"{r:g}" for r in ticks])
    ax.xaxis.set_minor_locator(NullLocator())


def target_loss_panel(ax, scenarios):
    rows = sorted(
        (
            r
            for r in scenarios
            if r["model"] == "matched" and r["direction"] == "random"
        ),
        key=lambda r: r["r"],
    )
    radii = np.array([r["r"] for r in rows])
    axes_style(ax, zero_line=False)
    drift_axis(ax, radii)
    for stage, color, marker, line, label in (
        ("before", "#5D626C", "s", "--", "Before recalibration"),
        ("after", COLORS[0], "o", "-", "After recalibration"),
    ):
        means, low, high = 1000 * np.array(
            [
                [r[key] for r in rows]
                for key in (f"mean_{stage}", f"{stage}_low95", f"{stage}_high95")
            ]
        )
        ax.errorbar(
            radii,
            means,
            yerr=[means - low, high - means],
            fmt=marker,
            ls=line,
            color=color,
            mfc="white",
            ms=3.6,
            mew=0.8,
            lw=1.1,
            capsize=1.7,
            elinewidth=0.7,
            label=label,
        )
    ax.yaxis.set_major_locator(MaxNLocator(nbins=3))
    ax.yaxis.set_major_formatter(FormatStrFormatter("%.2f"))
    ax.set_ylabel("Target loss\n" + r"($10^{-3}$)", labelpad=2)
    ax.set_title("(g) Mean target loss under matched random drift", loc="left", pad=3)
    ax.legend(
        loc="upper left",
        ncol=2,
        frameon=False,
        fontsize=7,
        columnspacing=1.35,
        handlelength=2.0,
        borderpad=0.15,
    )


def render(out, benchmark, counts, scan, scenarios):
    rc = {
        "font.family": "DejaVu Sans",
        "font.size": 8,
        "axes.titlesize": 8.7,
        "axes.labelsize": 7.7,
        "xtick.labelsize": 6.9,
        "ytick.labelsize": 7.0,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    }
    with plt.rc_context(rc):
        fig = plt.figure(figsize=(7.12, 5.20))
        regions = fig.add_gridspec(
            5,
            1,
            height_ratios=[0.88, 0.56, 2.02, 0.35, 0.78],
            left=0.091,
            right=0.993,
            top=0.955,
            bottom=0.078,
            hspace=0,
        )
        upper = regions[0].subgridspec(1, 3, wspace=0.39)
        axes = [fig.add_subplot(upper[0, c]) for c in range(3)]
        benchmark = {r["series"]: r for r in benchmark}
        counts = {r["method"]: r for r in counts}
        for ax, label in zip(
            axes, ["(a) Mean net gain", "(b) Paired final loss", "(c) Loss increases"]
        ):
            axes_style(ax)
            ax.set_title(label, loc="left", pad=3)
        for i, m in enumerate(METHODS):
            r = benchmark[m]
            point(axes[0], i, r["mean_1e6"], r["low95_1e6"], r["high95_1e6"], m)
        for i, m in enumerate(METHODS[1:]):
            r = benchmark["new_minus_" + m.lower()]
            point(axes[1], i, -r["mean_1e6"], -r["high95_1e6"], -r["low95_1e6"], m)
        axes[0].set_xlim(-0.5, 3.5)
        axes[0].set_xticks(range(4), SHORT)
        axes[1].set_xlim(-0.5, 2.5)
        axes[1].set_xticks(range(3), SHORT[1:])
        axes[0].set_ylabel(r"Gain ($10^{-6}$)", labelpad=2)
        axes[1].set_ylabel(r"Ours $-$ other ($10^{-6}$)", labelpad=1.2)
        ax = axes[2]
        x = np.arange(4)
        for offset, key, color, label in [
            (-0.18, "negative", "#395D70", "Any"),
            (0.18, "loss_increase_over_1e_minus5", "#A3B7C1", r"$>10^{-5}$"),
        ]:
            y = [counts[m][key] for m in METHODS]
            ax.bar(x + offset, y, 0.33, color=color, label=label, zorder=2)
            for xx, yy in zip(x + offset, y):
                ax.text(xx, yy + 1, str(yy), ha="center", va="bottom", fontsize=5.9)
        ax.set_ylim(0, 174)
        ax.set_xticks(x, SHORT)
        ax.set_ylabel("Tasks", labelpad=1.5)
        ax.legend(
            loc="upper left",
            ncol=1,
            labelspacing=0.15,
            borderaxespad=0.2,
            frameon=False,
            fontsize=6,
            handlelength=0.8,
            columnspacing=0.75,
            borderpad=0,
        )
        lower = regions[2].subgridspec(
            3, 3, height_ratios=(1.2, 0.73, 0.82), hspace=0.40, wspace=0.37
        )
        middle = []
        for c, (direction, title) in enumerate(
            [
                ("random", "(d) Random drift"),
                ("blind_plus", "(e) Positive blind drift"),
                ("blind_minus", "(f) Negative blind drift"),
            ]
        ):
            col = [fig.add_subplot(lower[k, c]) for k in range(3)]
            col[0].set_title(title, loc="left", pad=3)
            for ax in col:
                axes_style(ax, 3)
                drift_axis(ax, [0.004, 0.01, 0.03, 0.06, 0.10])
            for ax in col[:-1]:
                ax.tick_params(labelbottom=False)
            for m in METHODS:
                point(col[0], *extract(scan, m, direction), m, True)
            point(
                col[1], *extract(scan, "new_minus_gsc", direction), "Constrained", True
            )
            middle.append(col[1])
            for m in ("ORBIT", "SVD"):
                point(
                    col[2], *extract(scan, "new_minus_" + m.lower(), direction), m, True
                )
            if c == 0:
                for ax, label in zip(
                    col, ["Mean gain", "Gain over\nGSC", "Gain over\nORBIT / SVD"]
                ):
                    ax.set_ylabel(label, labelpad=2)
        bottom = min(ax.get_ylim()[0] for ax in middle)
        top = max(ax.get_ylim()[1] for ax in middle)
        for ax in middle:
            ax.set_ylim(bottom, top)
        handles = [
            Line2D(
                [],
                [],
                marker=marker,
                color=color,
                ls=line,
                lw=1.0,
                ms=3.8,
                mfc="white" if marker in ("o", "s") else color,
                label=label,
            )
            for (color, marker, line), label in zip(
                STYLES.values(), ["Our method", "ORBIT", "SVD", "GSC"]
            )
        ]
        y = (axes[0].get_position().y0 + fig.axes[3].get_position().y1) / 2 - 0.006
        fig.legend(
            handles=handles,
            loc="center",
            bbox_to_anchor=(0.52, y),
            frameon=False,
            ncol=4,
            handlelength=2.2,
            columnspacing=1.75,
            fontsize=7.4,
        )
        target_loss_panel(fig.add_subplot(regions[4]), scenarios)
        fig.text(
            0.528,
            0.012,
            r"Normalized drift norm $r$ (log scale)",
            ha="center",
            fontsize=8.1,
        )
        fig.savefig(
            out / "figure_4_ccz.pdf", metadata={"CreationDate": None, "ModDate": None}
        )
        plt.close(fig)
