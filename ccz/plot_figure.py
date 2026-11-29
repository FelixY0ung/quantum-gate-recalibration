"""Render manuscript Fig. 4(a–c) from the replayed CCZ statistics."""
import io

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from PIL import Image


LABELS = ("Our method", "ORBIT", "SVD", "GSC")
COLORS = ("#245e9b", "#c47a43", "#7b8795", "#418568")
MARKERS = ("D", "o", "v", "s")


def render(data, out):
    plt.rcParams.update({
        "font.family": "DejaVu Sans", "font.size": 8.2, "axes.labelsize": 8.2,
        "axes.titlesize": 9.2, "xtick.labelsize": 7.7, "ytick.labelsize": 7.7,
        "legend.fontsize": 7.5, "axes.spines.top": False, "axes.spines.right": False,
        "axes.edgecolor": "#bac4ce", "axes.linewidth": .75, "grid.color": "#e5eaf0",
        "grid.linewidth": .6, "savefig.facecolor": "white"})
    fig = plt.figure(figsize=(7.3, 6))
    grid = fig.add_gridspec(2, 2, height_ratios=[1, .84])
    a = fig.add_subplot(grid[0, 0])
    b = fig.add_subplot(grid[0, 1])
    c = fig.add_subplot(grid[1, :])
    fig.subplots_adjust(left=.115, right=.98, top=.91, bottom=.10, hspace=.63, wspace=.39)
    x = np.arange(4)
    a.axhspan(-.48, .48, color="#f0f5fc", zorder=0)
    for i, result in enumerate(data["methods"]):
        mean = result["mean_gain"] * 1e6
        lo, hi = np.array(result["gain_ci95"]) * 1e6
        a.errorbar(mean, i, xerr=[[mean-lo], [hi-mean]], fmt=MARKERS[i], color=COLORS[i],
                   capsize=2.5, ms=5.5, elinewidth=1.2)
        a.text(.98, i, f"{mean:.3f}", transform=a.get_yaxis_transform(), ha="right", va="center",
               color=COLORS[i], fontsize=7.2, fontweight="bold" if i == 0 else "normal")
    a.axvline(0, ls="--", lw=.9, color="#4a535d")
    a.text(.16, .03, "No update = 0", transform=a.transAxes, fontsize=7.1, color="#4a535d")
    a.set(yticks=x, yticklabels=LABELS, ylim=(3.55, -.55), xlim=(-3, 18), xticks=[0, 4, 8, 12, 16],
          xlabel=r"Mean net gain ($10^{-6}$)")
    a.set_title("(a) Recalibration benefit", loc="left", fontweight="bold", pad=12)
    a.grid(axis="x")
    b.axvline(0, ls="--", lw=.9, color="#4a535d")
    for i, result in enumerate(data["paired"]):
        eff = result["mean"] * 1e6
        lo, hi = np.array(result["ci95"]) * 1e6
        b.errorbar(eff, i, xerr=[[eff-lo], [hi-eff]], fmt=MARKERS[i+1], color=COLORS[i+1],
                   capsize=2.8, ms=3.4 if result["baseline"] == "GSC_style" else 5.5, elinewidth=1.2)
        mantissa, exponent = f"{result['holm_p']:.1e}".split("e")
        label = rf"${mantissa}\times 10^{{{int(exponent)}}}$"
        b.text(.98, i, label, transform=b.get_yaxis_transform(), ha="right", va="center",
               fontsize=7.5, color="#435161")
    b.set(yticks=np.arange(3), yticklabels=LABELS[1:], ylim=(2.5, -.55), xlim=(-17, 5.8),
          xticks=[-15, -10, -5, 0, 5], xlabel=r"Our method minus baseline ($10^{-6}$)")
    b.text(.98, 1.07, r"$p_{\rm Holm}$", transform=b.transAxes, ha="right", fontsize=8)
    b.set_title("(b) Paired loss difference", loc="left", fontweight="bold", pad=12)
    b.grid(axis="x")
    width = .31
    for offset, metric, color, label in [
        (-width/2, "harms", "#72869a", "Any loss increase"),
        (width/2, "material", "#ca8346", r"Loss increase $>10^{-5}$"),
    ]:
        n = np.array([row[metric] for row in data["methods"]])
        c.bar(x+offset, 100*n/data["tasks"], width, color=color, label=label, zorder=3)
        for i, count in enumerate(n):
            c.text(i+offset, 100*count/data["tasks"]+.7, str(count), ha="center",
                   fontsize=7.4, color="#425469" if offset < 0 else "#8d572f")
    c.set(xticks=x, xticklabels=LABELS, ylim=(0, 42), ylabel="Tasks with loss increase (%)")
    c.set_title("(c) Observed loss-increase events", loc="left", fontweight="bold", pad=12)
    c.legend(frameon=False, loc="upper right", ncol=2)
    c.grid(axis="y")
    c.set_axisbelow(True)
    # Match the original image dimensions and pixel-density convention used by
    # the LaTeX trim. The caption supplies experimental conditions.
    buffer = io.BytesIO()
    fig.savefig(buffer, format="png", dpi=360)
    plt.close(fig)
    buffer.seek(0)
    with Image.open(buffer) as img:
        target = out / "figure_4.png"
        resized = img.convert("RGB").resize((2048, 1683), Image.Resampling.LANCZOS)
        resized.save(target)
