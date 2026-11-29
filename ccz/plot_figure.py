"""Plot the numerical panels from the reconstructed CCZ outcomes."""
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

METHODS = ('Proposed', 'ORBIT_style', 'GSC_style', 'SVD_style')
LABELS = ('Our method', 'ORBIT', 'GSC', 'SVD')
COLORS = ('#245E9B', '#C47A43', '#418568', '#7B8795')
MARKERS = ('D', 'o', 's', 'v')


def render(data, out):
    plt.rcdefaults()
    plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 8.2, 'axes.labelsize': 8.2,
                        'axes.titlesize': 9.2, 'xtick.labelsize': 7.7, 'ytick.labelsize': 7.7,
                        'legend.fontsize': 7.5, 'axes.spines.top': False, 'axes.spines.right': False,
                        'axes.edgecolor': '#BAC4CE', 'axes.linewidth': .75, 'grid.color': '#E5EAF0',
                        'grid.linewidth': .6, 'pdf.fonttype': 42, 'ps.fonttype': 42,
                        'savefig.facecolor': 'white'})
    fig = plt.figure(figsize=(7.3, 6.0))
    gs = fig.add_gridspec(2, 2, height_ratios=[1, .84])
    a, b, c = fig.add_subplot(gs[0, 0]), fig.add_subplot(gs[0, 1]), fig.add_subplot(gs[1, :])
    fig.subplots_adjust(left=.10, right=.98, top=.92, bottom=.10, hspace=.63, wspace=.39)
    x = np.arange(len(METHODS))
    a.axhspan(-.48, .48, color='#F0F5FC', zorder=0)
    means = np.array([q['mean_gain'] for q in data['methods']]) * 1e6
    ci = np.array([q['gain_ci95'] for q in data['methods']]) * 1e6
    for i in x:
        a.errorbar(means[i], i, xerr=[[means[i] - ci[i, 0]], [ci[i, 1] - means[i]]],
                   fmt=MARKERS[i], color=COLORS[i], ms=5.5, capsize=2.5, elinewidth=1.2, zorder=3)
        a.text(.98, i, f'{means[i]:.3f}', transform=a.get_yaxis_transform(), ha='right', va='center',
               fontsize=7.2, color=COLORS[i], fontweight='bold' if i == 0 else 'normal')
    a.axvline(0, ls='--', lw=.9, color='#4A535D')
    a.text(.035, .03, 'No update = 0', transform=a.transAxes, fontsize=7.1, color='#4A535D')
    a.set_yticks(x, LABELS)
    a.set_ylim(len(METHODS) - .45, -.55)
    a.set_xlim(-3, 16.6)
    a.set_xticks([0, 4, 8, 12, 16])
    a.set_xlabel(r'Mean net gain ($10^{-6}$)')
    a.set_title('(a) Recalibration benefit', loc='left', fontweight='bold', pad=12)
    a.grid(axis='x')
    b.axvline(0, color='#4A535D', ls='--', lw=.9)
    low = high = 0.
    for i, q in enumerate(data['paired']):
        eff = q['mean'] * 1e6
        lo, hi = np.array(q['ci95']) * 1e6
        low, high = min(low, lo), max(high, hi)
        b.errorbar(eff, i, xerr=[[eff - lo], [hi - eff]], fmt=MARKERS[i + 1], color=COLORS[i + 1],
                   ms=5.5, capsize=2.5, elinewidth=1.2)
        mantissa, exponent = f"{q['holm_p']:.1e}".split('e')
        ptext = rf'${mantissa}\times 10^{{{int(exponent)}}}$'
        b.text(.98, i, ptext, transform=b.get_yaxis_transform(), ha='right', va='center',
               fontsize=7.5, color='#435161')
    b.set_yticks(range(len(data['paired'])), LABELS[1:])
    b.set_ylim(len(data['paired']) - .5, -.55)
    b.set_xlim(low - .6, high + max(3.4, (high - low) * .34))
    b.text(.98, 1.07, r'$p_{\rm Holm}$', transform=b.transAxes, ha='right', fontsize=8)
    b.set_xlabel(r'Our method minus baseline ($10^{-6}$)')
    b.set_title('(b) Paired loss difference', loc='left', fontweight='bold', pad=12)
    b.grid(axis='x')
    harms = np.array([q['harms'] for q in data['methods']])
    material = np.array([q['material'] for q in data['methods']])
    width = .31
    c.bar(x - width / 2, harms / 4, width, color='#72869A', label='Any loss increase', zorder=3)
    c.bar(x + width / 2, material / 4, width, color='#CA8346', label=r'Loss increase $>10^{-5}$', zorder=3)
    for i in x:
        c.text(i - width / 2, harms[i] / 4 + .7, str(harms[i]), ha='center', fontsize=7.4, color='#425469')
        c.text(i + width / 2, material[i] / 4 + .7, str(material[i]), ha='center', fontsize=7.4, color='#8D572F')
    c.set_xticks(x, LABELS)
    c.set_ylim(0, max(34, float(harms.max() / 4 + 7.5)))
    c.set_ylabel('Tasks with loss increase (%)')
    c.set_title('(c) Observed loss-increase events', loc='left', fontweight='bold', pad=12)
    c.legend(frameon=False, loc='upper right', ncol=2)
    c.grid(axis='y')
    c.set_axisbelow(True)
    fig.text(.10, .047, 'Open-system CCZ; constrained measurements; 400 tasks / 200 seeds; 95% cluster intervals.', fontsize=6.8, color='#667587')
    fig.text(.10, .025, 'Gain = before - after (higher is better). Paired tests use Holm adjustment.', fontsize=6.8, color='#667587')
    fig.savefig(out / 'figure_4.png', dpi=360)
    plt.close(fig)
