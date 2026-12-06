# First-order Choi prediction under random drift

Section VI C reports the accuracy of the first-order prediction of the channel change. Run `python -B extension/analyse.py --out ../results/extension` from the repository root. For each seed the script divides the Frobenius norm of the prediction residual by the norm of the simulated channel change. It then averages these ratios at each radius and writes the dimensionless means to `scan_cells.csv`.

The data contain all 12 seeds (9812401–9812412) at each of four drift norms, 0.01, 0.03, 0.06 and 0.10, with the nominal damping and dephasing rates. Each row retains the original channel norms, projected-candidate loss and deployment decision. The mean relative error rises from 0.083% at 0.01 to 0.831% at 0.10.

The [CCZ comparison](../ccz/README.md) provides the complete decision rule, four-method drift and model-perturbation comparisons, and the projected-candidate control-transfer checks. The [Fig. 3 script](../tolerance/plot_figure3.py) reproduces the complete rule at four channel tolerances.
