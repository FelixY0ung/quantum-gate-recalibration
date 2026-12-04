# Projected-candidate and first-order Choi checks

Run `python -B extension/analyse.py --out ../results/extension` to reproduce the fixed-projection mechanism checks. The main four-method benchmark and the 32-condition scan in Fig. 4 and Table II use the complete CCZ decision rule. [CCZ reproduction guide](../ccz/README.md)

The 12-seed amplitude and direction study measures the error of the first-order Choi prediction relative to the full-channel change in Frobenius norm. The random-direction mean rises from 0.083% at norm 0.01 to 0.831% at 0.10. The archive also retains the two individual dissipation perturbations from this study. Its plots and `scan_cells.csv` describe the projected-candidate check.

`tolerance_replay.csv` uses the first projected candidate on the 400 benchmark tasks. Keeping the target-loss screen fixed, channel tolerances of 0, 10⁻⁷, 10⁻⁶ and 10⁻⁵ admit 260, 261, 263 and 263 projections. The [Fig. 3 script](../tolerance/plot_figure3.py) verifies the archived outcomes at the four tolerances for the complete candidate-selection and deployment rule. The separate `ccz/replay.py` command reconstructs the 3% and 10% control-transfer checks for the projected candidate on the same 400 task identities.
