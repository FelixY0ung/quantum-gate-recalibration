# Internal open-model studies and single-qubit count simulation

These files support Figs. 1(b–d), 2, 3 and 5, Table I and the corresponding numerical statements in the manuscript. Figure 1(a) is the workflow illustration. The single-qubit counts are simulated binomial observations. The open-system examples use simulated CCZ and CZ channels with fixed damping and dephasing.

## Running the analyses

From the package root, use Python with NumPy, SciPy and Matplotlib. The following command reads the archived inputs, checks all 10,240 archived single-qubit counts and recalculated outcomes, reconstructs Table I and writes four figures and `study_summary.json` to a separate directory. Omit `--out` for a read-only numerical check. The figures reproduce the plotted quantities using a new layout.

```bash
python -B studies/reproduce.py --out ../results/internal
```

To repeat the single-qubit simulation from its fixed seed, run these commands in order. The exact certificate uses the standard library. The final command checks every regenerated success count, the floating-point witness and the exact rational certificate against the archive.

```bash
python -B studies/single_qubit/finite_count_study.py --out ../results/counts
python -B studies/single_qubit/exact_finite_count_witness.py --witness ../results/counts/witness.json --out ../results/counts
python -B studies/reproduce.py --replay-dir ../results/counts --out ../results/internal
```

To verify only the predeclared witness, run `python -B studies/single_qubit/exact_finite_count_witness.py --out ../results/exact`. It reads the archived witness by default. Python 3.14.6, NumPy 2.4.6, SciPy 1.18.0 and Matplotlib 3.11.0 were used to test this directory.

The witness in `witness.json` uses a prescribed half-width of 0.014 at 10,000 shots. The sufficient budget of 4,982 in Fig. 5 uses the standard Hoeffding half-width at each shot count. For a wider prescribed half-width, use the general condition preceding Eq. (36).

## Data scope

| Manuscript item | Inputs and calculation |
| --- | --- |
| Fig. 1(b–d) and Fig. 2(a) | The two model response matrices give the hidden ranks. The archived finite-amplitude diagnostic and channel responses in `data/figure1_witness.json` determine the blind-direction and boundary panels. |
| Fig. 2(b) | `data/figure2_selected_settings.csv` gives the settings and shot allocations for the three measurement designs. The matrix blocks in `three_qubit_ccz_responses.npz` give their diagnostic and supplemental sensitivities and measurement covariances. |
| Fig. 3 | `data/figure3_development.csv` contains 64 tasks over 32 physical seeds for the blind-component ablation. `data/figure3_reference.csv` contains the predicted and actual loss changes for 40 tasks over 20 seeds. |
| Table I | `data/table1_inference.csv` records the plug-in, joint and sequential Gaussian estimates on shared observations for 40 tasks. The two Gaussian implementations are the inference check in Sec. VI B. `data/table1_deployments.csv` gives the full-budget, zero-mismatch QR comparisons for 240 tasks per model. Confidence intervals use 20,000 bootstrap resamples after pairing the two scenarios within each physical seed. |
| Fig. 5 and the finite-count example | `single_qubit/data/counts.csv.gz` records the integer binomial success counts with their case identifiers. The sampler reconstructs decisions, bounds, acceptance frequencies and all-task gains for four drift configurations and five budgets. The accompanying JSON records contain the model and published reference values, including the separately prescribed finite-count witness. |

For the internal open models, reconstruction starts from the finite-difference Jacobians, selected settings and simulated pulse-level outcomes. The stored gate matrix `B` includes the factor `sqrt(D/2)`. The hidden rank uses the spectrum of this matrix restricted to the diagnostic nullspace, with threshold `max(1e-8, 1e-10 * s_max)`. The CCZ weight matrix is `B.T @ B / 8`; uncertainty curves account for the seven-moment covariance of each selected setting. Source identities and hashes are listed in `provenance.json`.

The finite-count study supports regeneration from its model and seed. If the observed count interval falls entirely outside the probability range of the prior ball, the rule keeps the original pulse. Both endpoints of the model range are feasible. The replay checks both tails, endpoint overlap and a feasible correction. All 10,240 archived draws have a nonempty compatible set. A hold contributes zero gain. The archived sample includes the harmful zero-drift deployment at 1,024 shots.

