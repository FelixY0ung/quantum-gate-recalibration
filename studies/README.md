# Internal open-model studies and single-qubit count simulation

These files support Figs. 1(b–d), 2, 3 and 5, Table I and the corresponding numerical statements in manuscript R17. Figure 1(a) is the workflow illustration. The single-qubit counts are simulated binomial observations. The open-system examples use simulated CCZ and CZ channels with fixed damping and dephasing.

## Running the analyses

From the package root, use Python with NumPy, SciPy and Matplotlib. The following command reads the archived inputs, checks all 10,240 single-qubit decisions and scores, reconstructs Table I and writes four figures and `study_summary.json` to a separate directory. Omit `--out` for a read-only numerical check. The figures reproduce the plotted quantities using a new layout.

```bash
python -B studies/reproduce.py --out results/internal
```

To repeat the single-qubit simulation from its seeds, run these commands in order. The exact certificate uses the standard library. The final command checks every regenerated success count, the floating-point witness and the exact rational certificate against the archive.

```bash
python -B studies/single_qubit/finite_count_study.py --out results/counts
python -B studies/single_qubit/exact_finite_count_witness.py --witness results/counts/witness.json --out results/counts
python -B studies/reproduce.py --replay-dir results/counts --out results/internal
```

To verify only the predeclared witness, run `python -B studies/single_qubit/exact_finite_count_witness.py --out results/exact`. It reads the archived witness by default. Python 3.14.6, NumPy 2.4.6, SciPy 1.18.0 and Matplotlib 3.11.0 were used to test this directory.

## Manuscript-to-data map

| R17 item | Files under this directory | Level of evidence and check |
| --- | --- | --- |
| Fig. 1(b–d), diagnostic blind direction and boundary correction | `data/figure1_witness.json`, `data/three_qubit_ccz_responses.npz` | Twelve deterministic responses at six signed-amplitude pairs, plus two boundary-correction methods at eight offsets. Records include diagnostic residuals, nominal-channel distance, target loss, blind direction and boundary-correction history. The script checks the null diagnostic derivative and reconstructs the quadratic prediction from the channel derivative. Finite-amplitude points are archived propagated values. |
| Fig. 2(a) and the open-model ranks | `data/*_responses.npz`, `data/figure2_reference_curves.json` | Finite-difference diagnostic and channel Jacobians for both models. The script computes the diagnostic nullspace, singular values, ranks and cumulative squared spectral weight. Diagnostic rank is 2 for both models. Hidden rank is 251 for CCZ and 6 for CZ. |
| Fig. 2(b), fixed measurement allocations | `data/three_qubit_ccz_responses.npz`, `data/figure2_selected_settings.csv`, `data/figure2_reference_curves.json` | The sensitivity and covariance blocks cover all 14 distinct settings used across the three frozen allocations. The CSV gives the product input, joint Pauli readout, depth and shots for each method. Posterior variance is recalculated after adding each recorded setting with its full prespecified shot allocation, in ascending original setting index. The design library for this 253-coordinate model contained 384 settings. |
| Fig. 3(a), blind-component ablation | `data/figure3_development.csv` | Paired task-level losses for 64 development tasks over 32 physical seeds. The script holds each recorded decision fixed. Held tasks receive their pre-correction loss in both columns. Each line in the plot connects the two means for one seed. |
| Fig. 3(b), risk and candidate outcome | `data/figure3_reference.csv` | Forty reference tasks over 20 physical seeds. `posterior_upper_change` and the difference between candidate and pre-correction target losses give the scatter coordinates. All 21 accepted candidates improve actual target loss. Four of the 19 held candidates would have improved it. |
| Table I, first row | `data/table1_inference.csv` | Three estimators on the same records from 40 CCZ tasks over 20 seeds, using the original allocation. The historical column `post_infidelity` is the nominal-channel distance. `post_target_infidelity` is the distinct ideal-target loss. The script checks the posterior mean and covariance discrepancies reported by the sequential and joint calculations. |
| Table I, last two rows | `data/table1_deployments.csv` | For each model, one baseline and one guarded QR result for each of 240 tasks over 120 seeds, at full budget and zero mismatch. Each paired confidence interval uses 20,000 bootstrap draws of the physical seeds after averaging the two within-seed differences. CCZ uses no update as baseline. CZ uses original diagnostics with screening. |
| Fig. 5 and the finite-count witness | `single_qubit/data/counts.jsonl`, `summary.json`, `witness.json`, `exact_witness.json` in the same directory | Four physical drift configurations, five budgets, 512 repetitions per cell. Each row contains the integer successes `k`, shots `n`, selected correction, bound, interval coverage and independently scored gain. The record unit is a binomial count for a batch. The two scripts rerun count generation and certify the separate predeclared witness using rational enclosures. |

The internal open-model records support reanalysis from archived Jacobians, scores and decisions. For Figs. 1–3 and Table I the release starts after full-pulse propagation. Figure 2(b) starts from the published allocations. Original waveform integrations, all candidate-library allocations and underlying joint outcome streams for those internal comparisons are outside this directory. The finite-count example includes the model and sampling program from before data generation.

## Numerical conventions and checks

- The stored matrix `B` in both response files already includes the factor `sqrt(D/2)` for Hilbert dimension `D`. The script applies it directly to the diagnostic nullspace. The singular-value threshold is `max(1e-8, 1e-10 * s_max)`.
- For Fig. 2(b) the stored prior and original-diagnostic covariance are combined with each selected setting’s full seven-moment covariance divided by the number of shots. Normalization uses the original-diagnostics-only variance. At four settings the values in gate-weighted, full-response QR and kernel QR order are 0.4110, 0.5763 and 0.5864.
- Table I reports raw dimensionless distances in the input CSVs. Multiplying by a million yields the manuscript units. The plug-in and joint estimates give 88.0983 and 4.96190. The paired differences for the deployment comparisons are −0.28836 for CCZ and −253.335 for CZ. Recorded QR losses exceed their pre-update values by more than a millionth in 2 CCZ tasks for nominal-channel distance and 71 for ideal-target loss.
- For the count simulation, true drift enters only the binomial generator and outcome scorer. The decision consumes `k`, `n`, the nominal model, the prior and the candidate cap. All-task means include holds at zero gain. Positive-axis acceptance rises from 68/512 to 512/512. One zero-drift deployment at 1,024 shots harms the target after a coverage failure. The separate 5,446/10,000 witness selects an amplitude of 0.04. The calculated sufficient budget for the positive-axis case rounds up to 4,982 shots.

`provenance.json` identifies the project-relative frozen sources, original SHA-256 digests and field selections for each extract. Fig. 3 and Table I refer to separate historical studies. Their task sets and control rules are specified separately above.

