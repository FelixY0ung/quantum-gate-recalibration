# Open-system CCZ comparison

This directory supports Figure 4, Tables II and III, and the fixed-candidate screening comparison in the R17 manuscript. The study contains 400 simulated tasks. Each of the 200 physical drift seeds (64101 through 64300) appears once with a natural boundary offset and once with the sign-matched mixed-boundary offset. All primary tasks use unit budget and zero control-transfer mismatch.

## Read the results

| File | Contents |
| --- | --- |
| `results/table_II.csv` | Four manuscript methods, mean gain in units of 10⁻⁶, loss-increase counts, deployed candidates, supplemental settings, total shots and total CCZ calls |
| `results/table_III.csv` | Observed measurement schedules, verified for every task |
| `results/task_outcomes.csv` | One row per primary task and manuscript method, including holds and full-precision before/after losses |
| `results/paired.csv` | Paired mean loss differences, cluster-bootstrap intervals, raw and Holm-adjusted probabilities for the historical four-comparison family |
| `results/screening.csv` | Deployment, harm and foregone-benefit counts for each policy applied to the same candidate |
| `data/figure_4_manuscript.png` | Exact raster used by R17 |
| `data/archived_summary.json` | Corresponding main-task section of the frozen scientific summary, used for numerical validation |

Net gain equals ideal-target loss before the update minus loss after the deployment decision. The mean includes holds. Any increase uses a strict positive loss change. A material increase exceeds 10⁻⁵. Shots and calls include the common 16,384 original diagnostic shots and 61,440 original CCZ calls in addition to all method-specific measurements. The two supplemental settings used by our method consume 376,384 shots and 1,501,440 calls in total. GSC uses four settings, 256,384 shots and 301,440 calls.

## Reconstruct from sampled records

From the resource-package root, run the following command in the Python environment described below.

```sh
python -B ccz/replay.py --out reproduced/ccz
```

This command reads the original and replacement group records, validates all 800 group checksums and the 400 joins, independently charges each supplemental histogram against its setting and resource caps, writes the CSV tables above, and generates `figure_4_data.json` and `figure_4.png`. The PNG renders the reconstructed numerical panels. Its typography and rasterization may differ from the manuscript image. Re-running the command overwrites its named outputs in the chosen output directory.

Paired differences are ideal-target loss for our method minus ideal-target loss for the comparator. Both scenes are averaged within each seed. Percentile intervals use 20,000 bootstrap resamples of the 200 seed means. Sign randomization uses 100,000 draws at the same level with the original seeds and a plus-one correction. Holm adjustment includes all four prespecified comparisons. R17 displays ORBIT, GSC, and SVD. The fourth Bayesian comparison remains in the archived records and in `paired.csv` so that the multiplicity adjustment can be reproduced.

## Regenerate a task from the physics

```sh
python -B ccz/fresh.py --seed 64101 --scene natural
python -B ccz/fresh.py --seed 64300 --scene mixed_boundary
```

The driver generates the drift, evolves the 3,960 waveform segments with the open-system positive Gauss-3 propagator, draws new deterministic counts from the task seeds, runs all four manuscript controllers, scores the resulting channels, and compares the new counts, corrections, losses and resource ledger with the archived task. The finite-library geometry and nominal response arrays are frozen design inputs. The driver reads archived outcomes for comparison after generating each prediction. Use `python -B ccz/fresh.py --all` for a sequential physics rerun of all 400 tasks. This is substantially more expensive than the statistical reconstruction. Published endpoint evaluations use the open-system propagator. Sign choices in numerical SVDs or pivoted QR, floating-point behavior and random-number library versions can affect cross-platform bitwise replay.

The two commands above were tested in preparing the release. They reproduced all 142 supplemental histograms per task, the phase diagnostic counts, and the resource ledger for each of the four methods. Losses and correction coordinates matched within the tolerances encoded in `fresh.py`. All 400 tasks were independently replayed from recorded outcomes for the tables, resource audit, screening counts and paired statistics. The 400-task propagation switch is supplied for further replication.

## Source and data layout

- `data/main_ccz.jsonl.gz` contains all 400 original main-task groups in their original record order. Each group includes the planted drift coefficients, original diagnostic counts, per-method counts, controller outputs, offline losses, policy outcomes and simulation timing. Original diagnostics store two lists of 16 binomial success counts (512 shots each). Each list iterates depths 1, 2, 4, 8, both input states, then real and imaginary components.
- `data/external_search_v2.jsonl.gz` contains the 400 main-task groups selected from the complete 2,000-group search repair file. Each source line is preserved. Each replacement group names its original parent by digest. Use the original Proposed, GSC and Bayesian rows and the replacement ORBIT and SVD rows. The earlier ORBIT and SVD rows in the original file describe the superseded schedule. Each supplemental record provides a setting index, pulse correction, number of 10,000-shot batches and an eight-bin multinomial histogram. The simulation also records the underlying probabilities for audit.
- `data/frozen_ccz_protocol.json` and `data/frozen_search_protocol.json` give the prespecified schedules and original code hashes. They include historical jobs outside the primary cohort. `data/provenance.json` lists the release source identities. The R14 ZIP and the corresponding research-workspace files were checked against the original delivery hashes before selection. The pulse file retains the 63 steps' segment counts, durations and waveforms. `basis.json` retains the original basis. Both are compact exports of the model inputs. The four NPZ model inputs are byte-identical to their individually listed sources.
- `simulation/` contains the original numerical kernels and controller routines adapted to package-relative input paths. The fresh driver uses the final independent remeasurement protocol for the two search adaptations. All 17 ORBIT/SVD queries are physically propagated and charged. Their selected pulse minimizes the independently remeasured return failure across zero and the two best distinct search candidates. GSC uses a single four-setting round with ridge 0.1 and damping 0.7. A second round exceeds the supplemental analysis budget. The statistical driver verifies the observed schedules from stored histograms and the resource ledger.

## Software and reuse

The release check used Python 3.14.6, NumPy 2.4.6, SciPy 1.18.0, Numba 0.65.1 and Matplotlib 3.11.0. The statistical replay requires NumPy and Matplotlib. Fresh propagation also requires SciPy and Numba. To install the checked versions in a Python 3.14 environment, run the following command.

```sh
python -m pip install numpy==2.4.6 scipy==1.18.0 numba==0.65.1 matplotlib==3.11.0
```

The authors license this release's code under MIT and their simulation data under CC BY 4.0. Third-party Python packages are installed separately and retain their own licensing terms. [License scope and attribution](../RIGHTS.md)
