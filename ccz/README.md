# Open-system CCZ comparison

Run from the repository root with the versions in `requirements.txt`.

```sh
python -B ccz/replay.py --out ../results/ccz
python -B ccz/fresh.py --seed 64101 --scene natural
python -B ccz/scan.py --cell 10 --seed 7624101 --scene mixed_boundary
```

The replay rebuilds Fig. 4, Tables II–III and the fixed-projection screen check. It reconstructs the diagnostic and supplemental observations for the 400-task benchmark from the stored counts, verifies per-method resource ledgers, and checks candidate construction against the archived prospective target-loss bounds. The two simulation drivers independently propagate the 3,960 waveform segments, generate new counts from the specified streams and evaluate the final pulses. Use `--all` with either driver to run its complete cohort. To rebuild just the statistics and figure, use `python -B ccz/results.py --out ../results/ccz`.

## Reference solver environment

For the strict reconstruction of all 400 optimizer decisions, use the reference Windows x86-64 Anaconda environment with CPython 3.14.6, MKL 2025.0.0, NumPy 2.4.6 and SciPy 1.18.0. The archived Windows builds are `numpy=2.4.6=py314h650627e_0`, `numpy-base=2.4.6=py314h5fb32f3_0`, `scipy=1.18.0=py314h176032c_0` and `blas=1.0=mkl`. This environment reproduces all 58,400 benchmark histograms and the candidate and deployment checks in `replay.py`.

With CPython 3.14.7 and the PyPI wheels at the same package versions, one reconstructed candidate coefficient differed from the archive by `2.81e-8`, exceeding the replay tolerance of `2e-8`. The signed-record analysis (`results.py`) reproduces the benchmark means and paired intervals with either environment.

## Measurement and correction

All four protocols use the same pulse family and physical correction bound. Our method uses the joint posterior to construct a provisional correction. It takes the projected mean if both screens pass and otherwise tries a target-loss correction or retains the pulse. It also minimizes the quadratic target-loss objective subject to the channel-risk constraints. This additional candidate replaces the provisional decision when it passes both prospective screens and lowers the target-loss upper bound by more than `1e-12`. The search reuses the two supplemental histograms. The true drift is used to generate observations and score the deployed pulse.

| Benchmark result | Mean target-loss reduction (×10⁻⁶) | Tasks with increased loss | Supplemental settings | Supplemental shots | Supplemental CCZ calls |
| --- | ---: | ---: | ---: | ---: | ---: |
| Our method | 17.662 | 0 | 2 | 360,000 | 1,440,000 |
| ORBIT adaptation | −0.668 | 137 | 4 | 680,000 | 1,360,000 |
| SVD adaptation | −0.902 | 136 | 4 | 680,000 | 1,360,000 |
| GSC adaptation | 10.300 | 78 | 4 | 360,000 | 1,440,000 |
| Provisional update (paired ablation) | 12.253 | 1 | 2 | 360,000 | 1,440,000 |

The benchmark comprises seeds 64101–64300 and two boundary offsets per seed. The scenario cohort uses 40 different seeds (7624101–7624140) and the same two offsets in each of 32 conditions. The eight small matched random-drift points were evaluated first, then the same seeds were extended to the other 24 conditions. Both cohorts count every task, including holds and harmful deployments. Net gain is loss before minus loss after. Both boundaries stay together in each of 100,000 paired bootstrap draws, with the same seed draw for every compared method and radius. The individual figure intervals are pointwise. The interval for the six equally spaced radii averages over both boundaries and all six radii within each seed.

## Inputs and outputs

| File or directory | Contents |
| --- | --- |
| `data/main_ccz.jsonl.gz` | The benchmark's original diagnostic counts, all 58,400 supplemental histograms and ledgers. Its `Proposed` entry stores the provisional update. |
| `data/benchmark_decisions.jsonl.gz` | Additional candidates, prospective bounds and selected benchmark corrections, joined to the preceding file by seed and boundary. |
| `data/{benchmark,scan}_tasks.csv.gz` | Every signed outcome, decision and actual resource charge. `Constrained` is our reported method. `Original` is the provisional-update ablation. |
| `data/scenario_protocol.json`, `data/scan_observations.csv.gz` | All condition definitions, physical model perturbations, start points, bootstrap seed, and a checksum per validation task covering the simulated phase counts and four protocols' supplemental counts. |
| `data/nominal_scoring.csv.gz`, `data/choi_remainder.csv` | Paired ideal-target and nominal-channel scores for the six evenly spaced radii, extra nominal model evaluations and the independent absolute Choi-remainder check. |
| `model/`, `simulation/` | Waveform, control and measurement bases, posterior, both candidate searches, screened selection, comparison protocols, and the open-system propagators. |
| `figure_4_ccz.pdf`, `benchmark_estimates.csv`, `scan_estimates.csv` | Reconstructed Fig. 4(a–g), mean gains, paired differences and pointwise 95% intervals. Panel (b) reports final-loss differences. Panel (g) shows mean absolute ideal-target loss before and after recalibration at all ten matched random-drift radii. Each mean averages the two offsets per physical seed. |
| `table_II_A.csv`, `table_II_B.csv`, `table_III.csv`, `all_scenarios.csv` | Benchmark, nine displayed validation conditions, protocol comparison, and all 32 scenario means. The scenario tables include the count of paired tasks on which our gain strictly exceeds all three adaptations and the bootstrap bounds for mean loss before and after recalibration. |
| `screening.csv`, `projected_transfer.csv`, `mechanism.json` | Fixed-projection screen and transfer checks, six-radius performance and nominal-pulse decomposition, the Choi-remainder maximum, and the total number of tasks exceeding all three adaptations. |

The model's nominal dissipation rates remain fixed in the controller while the physical plant changes in the mismatch conditions. The solver starts from two fixed points in the six physical coordinates. The additional candidate averaged 13.0 extra nominal-channel evaluations over the six evenly spaced random-drift radii. [License and attribution](../RIGHTS.md)
