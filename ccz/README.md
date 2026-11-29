# Open-system CCZ recalibration

The primary comparison covers 200 physical seeds (64101–64300). Each seed generates a drift of norm 0.03 in the six-dimensional correction space and is paired with a natural and a mixed boundary offset. All four methods use the same pulse family, nominal model, measurement library and resource ceilings at zero control-transfer mismatch. The per-task totals include 16,384 original diagnostic shots and 61,440 CCZ calls for every method. Only our estimator uses the coefficients fitted to those diagnostics.

## Reproduce the reported results

Run these commands from the repository root after installing the pinned Python requirements.

```sh
python -B ccz/replay.py --out ../results/ccz
python -B ccz/fresh.py --seed 64101 --scene natural
python -B ccz/fresh.py --seed 64300 --scene mixed_boundary
```

The replay reconstructs the two-setting allocation from 8,664 settings. The proposed method tests the projected correction against both the channel-distance and target-loss screens. If either test fails, it uses the same posterior to construct a second candidate and applies both tests again. Across 400 tasks the method deployed 263 first candidates and 62 second candidates and held the original pulse on 75 tasks. All 62 second candidates reduced target loss. ORBIT and SVD independently remeasure the original pulse and two candidate pulses and select the pulse with the lowest measured return error. GSC uses two depth-four rounds.

| Method | Mean net gain (×10⁻⁶) | Tasks with increased loss | Supplemental settings | Supplemental shots | Supplemental CCZ calls |
| --- | ---: | ---: | ---: | ---: | ---: |
| Our method | 12.253 | 1 | 2 | 360,000 | 1,440,000 |
| ORBIT adaptation | −0.668 | 137 | 4 | 680,000 | 1,360,000 |
| SVD adaptation | −0.902 | 136 | 4 | 680,000 | 1,360,000 |
| GSC adaptation | 10.300 | 78 | 4 | 360,000 | 1,440,000 |

| Output | Manuscript result |
| --- | --- |
| `table_II.csv`, `task_outcomes.csv` | Four methods, including holds, with target-loss changes, harmful deployments, shots and CCZ calls |
| `table_III.csv` | The four methods' mean net gains, loss-increase counts, settings, pulse queries, shots per setting and circuit depths |
| `paired.csv`, `figure_4_data.json`, `figure_4.png` | Paired contrasts and Fig. 4(a–c) |
| `screening.csv` | First-candidate comparison of three deployment rules on a fixed posterior |
| `control_transfer_means.csv` | Mean gain for the first-candidate rule at 3% and 10% transfer mismatch, for the same 400 task identities at each level |

The fresh driver propagates the 3,960 waveform segments under fixed dissipation, samples both phase diagnostics, and runs the proposed, ORBIT, GSC and SVD protocols. Each task produces 146 supplemental histograms across the four protocols (2, 68, 8 and 68, respectively). The driver checks these histograms, pulse corrections, before/after losses and resource use against the archive. Use `python -B ccz/fresh.py --all` to propagate all 400 primary tasks.

## Statistics and inputs

A hold contributes zero gain and a loss increase contributes negative gain. For each paired comparison, subtract the comparator's final loss from that of the proposed method and average the two scenes within each physical seed. The replay uses 20,000 cluster bootstrap resamples, 100,000 paired sign randomizations and a Holm adjustment over the three comparisons. All three 95% intervals for the mean paired loss difference lie below zero.

- `data/main_ccz.jsonl.gz` contains the final reported method records in seed-paired order. Each task includes the two sets of simulated diagnostic counts, the joint histograms, the controls used for each query, the final pulse correction and the full resource ledger. The original counts for each arm comprise 16 binomial counts (512 shots each), for depths 1, 2, 4 and 8, two inputs, and real and imaginary components. Each supplemental record holds eight three-bit outcome counts in binary order.
- `data/control_transfer.csv` contains the before/after losses for the two published mismatch levels. The replay checks task identities against the primary cohort.
- `model/` supplies the waveform, control basis, and nominal gate and measurement responses. `allocation.py` implements the shot-batch allocation and feasible exchanges described in Sec. III C. For the six physical coordinates and one boundary coordinate, the replay checks that adding the two selected settings raises diagnostic rank from 2 to 7 and reduces the unresolved gate-response rank from 5 to 0. `simulation/` implements the open-system plant, joint inference and screened update, and the three comparison protocols.
- `data/archived_summary.json` gives reference values for the numerical checks. `data/provenance.json` records the source commit and input digests. License terms are listed in [RIGHTS.md](../RIGHTS.md).
