# Open-system CCZ recalibration

The primary comparison covers 200 physical seeds (64101–64300), each with a natural and a mixed boundary offset. All four methods use the same pulse family, nominal model, measurement library, and resource ceilings. The baseline condition has unit budget and zero control-transfer mismatch.

## Reproduce the reported results

Run these commands from the repository root after installing the pinned Python requirements.

```sh
python -B ccz/replay.py --out ../results/ccz
python -B ccz/fresh.py --seed 64101 --scene natural
python -B ccz/fresh.py --seed 64300 --scene mixed_boundary
```

The replay reconstructs the two-setting allocation from 8,664 settings and checks it against the frozen allocation. It reads the 400 primary tasks, checks histogram totals and resource use, compares statistics with the archived reference values, and writes the following outputs.

| Output | Manuscript result |
| --- | --- |
| `table_II.csv`, `task_outcomes.csv` | Four methods, including holds, with target-loss changes, harmful deployments, shots and CCZ calls |
| `table_III.csv` | Settings, pulse queries, shots and depths for the three adaptations |
| `paired.csv`, `figure_4_data.json`, `figure_4.png` | Paired contrasts and Fig. 4(a–c) |
| `screening.csv` | Fixed-posterior, fixed-candidate comparison of the three deployment rules |
| `control_transfer_means.csv` | Mean gain for the proposed method at 3% and 10% transfer mismatch, for the same 400 task identities at each level |

The fresh driver propagates the 3,960 waveform segments under fixed dissipation, samples both phase diagnostics, and runs the proposed, ORBIT, GSC and SVD protocols. For each task it checks the nominal target loss, 142 supplemental histograms, tested and deployed corrections, before/after losses and resource ledgers against the archive. Use `python -B ccz/fresh.py --all` to propagate all 400 primary tasks.

## Statistics and inputs

A hold contributes zero gain. For paired differences, subtract the comparator's deployed target loss from that of the proposed method and average the two scenes within each physical seed. The replay uses 20,000 bootstrap resamples and 100,000 sign randomizations with the original random streams. As specified in the paper, the three reported tests retain the original four-test Holm adjustment. The single archived raw p-value of the unreported fourth test is the only extra input needed to compute that adjustment. The replay derives the three reported raw p-values from the records.

- `data/main_ccz.jsonl.gz` contains the final reported method records in seed-paired order. Each task includes the two sets of simulated diagnostic counts, the joint histograms, the controls used for each query, the final pulse correction and the full resource ledger. The original counts for each arm comprise 16 binomial counts (512 shots each), for depths 1, 2, 4 and 8, two inputs, and real and imaginary components. Each supplemental record holds eight three-bit outcome counts in binary order.
- `data/control_transfer.csv` contains the before/after losses for the two published mismatch levels. The replay checks task identities against the primary cohort.
- `model/` supplies the waveform, control basis, and nominal gate and measurement responses. `allocation.py` implements the shot-batch allocation and feasible exchanges described in Sec. III C. `simulation/` implements the open-system plant, joint inference and screened update, and the three reported comparison protocols.
- `data/archived_summary.json` gives reference values for the numerical checks. `data/provenance.json` records the source commit and input digests. License terms are listed in [RIGHTS.md](../RIGHTS.md).
