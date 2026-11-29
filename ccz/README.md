# Open-system CCZ recalibration

The primary comparison covers 200 physical seeds (64101–64300), each with a natural and a mixed boundary offset. All four methods use the same pulse family, nominal model, measurement library, and resource ceilings. The baseline condition has unit budget and zero control-transfer mismatch.

## Reproduce the reported results

Run these commands from the repository root after installing the pinned Python requirements.

```sh
python -B ccz/replay.py --out ../results/ccz
python -B ccz/fresh.py --seed 64101 --scene natural
python -B ccz/fresh.py --seed 64300 --scene mixed_boundary
```

The replay reconstructs the two-setting allocation from 8,664 settings and checks it against the frozen allocation. The proposed method tests the projected correction first, then tests a second candidate on the same observations if the first fails either screen. On 400 tasks it deploys 263 first candidates and 62 second candidates, and keeps the original pulse in 75 cases. GSC uses four depth-four settings with 60,000 shots per setting in round one and 30,000 in round two. Both methods use 360,000 supplemental shots and 1,440,000 supplemental CCZ calls per task. Their all-task mean net gains are 12.253 and 10.300 in units of `10^-6`.

| Output | Manuscript result |
| --- | --- |
| `table_II.csv`, `task_outcomes.csv` | Four methods, including holds, with target-loss changes, harmful deployments, shots and CCZ calls |
| `table_III.csv` | Settings, pulse queries, shots and depths for the three adaptations |
| `paired.csv`, `figure_4_data.json`, `figure_4.png` | Paired contrasts and Fig. 4(a–c) |
| `screening.csv` | First-candidate comparison of three deployment rules on a fixed posterior |
| `control_transfer_means.csv` | Mean gain for the first-candidate rule at 3% and 10% transfer mismatch, for the same 400 task identities at each level |

The fresh driver propagates the 3,960 waveform segments under fixed dissipation, samples both phase diagnostics, and runs the proposed, ORBIT, GSC and SVD protocols. Each task produces 146 supplemental histograms across the four protocols (2, 68, 8 and 68, respectively). The driver checks these histograms, pulse corrections, before/after losses and resource use against the archive. Use `python -B ccz/fresh.py --all` to propagate all 400 primary tasks.

## Statistics and inputs

A hold contributes zero gain and a loss increase contributes negative gain. For each paired comparison, subtract the comparator's final loss from that of the proposed method and average the two scenes within each physical seed. The replay uses 20,000 cluster bootstrap resamples, 100,000 paired sign randomizations and a Holm adjustment over the three external comparisons. Against matched GSC, the mean paired loss difference is −1.953 with a 95% interval of [−2.370, −1.539] in units of `10^-6`.

- `data/main_ccz.jsonl.gz` contains the final reported method records in seed-paired order. Each task includes the two sets of simulated diagnostic counts, the joint histograms, the controls used for each query, the final pulse correction and the full resource ledger. The original counts for each arm comprise 16 binomial counts (512 shots each), for depths 1, 2, 4 and 8, two inputs, and real and imaginary components. Each supplemental record holds eight three-bit outcome counts in binary order.
- `data/control_transfer.csv` contains the before/after losses for the two published mismatch levels. The replay checks task identities against the primary cohort.
- `model/` supplies the waveform, control basis, and nominal gate and measurement responses. `allocation.py` implements the shot-batch allocation and feasible exchanges described in Sec. III C. `simulation/` implements the open-system plant, joint inference and screened update, and the three reported comparison protocols.
- `data/archived_summary.json` gives reference values for the numerical checks. `data/provenance.json` records the source commit and input digests. License terms are listed in [RIGHTS.md](../RIGHTS.md).
