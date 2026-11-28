# Quantum-gate recalibration through measurements targeted at diagnostic blind spots

Research support package for the English PRA manuscript, **revision R17**, assembled on 2026-11-28. Begin with the archived measurements and outcomes to reproduce the numerical comparisons. The CCZ simulator and single-qubit sampler provide separate paths from the model and seeds to new calculations. [中文使用说明](README_zh.md) · [Licenses and attribution](RIGHTS.md)

## Run the numerical checks

From the extracted package root, first verify its contents with `python -B verify.py --strict`. The command uses only the Python standard library. For numerical work, install the versions in `requirements.txt` in a Python 3.14 environment. Supply an output directory outside the extracted package to keep the source tree clean.

```sh
python -B -m pip install -r requirements.txt
python -B ccz/replay.py --out ../results/ccz
python -B studies/reproduce.py --out ../results/studies
python -B extension/analyse.py
```

To regenerate a primary CCZ task with all four reported methods, run `python -B ccz/fresh.py --seed 64101 --scene natural`. Its `--all` mode regenerates all 400 cases and takes substantially longer. The finite-count study and exact rational witness have separate entry points:

```sh
python -B studies/single_qubit/finite_count_study.py --out ../results/counts
python -B studies/single_qubit/exact_finite_count_witness.py --witness ../results/counts/witness.json --out ../results/counts
python -B studies/reproduce.py --replay-dir ../results/counts --out ../results/studies
```

## Locate a result

| Manuscript result | Released evidence and entry point |
| --- | --- |
| Fig. 1(b–d), diagnostic blind spots | Open-model numerical witnesses in `studies/data/`. Panel (a) is a conceptual diagram. |
| Fig. 2, measurement design | Response matrices, singular spectrum and allocation curves in `studies/`. |
| Table I and Fig. 3, internal comparisons | Paired outcome records in `studies/`. The table's 40-task inference study and 240-task deployment comparisons have different denominators. The figure's 64 development tasks and 40 reference tasks are reported separately. |
| Fig. 4 and Tables II–III, constrained CCZ comparison | Frozen protocols, simulation counts, per-task outcomes, model and reconstruction scripts in `ccz/`. The sample is 200 physical seeds with two scenes each. The paired intervals cluster by seed, and the archived multiple-testing family is preserved. |
| Fig. 5, finite-count amplitude choice | 10,240 simulated tasks, sampler, archived counts and an exact single-qubit witness in `studies/single_qubit/`. |
| Fig. 6, native CZ | Selection and independent-validation protocol, aggregate schema and MIT-licensed analysis script in `hardware/`. Recomputing device measurements requires separate access to the aggregates. |
| Three mathematical propositions | Lean 4.19.0 project, locked mathlib revision, proof index and checking instructions in `lean/`. Proofs apply under the stated mathematical assumptions. |
| Follow-up on drift, dissipation and tolerances | `extension/` contains 228 additional simulated tasks (19 conditions sharing 12 new seeds), plus a four-tolerance replay of the original 400 fixed candidates. These follow-up outcomes postdate R17. |

**Reading the main comparison.** Net gain is the pre-update target loss minus the loss after the deploy-or-hold decision. A hold counts as zero. Means include all 400 tasks. The proposed method has mean gain 10.780 in units of 10⁻⁶ and one task with an increased target loss. Adding the target-loss screen reduces harmful deployments from 82 to one with the candidate and observations held fixed. The proposed method uses two supplemental settings, 376,384 shots and 1,501,440 CCZ calls per task. The three measures count different resources. Full comparator values appear in the regenerated Table II.

Run `python -B lean/verification/check.py` for the offline source-digest and proof-transcript checks. To compile the formal proofs, use the Lake commands in the [Lean guide](lean/README.md).

## Version anchors

These SHA-256 digests identify the exact R17 manuscript files used to map results. The manuscript itself is not part of this archive.

| R17 reference file | SHA-256 |
| --- | --- |
| English LaTeX source | `fa3ffde52386f00b495f6aa4ea6810c885ec0eb8039584de2d4566719e852644` |
| English PDF | `fffe0705758550a2462b6f08943834ee0b7ffe1360fbb2e20169e1c4cccb4ad5` |

For citation, use the manuscript title, revision R17, the package date and the release ZIP's SHA-256 digest. The separate file `MANIFEST.sha256` contains digests for the extracted files. See the [release verification record](VERIFICATION.md) for the numerical checks, tested seeds and proof checks.
