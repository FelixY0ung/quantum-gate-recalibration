# Native CZ conditional-response measurements

The experiment varied a single scale of the deployed native CZ pulse. The control input was `b` and the expected measured output was `bb`. With authorized access to the nine-row aggregate table, run `python hardware/check.py /path/to/conditional_response.csv` from the package root. The public archive provides the analysis code, protocol description and input schema. Hardware measurements are outside the release's simulation-data license and are omitted.

## G24 aggregate input for Fig. 6

| CSV field | Meaning |
| --- | --- |
| stage | `scan_reference` is the drift setting, `scan_candidate` the four candidate scales, and `validation` the independent measurements after selection. |
| branch, scale | Control input bit and dimensionless pulse-amplitude multiplier. The drift reference is 0.84. |
| submissions, requested_per_submission, total_shots | Number of independent submissions, measurements requested in each, and total valid recorded measurements. |
| raw_successes | Pooled count of the expected two-bit output. Divide by total shots for the unprocessed frequency. |
| platform_mean, platform_se | Mean of the platform-returned probabilities and sample standard deviation divided by the square root of the submission count. |
| platform_below_0_95 | Number of submissions with a platform-returned correct-output probability strictly below 0.95. |

The selection scan ranked four amplitudes by their mean platform-reported probability on branch 1 and selected scale 1.00. The subsequent validation compared scales 0.84 and 1.00 on both branches using three new 150-shot submissions per branch and scale. The acceptance threshold applies to the corrected mean on each branch. These means were 0.9838 and 0.9765, both above 0.95. The pooled raw correct-output counts rose from 397/450 to 431/450 on branch 0 and from 347/450 to 414/450 on branch 1.

The script also reports the pointwise 95% Wilson interval for the raw success frequency at every scan scale in Fig. 6(a). Each group in Fig. 6(b) contains three separate submissions. Open markers show individual submissions. Filled markers and their error bars show group means and one standard error. The two lines each connect the group means within one branch.

## Submission-level input for native CZ checks

Use one row per physical submission from an authorized record. Extract the expected two-bit output `bb` for the chosen control branch. Preserve the original repeat order within each stage, branch and pulse setting. In a multi-run file, pass `--dataset` with the exact run label. A single-run file needs no dataset column. These commands run offline.

```sh
python -B hardware/check.py g24.csv --submissions g24
python -B hardware/check.py g24_second_scan.csv --submissions g24-high-count
python -B hardware/check.py g24_second_scan.csv --submissions g24-adjacent
python -B hardware/check.py g25.csv --submissions g25
python -B hardware/check.py g55.csv --submissions g55
```

| CSV field | Meaning |
| --- | --- |
| dataset | Optional run label. Keep the Fig. 6 G24 scan and the separate G24 high-count experiment in distinct runs. |
| stage | `diagnose_drift` for the initial reference, `candidate` for the selection scan, `validate_drift` and `validate_repair` for subsequent validation of the fixed settings. |
| repeat, branch | Zero-based submission index within each stage, branch and setting; branch is 0 or 1. |
| amplitude, phase | Dimensionless coupler-amplitude scale and target-qubit phase offset in radians. Supply zero phase for amplitude-only settings. |
| k, shots | Integer count of raw correct outputs and total valid shots for this submission. |
| platform_p | Platform-reported probability of output `bb` for this submission. Use the returned value when ranking candidates and computing validation means. |

| Analysis | Rows used and quantities reproduced |
| --- | --- |
| `g24` | For each of four candidate scales, rank the first of two 100-shot submissions on branch 1 and report the second submission's raw counts. Compare the fixed selected scale to 0.84 in 12 independent 150-shot submissions. Their platform probabilities, means and standard errors give the points and bars in Fig. 6(b). |
| `g24-high-count` | Reproduce the separate G24 experiment in Sec. VI.E. Use four 400-shot submissions at the 0.84 baseline and each of the four candidate scales on branch 1. Report pooled counts, pointwise Wilson intervals and platform means. Rank the four candidates by mean platform probability and compare the selected scale with each adjacent candidate using pointwise Newcombe intervals. Validate the selected scale against 0.84 in 40 separate submissions (ten of 600 shots per branch and scale). Report raw frequencies, gains and corrected platform means on each branch. |
| `g24-adjacent` | Use four 400-shot candidate submissions per scale on branch 1 from the separate run. Pool the raw counts at 1.00 and 0.96 and compute their difference and two-sided 95% Newcombe interval using Wilson bounds for the two arms. |
| `g25` | Use the 40 validation submissions at baseline 0.88 and fixed scale 1.00. Calculate corrected minus baseline raw frequency separately on each branch. Each arm contains ten 600-shot submissions. |
| `g55` | Rank the four candidate amplitude/phase pairs by their first two branch-1 platform probabilities, then report the raw counts in each held-out third 300-shot submission. Compare the chosen pair to the drifted setting in 32 validation submissions, eight of 500 shots in each arm. |

The G24 and G55 splits are retrospective checks on selection. Independent validation compares a fixed corrected setting with the drifted baseline. The input preparer assigns the validation stage using the acquisition record and checks that the underlying submissions are distinct. The input schema requires no device job identifiers.
