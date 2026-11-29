# Native CZ conditional-response measurements (Fig. 6)

The experiment varied a single scale of the deployed native CZ pulse. The control input was `b` and the expected measured output was `bb`. With authorized access to the nine-row aggregate table, run `python hardware/check.py /path/to/conditional_response.csv` from the package root. The public archive provides the analysis code, protocol description and input schema. Hardware measurements are outside the release's simulation-data license and are omitted.

| CSV field | Meaning |
| --- | --- |
| stage | `scan_reference` is the drift setting, `scan_candidate` the four candidate scales, and `validation` the independent measurements after selection. |
| branch, scale | Control input bit and dimensionless pulse-amplitude multiplier. The drift reference is 0.84. |
| submissions, requested_per_submission, total_shots | Number of independent submissions, measurements requested in each, and total valid recorded measurements. |
| raw_successes | Pooled count of the expected two-bit output. Divide by total shots for the unprocessed frequency. |
| platform_mean, platform_se | Mean of the platform-returned probabilities and sample standard deviation divided by the square root of the submission count. |
| platform_below_0_95 | Number of submissions with a platform-returned correct-output probability strictly below 0.95. |

The selection scan ranked four amplitudes by their mean platform-reported probability on branch 1 and selected scale 1.00. The subsequent validation compared scales 0.84 and 1.00 on both branches using three new 150-shot submissions per branch and scale. The acceptance threshold applies to the corrected mean on each branch. These means were 0.9838 and 0.9765, both above 0.95. The pooled raw correct-output counts rose from 397/450 to 431/450 on branch 0 and from 347/450 to 414/450 on branch 1.

The aggregate table provides the means and standard errors plotted in Fig. 6, as well as the number of individual submissions below 0.95. The plotted individual markers require the submission-level records. The separate qubit-pair checks discussed in the manuscript are outside this nine-row analysis.

The schema describes nine aggregate rows for 22 submissions. The program runs offline and requires no device job identifiers or measurement-level logs.
