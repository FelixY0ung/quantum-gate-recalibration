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

The scan ranked candidates by platform mean on branch 1. The raw-count frequency has two maxima. Validation used three new submissions per branch and setting. The group statistics recover the plotted means, error bars, and the below-threshold count. Individual markers and the provider's probability-processing algorithm cannot be reconstructed from group statistics. This test measures a branch-conditioned output probability. It does not estimate CZ process fidelity.

The schema describes nine aggregate rows for 22 submissions. The program runs offline and requires no device job identifiers or measurement-level logs.
