# Verification record

The numerical checks used CPython 3.14.6 and the versions in `requirements.txt`. The figure scripts reconstruct the quantities plotted in the manuscript. The original records for the reported methods retain the simulation counts and the decisions, including holds and harmful updates.

| Check | Result |
| --- | --- |
| Main CCZ replay | The allocation from 8,664 settings selects two settings with 14 and 22 batches. The replay verifies 1,600 method-by-task outcomes and the three paired comparisons on 200 physical seeds. With each candidate fixed, the number of deployments that increased target loss was 82 using the channel screen alone and one using both screens. |
| CCZ propagation | For seed 64101 in the natural scene and 64300 in the mixed-boundary scene, the fresh driver regenerates the phase counts and all 142 supplemental histograms per task across the four methods. It checks target losses, corrections and resource counts. The remaining 398 main tasks were checked from the archived records. |
| Control-transfer mismatch | Before/after losses for the same 400 task identities at each of the two mismatch levels reproduce the reported means at 3% and 10%. |
| Drift, dissipation and tolerances | The retained scan has 144 amplitude/direction tasks and 24 additional single-rate tasks. The same 12 seeds are used in each condition. Replaying four channel tolerances on the main candidates yields 260, 261, 263 and 263 deployments. |
| Internal comparisons and finite counts | Checked the three Table I rows, the measurement-design curves and the open-model witnesses. The single-qubit sampler regenerates all 10,240 success counts. The floating-point and exact rational witness checks agree with the reference data. |
| Native CZ | The public analysis script was run locally with the authorized nine-row aggregate input. It selected amplitude scale 1.00. The validation counts were 397/450 and 431/450 on branch 0, and 347/450 and 414/450 on branch 1, before and after correction. The input requires separate access. |
| Lean | Checked all 131 module digests and six axiom reports. The three proposition modules and the audit entry point were recompiled with Lean 4.19.0. The other 127 modules used compiled dependencies whose source digests matched the prior build. See the [proof guide](lean/README.md). |
