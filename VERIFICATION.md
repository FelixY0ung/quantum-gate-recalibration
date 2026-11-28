# Checks performed on the R17 package

A copy of the numerical artifact was extracted into a separate directory and run with CPython 3.14.6 and the packages listed in `requirements.txt`. The checks below apply to the supplied model, recorded data and named seeds.

| Check | Observed result |
| --- | --- |
| CCZ statistical replay | Validated all 400 original groups and the linked updated search records. Recomputed 1,600 reported method-by-task rows and all entries of the five distributed result CSVs. Regenerated Fig. 4 from the numerical results. |
| CCZ propagation from the frozen model | Regenerated seed 64101 in the natural scene and seed 64300 in the mixed-boundary scene. For each of the two tasks, both original diagnostic arms and all 142 supplemental histograms across the four methods agreed with the archived counts. The script also checked corrections, before/after target losses and resource ledgers. The other 398 primary tasks were checked by statistical replay. |
| Internal open-model studies | Reproduced the three Table I rows at manuscript precision, the hidden ranks (251 for CCZ and 6 for CZ), the three allocation curves and the 104 Fig. 3 task records from archived inputs. |
| Single-qubit finite counts | Regenerated 10,240 success counts from the study seeds and compared each with the archive. Checked the floating-point witness and the rational certificate; the single harmful zero-drift deployment in the manuscript is present. |
| Post-R17 extension | Checked the deployed endpoints of all 228 simulations. The mean gains in the 19 conditions matched the original analysis within 10⁻¹⁵. Replayed four channel tolerances on the original 400 candidates, obtaining 260, 261, 263 and 263 deployments. |
| Native CZ analysis | Tested the public program locally against the authorized aggregate input for 22 submissions. The chosen scale is 1.00 by platform mean; the raw frequencies at 0.96 and 1.00 tie at 0.950. The public archive provides the program and the input schema. |
| Formal proofs | Checked the 220 source digests, recompiled the three primary proposition modules and the audit entry point, and compared the new transcript for 815 declarations against the archived one. Every line agreed after normalizing line endings. The other 216 modules used previously compiled dependencies. See the [Lean verification history](lean/README.md) for the original full build. |

Figure reconstructions use the numerical quantities and error conventions documented for each study. The original Fig. 4 raster is also distributed. The SHA-256 manifest covers the packaged files. The standalone SHA-256 for the ZIP is supplied alongside the archive.
