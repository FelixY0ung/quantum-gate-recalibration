# Lean proofs for the three manuscript propositions

The [proposition index](claim_index.json) maps each numbered statement to its LaTeX label and Lean declarations. The sources include the three proof modules and their local import dependencies. The [audit entry point](PRA/ProofAudit.lean) checks the types and logical axioms of the six declarations listed in the index.

| Proposition | Source | What is proved |
| --- | --- | --- |
| 1. Maximum hidden endpoint variation | [MainPropositions](PRA/MainPropositions.lean) | The exact diameter of first-order gate responses on a two-sided ball with identical diagnostic readings, and a maximizing hidden direction. The nonlinear expansion assumes twice-differentiable diagnostic and gate maps with the stated Jacobians. |
| 2. Paired-loss bound under observation constraints | [ObservationFromFixedPulses](PRA/ObservationFromFixedPulses.lean) | The upper bound on the change in target loss over all compatible drifts, for each finite multiplier. The fixed-time affine pulses, evolution along the interpolation paths, outer domain and observation intervals enter as hypotheses. |
| 3. Nonzero-repair condition and scale | [ToyPairedCompletion](PRA/ToyPairedCompletion.lean), [ToyAssembly](PRA/ToyAssembly.lean), [MainPropositions](PRA/MainPropositions.lean) | The actual three-rotation model gives a scalar upper bound. Under the stated coefficient and scale conditions the proof gives the threshold for a beneficial nonzero correction, the clipped optimal amplitude above threshold and optimality of zero below or at threshold. |

## Build and check

Install Git and Lean's `elan` toolchain manager. Run the following commands from this directory. Lake uses Lean 4.19.0 and the mathlib commit locked in [lake-manifest.json](lake-manifest.json). The first build downloads the dependencies.

```sh
lean --version
lake exe cache get
lake build PRA
lake env lean -DwarningAsError=true PRA/ProofAudit.lean > audit.txt
python verification/check.py audit.txt
```

To verify the distributed files offline, run `python verification/check.py`. The checker verifies the 131 module digests, traces the imports from the audit entry point and checks the six axiom reports against the proposition index. The [reference transcript](verification/reference-audit.txt) records the theorem types and the logical axioms used. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

For this release, the three proof modules and the audit entry point were recompiled with Lean 4.19.0 (commit `6caaee842e94`). The other 127 modules used compiled dependencies from the previously successful build. Their source digests match that build's records.
