# Lean proofs for the R17 manuscript

The three numbered propositions connect diagnostic blind spots, a finite-data upper bound on target-loss change, and the choice of a nonzero correction. The table points to the statements where a reader can inspect the hypotheses and conclusions. All declaration names below are in the `PRA` namespace.

| R17 proposition | Lean source and declarations | Scope |
| --- | --- | --- |
| 1. Maximum hidden endpoint variation | [MainPropositions.lean](PRA/MainPropositions.lean), `maximum_hidden_endpoint_variation` | Gives the exact diameter on a two-sided ball and a unit hidden direction attaining the response norm when it is positive. The nonlinear expansions use twice-differentiable diagnostic and gate maps with the specified Jacobians. Applying the result requires a physically feasible local chart. |
| 2. Paired-loss bound under observation constraints | [ObservationFromFixedPulses.lean](PRA/ObservationFromFixedPulses.lean), `observation_bound_from_fixed_pulses` | Bounds the worst paired loss over a compatible set for each finite multiplier. The fixed-time affine pulse model, physical evolution along the interpolation paths, outer domain and observation intervals are explicit inputs. [ObservationBound.lean](PRA/ObservationBound.lean) gives `joint_risk_bound` on a joint observation-coverage event. |
| 3. Nonzero-repair condition and scale | [ToyPairedCompletion.lean](PRA/ToyPairedCompletion.lean), `toy_closed_bound_from_actual_model`, and [MainPropositions.lean](PRA/MainPropositions.lean), `nonzero_repair_and_proportion` and `zero_repair_minimizes_when_condition_fails` | The three-rotation qubit model supplies the coefficients of the bound from the drift ball and the one-sided observation inequality. With positive cosine coefficient, nonnegative linear penalty and a scale limit strictly between zero and π/2, the scalar theorem gives the threshold b<sub>N</sub> &gt; q, strict convexity above threshold and the clipped optimum. |

[claim_index.json](claim_index.json) indexes 41 groups of mathematical results and one empirical group from the original proof inventory. For each group it gives a TeX label in the R17 English manuscript and the associated Lean declarations. A “related passage or derivation” can point to the nearest displayed equation when R17 presents a result in prose or uses it as a proof step. For example, the finite-library rank test is proved in [InformationDimension.lean](PRA/InformationDimension.lean) and binomial confidence coverage in [BinomialHoeffding.lean](PRA/BinomialHoeffding.lean). The empirical group points to the validation section. Device counts, measured performance, fitted parameters and floating-point solver accuracy require their own evidence.

## Build from the release

Install Git and Lean's `elan` toolchain manager. Run these commands inside this directory. The first build requires internet access to obtain the pinned dependencies. The cache command downloads compatible precompiled mathlib dependencies to shorten the build.

```sh
lean --version
lake exe cache get
lake build PRA
```

The toolchain is Lean 4.19.0 (commit `6caaee842e94`). [lake-manifest.json](lake-manifest.json) pins mathlib v4.19.0 at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and its eight transitive packages. Lake builds every module under `PRA/` with warnings treated as errors. [ProofAudit.lean](PRA/ProofAudit.lean) imports every other module and checks the types and axiom dependencies of 815 declarations, including auxiliary lemmas.

To inspect a new transcript after a successful build, run the following with Python 3 available. A successful Lean command must precede the transcript check.

```sh
lake env lean -DwarningAsError=true PRA/ProofAudit.lean > audit.txt
python verification/check.py audit.txt
```

For an offline check of the distributed sources and reference transcript, run `python verification/check.py`. It checks 220 source digests against the frozen inventory and checks the ordered axiom reports against the declarations in the audit entry point. The accepted logical axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Verification history

The proof work accompanies the V05 mathematical development. Its 10 November 2026 checkpoint records a fresh build of all 220 modules with successful exit statuses. This release preserves their bytes, including the audit entry point. The SHA-256 digest of the checkpoint manifest is `5b896fb0a3d302059e53fad21258c802c8eba55ba6d6a0abca9bb3e5e813ed48`. The archived [reference transcript](verification/reference-audit.txt) has digest `eea79eee484ec8a4061bffda4c96153c096270757054403487996bfe1a8ea1b1`.

For the 28 November 2026 packaging check, each source digest was also compared with its successful archived build record. The three primary proposition source files and `PRA/ProofAudit.lean` were recompiled from the release with Lean 4.19.0, using the existing compiled dependencies for the other 216 project modules. All four compilations exited successfully. The new type and axiom transcript matched the reference line for line after newline normalization. Lake resolved all 219 imports of the audit entry point using the release configuration with locally available dependencies. The eight transitive locks match the manifest in the archived mathlib source distribution. Lake fetches third-party packages separately.
