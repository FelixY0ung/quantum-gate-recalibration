import PRA.DiamondLinear

open Matrix
open scoped Matrix.L2OpNorm
namespace PRA

noncomputable instance (priority := 1100) trace_operator_module {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] :
    Module ℝ (MatrixTraceImage n →L[ℝ] MatrixTraceImage m) :=
  ContinuousLinearMap.module (R := ℝ) (R₃ := ℝ) (S₃ := ℝ) (σ₁₃ := RingHom.id ℝ)
    (M := MatrixTraceImage n) (M₃ := MatrixTraceImage m)

noncomputable instance (priority := 1100) trace_operator_normed_ring {n : Type*}
    [Fintype n] [DecidableEq n] : NormedRing (MatrixTraceImage n →L[ℝ] MatrixTraceImage n) :=
  ContinuousLinearMap.toNormedRing (𝕜 := ℝ) (E := MatrixTraceImage n)

noncomputable instance (priority := 1100) trace_operator_normed_algebra {n : Type*}
    [Fintype n] [DecidableEq n] : NormedAlgebra ℝ (MatrixTraceImage n →L[ℝ] MatrixTraceImage n) :=
  ContinuousLinearMap.toNormedAlgebra (𝕜 := ℝ) (E := MatrixTraceImage n)

noncomputable instance (priority := 1100) trace_operator_uniform_space {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] :
    UniformSpace (MatrixTraceImage n →L[ℝ] MatrixTraceImage m) :=
  (trace_operator_normed_group (n := n) (m := m)).toMetricSpace.toUniformSpace

noncomputable instance (priority := 1100) trace_operator_add_group {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] :
    AddCommGroup (MatrixTraceImage n →L[ℝ] MatrixTraceImage m) :=
  (trace_operator_normed_group (n := n) (m := m)).toAddCommGroup

noncomputable instance (priority := 1100) trace_operator_bounded_smul {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] :
    IsBoundedSMul ℝ (MatrixTraceImage n →L[ℝ] MatrixTraceImage m) :=
  NormedSpace.isBoundedSMul (𝕜 := ℝ) (E := MatrixTraceImage n →L[ℝ] MatrixTraceImage m)

noncomputable instance (priority := 1100) trace_operator_continuous_smul {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] :
    ContinuousSMul ℝ (MatrixTraceImage n →L[ℝ] MatrixTraceImage m) :=
  IsBoundedSMul.continuousSMul (α := ℝ) (β := MatrixTraceImage n →L[ℝ] MatrixTraceImage m)

noncomputable instance (priority := 1100) trace_operator_finite_dimensional {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] :
    FiniteDimensional ℝ (MatrixTraceImage n →L[ℝ] MatrixTraceImage m) := by
  letI : FiniteDimensional ℝ (MatrixTraceImage n →ₗ[ℝ] MatrixTraceImage m) :=
    Module.Finite.linearMap ℝ ℝ (MatrixTraceImage n) (MatrixTraceImage m)
  let f : (MatrixTraceImage n →L[ℝ] MatrixTraceImage m) →ₗ[ℝ]
      (MatrixTraceImage n →ₗ[ℝ] MatrixTraceImage m) :=
    { toFun := fun L => L.toLinearMap
      map_add' := by intro L M; rfl
      map_smul' := by intro c L; rfl }
  apply FiniteDimensional.of_injective f
  intro L M he
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun g => g x) he

noncomputable instance (priority := 1100) trace_operator_complete {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] :
    CompleteSpace (MatrixTraceImage n →L[ℝ] MatrixTraceImage m) := by
  letI : IsUniformAddGroup (MatrixTraceImage n →L[ℝ] MatrixTraceImage m) :=
    SeminormedAddCommGroup.to_isUniformAddGroup
      (E := MatrixTraceImage n →L[ℝ] MatrixTraceImage m)
  exact FiniteDimensional.complete ℝ (MatrixTraceImage n →L[ℝ] MatrixTraceImage m)

abbrev QuantumOperator (n : Type*) [Fintype n] [DecidableEq n] :=
  Matrix n n ℂ →L[ℂ] Matrix n n ℂ

noncomputable instance (priority := 1100) quantum_operator_normed_ring {n : Type*}
    [Fintype n] [DecidableEq n] : NormedRing (QuantumOperator n) :=
  ContinuousLinearMap.toNormedRing (𝕜 := ℂ) (E := Matrix n n ℂ)

noncomputable instance (priority := 1100) quantum_operator_normed_group {n : Type*}
    [Fintype n] [DecidableEq n] : NormedAddCommGroup (QuantumOperator n) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℂ) (𝕜₂ := ℂ) (σ₁₂ := RingHom.id ℂ)
    (E := Matrix n n ℂ) (F := Matrix n n ℂ)

noncomputable instance (priority := 1100) quantum_operator_real_module {n : Type*}
    [Fintype n] [DecidableEq n] : Module ℝ (QuantumOperator n) :=
  ContinuousLinearMap.module (R := ℂ) (R₃ := ℂ) (S₃ := ℝ) (σ₁₃ := RingHom.id ℂ)
    (M := Matrix n n ℂ) (M₃ := Matrix n n ℂ)

noncomputable instance (priority := 1100) quantum_operator_real_normed_space {n : Type*}
    [Fintype n] [DecidableEq n] : NormedSpace ℝ (QuantumOperator n) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℂ) (𝕜₂ := ℂ) (𝕜' := ℝ) (σ₁₂ := RingHom.id ℂ)
    (E := Matrix n n ℂ) (F := Matrix n n ℂ)

noncomputable instance (priority := 1100) quantum_operator_real_normed_algebra {n : Type*}
    [Fintype n] [DecidableEq n] : NormedAlgebra ℝ (QuantumOperator n) :=
  NormedAlgebra.restrictScalars ℝ ℂ (QuantumOperator n)

noncomputable instance (priority := 1100) quantum_operator_real_bounded_smul {n : Type*}
    [Fintype n] [DecidableEq n] : IsBoundedSMul ℝ (QuantumOperator n) :=
  NormedSpace.isBoundedSMul (𝕜 := ℝ) (E := QuantumOperator n)

noncomputable instance (priority := 1100) quantum_operator_real_continuous_smul {n : Type*}
    [Fintype n] [DecidableEq n] : ContinuousSMul ℝ (QuantumOperator n) :=
  IsBoundedSMul.continuousSMul (α := ℝ) (β := QuantumOperator n)

noncomputable instance (priority := 1100) quantum_generator_normed_group {n E : Type*}
    [Fintype n] [DecidableEq n] [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] QuantumOperator n) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := QuantumOperator n)

noncomputable instance (priority := 1100) quantum_generator_norm {n E : Type*}
    [Fintype n] [DecidableEq n] [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Norm (E →L[ℝ] QuantumOperator n) :=
  ContinuousLinearMap.hasOpNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := QuantumOperator n)

abbrev AmplifiedTraceOperator (n : Type*) [Fintype n] [DecidableEq n] (d : ℕ) :=
  MatrixTraceImage (n × Fin d) →L[ℝ] MatrixTraceImage (n × Fin d)

noncomputable def amplifiedTraceLinearMap {n : Type*} [Fintype n] [DecidableEq n] (d : ℕ) :
    QuantumOperator n →ₗ[ℝ] AmplifiedTraceOperator n d where
  toFun E := traceImageOperator ((matrixAmplification (k := Fin d) E.toLinearMap).restrictScalars ℝ)
  map_add' E F := by
    apply ContinuousLinearMap.ext
    intro y
    let X := (matrixTraceImageEquiv (n × Fin d)).symm y
    have hy : y = matrixTraceImageEquiv (n × Fin d) X := by simp [X]
    rw [hy, ContinuousLinearMap.add_apply, trace_image_operator_action,
      trace_image_operator_action, trace_image_operator_action]
    rw [show (E + F).toLinearMap = E.toLinearMap + F.toLinearMap from rfl,
      amplification_add]
    exact (matrixTraceImageEquiv (n × Fin d)).map_add _ _
  map_smul' c E := by
    apply ContinuousLinearMap.ext
    intro y
    let X := (matrixTraceImageEquiv (n × Fin d)).symm y
    have hy : y = matrixTraceImageEquiv (n × Fin d) X := by simp [X]
    rw [hy, ContinuousLinearMap.smul_apply, trace_image_operator_action, trace_image_operator_action]
    rw [show (c • E).toLinearMap = c • E.toLinearMap from rfl,
      amplification_smul]
    exact (matrixTraceImageEquiv (n × Fin d)).map_smul c _

noncomputable def amplifiedTraceMap {n : Type*} [Fintype n] [DecidableEq n] (d : ℕ) :
    QuantumOperator n →L[ℝ] AmplifiedTraceOperator n d :=
  { toLinearMap := amplifiedTraceLinearMap d
    cont := by
      exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := QuantumOperator n)
        (F' := AmplifiedTraceOperator n d) (amplifiedTraceLinearMap d) }

theorem amplified_trace_map_mul {n : Type*} [Fintype n] [DecidableEq n]
    (d : ℕ) (F E : QuantumOperator n) :
    amplifiedTraceMap d (F * E) = amplifiedTraceMap d F * amplifiedTraceMap d E := by
  change traceImageOperator ((matrixAmplification (k := Fin d)
    (F.toLinearMap.comp E.toLinearMap)).restrictScalars ℝ) = _
  rw [amplification_comp]
  apply ContinuousLinearMap.ext
  intro y
  let X := (matrixTraceImageEquiv (n × Fin d)).symm y
  have hy : y = matrixTraceImageEquiv (n × Fin d) X := by simp [X]
  change traceImageOperator _ y = (traceImageOperator _).comp (traceImageOperator _) y
  rw [hy, ContinuousLinearMap.comp_apply, trace_image_operator_action,
    trace_image_operator_action, trace_image_operator_action]
  rfl

theorem amplified_trace_map_norm {n : Type*} [Fintype n] [DecidableEq n]
    (d : ℕ) (E : QuantumOperator n) :
    ‖amplifiedTraceMap d E‖ = amplifiedTraceNorm E.toLinearMap d := rfl

theorem amplified_trace_map_channel_bound {n : Type*} [Fintype n] [DecidableEq n]
    (d : ℕ) (E : QuantumOperator n)
    (hCP : channelCompletelyPositive E.toLinearMap) (hTP : ∀ X, trace (E X) = trace X) :
    ‖amplifiedTraceMap d E‖ ≤ 1 :=
  channel_cp_amplified_norm_le (k := Fin d) E.toLinearMap hCP hTP

end PRA
