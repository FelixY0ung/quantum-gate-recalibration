import PRA.DiamondAlgebra

open Matrix Set
open scoped Matrix.L2OpNorm
namespace PRA

-- Fix the scalar field before elaborating operator structures on the trace image.
-- These are the standard mathlib instances, with their implicit fields explicit.
noncomputable instance (priority := 1100) trace_operator_smul {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] :
    SMul ℝ (MatrixTraceImage n →L[ℝ] MatrixTraceImage m) :=
  ContinuousLinearMap.instSMul (R₁ := ℝ) (R₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (M₁ := MatrixTraceImage n) (M₂ := MatrixTraceImage m) (S₂ := ℝ)

noncomputable instance (priority := 1100) trace_operator_normed_group {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] :
    NormedAddCommGroup (MatrixTraceImage n →L[ℝ] MatrixTraceImage m) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := MatrixTraceImage n) (F := MatrixTraceImage m)

noncomputable instance (priority := 1100) trace_operator_seminormed_group {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] :
    SeminormedAddCommGroup (MatrixTraceImage n →L[ℝ] MatrixTraceImage m) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := MatrixTraceImage n) (F := MatrixTraceImage m)

noncomputable instance (priority := 1100) trace_operator_add_monoid {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] :
    AddCommMonoid (MatrixTraceImage n →L[ℝ] MatrixTraceImage m) :=
  (trace_operator_normed_group (n := n) (m := m)).toAddCommGroup.toAddCommMonoid

noncomputable instance (priority := 1100) trace_operator_normed_space {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] :
    NormedSpace ℝ (MatrixTraceImage n →L[ℝ] MatrixTraceImage m) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := MatrixTraceImage n) (F := MatrixTraceImage m)

theorem trace_image_operator_add {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E F : Matrix n n ℂ →ₗ[ℝ] Matrix m m ℂ) :
    traceImageOperator (E + F) = traceImageOperator E + traceImageOperator F := by
  ext y
  let X := (matrixTraceImageEquiv n).symm y
  have hy : y = matrixTraceImageEquiv n X := by simp [X]
  rw [hy, ContinuousLinearMap.add_apply, trace_image_operator_action,
    trace_image_operator_action, trace_image_operator_action, LinearMap.add_apply, map_add]

theorem trace_image_operator_smul {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E : Matrix n n ℂ →ₗ[ℝ] Matrix m m ℂ) (c : ℝ) :
    traceImageOperator (c • E) =
      c • traceImageOperator E := by
  ext1 y
  let X := (matrixTraceImageEquiv n).symm y
  have hy : y = matrixTraceImageEquiv n X := by simp [X]
  rw [hy, ContinuousLinearMap.smul_apply, trace_image_operator_action,
    trace_image_operator_action, LinearMap.smul_apply, map_smul]

theorem amplification_add {n m k : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k]
    (E F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    matrixAmplification (k := k) (E + F) = matrixAmplification E + matrixAmplification F := by
  ext X ⟨i, a⟩ ⟨j, b⟩
  rfl

theorem amplification_smul {n m k : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (c : ℝ) :
    matrixAmplification (k := k) (c • E) = c • matrixAmplification E := by
  ext X ⟨i, a⟩ ⟨j, b⟩
  rfl

theorem amplified_trace_norm_add_le {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (d : ℕ) :
    amplifiedTraceNorm (E + F) d ≤ amplifiedTraceNorm E d + amplifiedTraceNorm F d := by
  unfold amplifiedTraceNorm
  rw [amplification_add]
  have he : ((matrixAmplification (k := Fin d) E) + matrixAmplification F).restrictScalars ℝ =
      ((matrixAmplification E).restrictScalars ℝ) + (matrixAmplification F).restrictScalars ℝ := rfl
  rw [he, trace_image_operator_add]
  exact norm_add_le (traceImageOperator ((matrixAmplification (k := Fin d) E).restrictScalars ℝ))
    (traceImageOperator ((matrixAmplification (k := Fin d) F).restrictScalars ℝ))

theorem amplified_trace_norm_smul_le {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (c : ℝ) (d : ℕ) :
    amplifiedTraceNorm (c • E) d ≤ |c| * amplifiedTraceNorm E d := by
  unfold amplifiedTraceNorm
  rw [amplification_smul]
  have he : (c • matrixAmplification (k := Fin d) E).restrictScalars ℝ =
      c • (matrixAmplification E).restrictScalars ℝ := rfl
  rw [he, trace_image_operator_smul]
  simpa only [Real.norm_eq_abs] using (ContinuousLinearMap.opNorm_smul_le
    (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ) c
    (traceImageOperator ((matrixAmplification (k := Fin d) E).restrictScalars ℝ)))

theorem amplified_trace_norm_smul {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (c : ℝ) (d : ℕ) :
    amplifiedTraceNorm (c • E) d = |c| * amplifiedTraceNorm E d := by
  apply le_antisymm (amplified_trace_norm_smul_le E c d)
  by_cases hc : c = 0
  · simp only [hc, abs_zero, zero_mul]
    exact norm_nonneg (traceImageOperator ((matrixAmplification (k := Fin d) (0 • E)).restrictScalars ℝ))
  · have hu := amplified_trace_norm_smul_le (c • E) c⁻¹ d
    rw [inv_smul_smul₀ hc, abs_inv] at hu
    exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp hu

theorem diamond_add_bounded {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hE : DiamondBounded E) (hF : DiamondBounded F) :
    DiamondBounded (E + F) := by
  apply diamond_bounded_of_uniform _ (allFiniteDiamondNorm E + allFiniteDiamondNorm F)
  intro d
  exact (amplified_trace_norm_add_le E F d).trans
    (add_le_add (amplified_trace_norm_le_diamond E hE d) (amplified_trace_norm_le_diamond F hF d))

theorem diamond_add_norm_le {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hE : DiamondBounded E) (hF : DiamondBounded F) :
    allFiniteDiamondNorm (E + F) ≤ allFiniteDiamondNorm E + allFiniteDiamondNorm F := by
  apply all_finite_diamond_norm_le
  intro d
  exact (amplified_trace_norm_add_le E F d).trans
    (add_le_add (amplified_trace_norm_le_diamond E hE d) (amplified_trace_norm_le_diamond F hF d))

theorem diamond_smul_bounded {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hE : DiamondBounded E) (c : ℝ) :
    DiamondBounded (c • E) := by
  apply diamond_bounded_of_uniform _ (|c| * allFiniteDiamondNorm E)
  intro d
  rw [amplified_trace_norm_smul]
  exact mul_le_mul_of_nonneg_left (amplified_trace_norm_le_diamond E hE d) (abs_nonneg c)

theorem diamond_smul_norm {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hE : DiamondBounded E) (c : ℝ) :
    allFiniteDiamondNorm (c • E) = |c| * allFiniteDiamondNorm E := by
  apply le_antisymm
  · apply all_finite_diamond_norm_le
    intro d
    rw [amplified_trace_norm_smul]
    exact mul_le_mul_of_nonneg_left (amplified_trace_norm_le_diamond E hE d) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp only [hc, abs_zero, zero_mul]
      exact all_finite_diamond_norm_nonneg _ (diamond_smul_bounded E hE 0)
    · have hb := diamond_smul_bounded E hE c
      have hu : allFiniteDiamondNorm E ≤ |c|⁻¹ * allFiniteDiamondNorm (c • E) := by
        apply all_finite_diamond_norm_le
        intro d
        have hh := amplified_trace_norm_le_diamond (c • E) hb d
        rw [amplified_trace_norm_smul] at hh
        exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mpr hh
      exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp hu

end PRA
