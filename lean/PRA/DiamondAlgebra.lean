import PRA.DiamondSupremum

open Matrix
open scoped Matrix.L2OpNorm
namespace PRA

theorem full_diamond_action_bound {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hE : DiamondBounded E)
    (d : ℕ) (X : Matrix (n × Fin d) (n × Fin d) ℂ) :
    matrixTraceNorm (matrixAmplification E X) ≤ allFiniteDiamondNorm E * matrixTraceNorm X := by
  have hh := trace_operator_action_bound ((matrixAmplification E).restrictScalars ℝ) X
  exact hh.trans (mul_le_mul_of_nonneg_right (amplified_trace_norm_le_diamond E hE d)
    (matrix_trace_norm_nonneg X))

theorem amplification_comp {n m l k : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype l] [DecidableEq l] [Fintype k] [DecidableEq k]
    (F : Matrix m m ℂ →ₗ[ℂ] Matrix l l ℂ) (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    matrixAmplification (k := k) (F.comp E) =
      (matrixAmplification F).comp (matrixAmplification E) := by
  ext X ⟨i, a⟩ ⟨j, b⟩
  rfl

theorem trace_image_operator_comp {n m l : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype l] [DecidableEq l]
    (F : Matrix m m ℂ →ₗ[ℝ] Matrix l l ℂ) (E : Matrix n n ℂ →ₗ[ℝ] Matrix m m ℂ) :
    traceImageOperator (F.comp E) = (traceImageOperator F).comp (traceImageOperator E) := by
  ext y
  let X := (matrixTraceImageEquiv n).symm y
  have hy : y = matrixTraceImageEquiv n X := by simp [X]
  rw [hy, ContinuousLinearMap.comp_apply, trace_image_operator_action,
    trace_image_operator_action, trace_image_operator_action]
  rfl

theorem amplified_trace_norm_comp_le {n m l : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype l] [DecidableEq l]
    (F : Matrix m m ℂ →ₗ[ℂ] Matrix l l ℂ) (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (d : ℕ) :
    amplifiedTraceNorm (F.comp E) d ≤ amplifiedTraceNorm F d * amplifiedTraceNorm E d := by
  unfold amplifiedTraceNorm
  rw [amplification_comp]
  have he : ((matrixAmplification (k := Fin d) F).comp (matrixAmplification E)).restrictScalars ℝ =
      ((matrixAmplification F).restrictScalars ℝ).comp ((matrixAmplification E).restrictScalars ℝ) := rfl
  rw [he, trace_image_operator_comp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

theorem diamond_composition_uniform_bound {n m l : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype l] [DecidableEq l]
    (F : Matrix m m ℂ →ₗ[ℂ] Matrix l l ℂ) (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hF : DiamondBounded F) (hE : DiamondBounded E) (d : ℕ) :
    amplifiedTraceNorm (F.comp E) d ≤ allFiniteDiamondNorm F * allFiniteDiamondNorm E := by
  apply (amplified_trace_norm_comp_le F E d).trans
  apply mul_le_mul (amplified_trace_norm_le_diamond F hF d) (amplified_trace_norm_le_diamond E hE d)
  · exact norm_nonneg (traceImageOperator ((matrixAmplification (k := Fin d) E).restrictScalars ℝ))
  · exact all_finite_diamond_norm_nonneg F hF

theorem diamond_composition_bounded {n m l : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype l] [DecidableEq l]
    (F : Matrix m m ℂ →ₗ[ℂ] Matrix l l ℂ) (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hF : DiamondBounded F) (hE : DiamondBounded E) : DiamondBounded (F.comp E) := by
  exact diamond_bounded_of_uniform _ _ (diamond_composition_uniform_bound F E hF hE)

theorem diamond_composition_norm_le {n m l : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype l] [DecidableEq l]
    (F : Matrix m m ℂ →ₗ[ℂ] Matrix l l ℂ) (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hF : DiamondBounded F) (hE : DiamondBounded E) :
    allFiniteDiamondNorm (F.comp E) ≤ allFiniteDiamondNorm F * allFiniteDiamondNorm E := by
  exact all_finite_diamond_norm_le _ _ (diamond_composition_uniform_bound F E hF hE)

end PRA
