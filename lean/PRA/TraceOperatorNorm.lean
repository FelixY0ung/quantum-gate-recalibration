import PRA.CPTPTraceContraction
import PRA.UnitaryChoiMetric

open Matrix
open scoped Matrix.L2OpNorm
namespace PRA

noncomputable def matrixTracePairLinear {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix n n ℂ →ₗ[ℝ] (Matrix n n ℂ →L[ℝ] ℝ) where
  toFun := matrixTracePair
  map_add' X Y := by ext M; simp [Matrix.add_mul]
  map_smul' r X := by ext M; simp [Matrix.smul_mul, Complex.real_smul]

theorem matrix_trace_pair_linear_injective {n : Type*} [Fintype n] [DecidableEq n] :
    Function.Injective (matrixTracePairLinear (n := n)) := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro X hX
  have hh := congrArg (fun f : Matrix n n ℂ →L[ℝ] ℝ => f Xᴴ) hX
  change (trace (X*Xᴴ)).re = 0 at hh
  rw [Matrix.trace_mul_comm] at hh
  have hn : matrixFrobeniusNorm X = 0 := by
    have hs := matrix_frobenius_square_trace X
    rw [hh] at hs
    exact (sq_eq_zero_iff).mp hs
  apply (matrixHilbertEquiv n n).injective
  change matrixHilbertEquiv n n X = matrixHilbertEquiv n n 0
  rw [map_zero]
  exact norm_eq_zero.mp hn

noncomputable abbrev MatrixTraceImage (n : Type*) [Fintype n] [DecidableEq n] :=
  LinearMap.range (matrixTracePairLinear (n := n))

noncomputable instance trace_image_normed_group (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAddCommGroup (MatrixTraceImage n) :=
  inferInstanceAs (NormedAddCommGroup (LinearMap.range (matrixTracePairLinear (n := n))))

noncomputable instance trace_image_normed_space (n : Type*) [Fintype n] [DecidableEq n] :
    NormedSpace ℝ (MatrixTraceImage n) :=
  inferInstanceAs (NormedSpace ℝ (LinearMap.range (matrixTracePairLinear (n := n))))

instance trace_image_finite_dimensional (n : Type*) [Fintype n] [DecidableEq n] :
    FiniteDimensional ℝ (MatrixTraceImage n) :=
  inferInstanceAs (FiniteDimensional ℝ (LinearMap.range (matrixTracePairLinear (n := n))))

noncomputable def matrixTraceImageEquiv (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix n n ℂ ≃ₗ[ℝ] MatrixTraceImage n :=
  LinearEquiv.ofInjective matrixTracePairLinear matrix_trace_pair_linear_injective

theorem matrix_trace_image_norm {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) : ‖matrixTraceImageEquiv n X‖ = matrixTraceNorm X := rfl

noncomputable def traceImageOperator {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E : Matrix n n ℂ →ₗ[ℝ] Matrix m m ℂ) : MatrixTraceImage n →L[ℝ] MatrixTraceImage m :=
  ((matrixTraceImageEquiv m).toLinearMap.comp
    (E.comp (matrixTraceImageEquiv n).symm.toLinearMap)).toContinuousLinearMap

theorem trace_image_operator_action {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E : Matrix n n ℂ →ₗ[ℝ] Matrix m m ℂ) (X : Matrix n n ℂ) :
    traceImageOperator E (matrixTraceImageEquiv n X) = matrixTraceImageEquiv m (E X) := by
  change matrixTraceImageEquiv m (E ((matrixTraceImageEquiv n).symm
    (matrixTraceImageEquiv n X))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem trace_operator_action_bound {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E : Matrix n n ℂ →ₗ[ℝ] Matrix m m ℂ) (X : Matrix n n ℂ) :
    matrixTraceNorm (E X) ≤ ‖traceImageOperator E‖*matrixTraceNorm X := by
  have hh := (traceImageOperator E).le_opNorm (matrixTraceImageEquiv n X)
  simpa only [trace_image_operator_action, matrix_trace_image_norm] using hh

/- The stabilized input-dimension definition evaluates precisely the ancilla
   used by a normalized Choi state. No all-dimensions supremum identity is
   used as an unproved assumption. -/
noncomputable def fixedAncillaDiamondNorm {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : ℝ :=
  ‖traceImageOperator ((matrixAmplification (k := n) E).restrictScalars ℝ)‖

theorem diamond_choi_action_bound {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (X : Matrix (n × n) (n × n) ℂ) :
    matrixTraceNorm (matrixAmplification E X) ≤ fixedAncillaDiamondNorm E*matrixTraceNorm X :=
  trace_operator_action_bound ((matrixAmplification E).restrictScalars ℝ) X

end PRA
