import PRA.ToyZEffect
import PRA.BornDerivativeBridge

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
namespace PRA

noncomputable def traceImageEffectLinearMap {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) : MatrixTraceImage n →ₗ[ℝ] ℝ where
  toFun y := (y : Matrix n n ℂ →L[ℝ] ℝ) M
  map_add' := by intro x y; rfl
  map_smul' := by intro r y; rfl

noncomputable def traceImageEffect {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) : MatrixTraceImage n →L[ℝ] ℝ :=
  (traceImageEffectLinearMap M).toContinuousLinearMap

theorem trace_image_effect_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (M X : Matrix n n ℂ) :
    traceImageEffect M (matrixTraceImageEquiv n X) = (trace (M * X)).re := by
  change (trace (X * M)).re = _
  rw [Matrix.trace_mul_comm]

theorem trace_image_effect_norm {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) : ‖traceImageEffect M‖ ≤ ‖M‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M)
  intro y
  change ‖(y : Matrix n n ℂ →L[ℝ] ℝ) M‖ ≤ ‖M‖ * ‖y‖
  exact ((y : Matrix n n ℂ →L[ℝ] ℝ).le_opNorm M).trans_eq (mul_comm _ _)

noncomputable def qubitBellVector : MatrixTraceImage (Fin 2 × Fin 2) :=
  matrixTraceImageEquiv _ (normalizedBellInput (Fin 2))

theorem qubit_bell_vector_norm : ‖qubitBellVector‖ = 1 := by
  rw [qubitBellVector, matrix_trace_image_norm]
  exact normalized_psd_trace_norm_one _ normalized_bell_input_psd normalized_bell_input_trace

noncomputable def qubitBellEffect (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    AmplifiedTraceOperator (Fin 2) 2 →L[ℝ] ℝ :=
  (traceImageEffect M).comp
    (ContinuousLinearMap.apply ℝ (MatrixTraceImage (Fin 2 × Fin 2)) qubitBellVector)

theorem qubit_bell_effect_norm (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ‖qubitBellEffect M‖ ≤ ‖M‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M)
  intro A
  change ‖traceImageEffect M (A qubitBellVector)‖ ≤ ‖M‖ * ‖A‖
  have hb := (traceImageEffect M).le_opNorm (A qubitBellVector)
  have ha := A.le_opNorm qubitBellVector
  rw [qubit_bell_vector_norm, mul_one] at ha
  exact hb.trans (mul_le_mul (trace_image_effect_norm M) ha (norm_nonneg _) (norm_nonneg M))

theorem qubit_bell_effect_channel (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (E : QuantumOperator (Fin 2)) :
    qubitBellEffect M (amplifiedTraceMap 2 E) = (trace (M * normalizedChoi E)).re := by
  change traceImageEffect M (traceImageOperator ((matrixAmplification (k := Fin 2) E.toLinearMap).restrictScalars ℝ)
    (matrixTraceImageEquiv _ (normalizedBellInput (Fin 2)))) = _
  rw [trace_image_operator_action, trace_image_effect_matrix]
  change _ = (trace (M * normalizedChoi E.toLinearMap)).re
  rw [normalized_choi_is_bell_amplification]
  rfl

theorem qubit_bell_z_effect_norm : ‖qubitBellEffect zTargetDerivative‖ ≤ 1 / 2 :=
  (qubit_bell_effect_norm _).trans z_target_derivative_operator_norm

end PRA
