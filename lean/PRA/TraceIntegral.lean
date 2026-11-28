import PRA.TraceOperatorNorm
import PRA.MatrixEffectTraceBound

open Matrix MeasureTheory
open scoped Matrix.L2OpNorm
namespace PRA

theorem matrix_trace_norm_integral {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] (mu : Measure Ω) (f : Ω → Matrix n n ℂ)
    (hf : Integrable f mu) :
    matrixTraceNorm (∫ t, f t ∂mu) ≤ ∫ t, matrixTraceNorm (f t) ∂mu := by
  let L : Matrix n n ℂ →L[ℝ] (Matrix n n ℂ →L[ℝ] ℝ) :=
    (matrixTracePairLinear (n := n)).toContinuousLinearMap
  have hh : (∫ t, L (f t) ∂mu) = L (∫ t, f t ∂mu) :=
    ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (E := Matrix n n ℂ)
      (F := Matrix n n ℂ →L[ℝ] ℝ) L hf
  change ‖L (∫ t, f t ∂mu)‖ ≤ ∫ t, ‖L (f t)‖ ∂mu
  rw [← hh]
  exact norm_integral_le_integral_norm _

theorem matrix_hermitian_integral {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] (mu : Measure Ω) (f : Ω → Matrix n n ℂ)
    (hf : Integrable f mu) (hH : ∀ t, (f t).IsHermitian) :
    (∫ t, f t ∂mu).IsHermitian := by
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    (Matrix.conjTransposeLinearEquiv n n ℝ ℂ).toLinearMap.toContinuousLinearMap
  change L (∫ t, f t ∂mu) = ∫ t, f t ∂mu
  rw [← L.integral_comp_comm hf]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall hH

theorem matrix_traceless_integral {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] (mu : Measure Ω) (f : Ω → Matrix n n ℂ)
    (hf : Integrable f mu) (hT : ∀ t, trace (f t) = 0) :
    trace (∫ t, f t ∂mu) = 0 := by
  let L : Matrix n n ℂ →L[ℝ] ℂ := (Matrix.traceLinearMap n ℝ ℂ).toContinuousLinearMap
  change L (∫ t, f t ∂mu) = 0
  rw [← L.integral_comp_comm hf]
  simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply, hT,
    integral_zero]

end PRA
