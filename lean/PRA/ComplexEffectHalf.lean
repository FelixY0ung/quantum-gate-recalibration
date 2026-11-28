import PRA.MatrixEffectTraceBound

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
namespace PRA

theorem matrix_traceless_effect_half_complex {n : Type*} [Fintype n] [DecidableEq n]
    (X M : Matrix n n ℂ) (hX : X.IsHermitian) (htrace : trace X = 0)
    (hM : M.PosSemidef) (hI : (1 - M).PosSemidef) :
    ‖trace (M * X)‖ ≤ matrixTraceNorm X / 2 := by
  have hc : star (trace (M * X)) = trace (M * X) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX, hM.1, Matrix.trace_mul_comm]
  have hi := congrArg Complex.im hc
  simp only [Complex.star_def, Complex.conj_im] at hi
  have hz : (trace (M * X)).im = 0 := by linarith
  have hr : trace (M * X) = ((trace (M * X)).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using hz
  calc
    ‖trace (M * X)‖ = ‖((trace (M * X)).re : ℂ)‖ := congrArg norm hr
    _ = |(trace (M * X)).re| := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ matrixTraceNorm X / 2 := matrix_traceless_effect_half X M hX htrace hM hI

end PRA
