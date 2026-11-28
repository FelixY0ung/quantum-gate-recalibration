import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace PRA
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem iterated_deriv_linear_functional (f : ℝ → E) (L : E →L[ℝ] ℝ)
    (n : ℕ) (hf : ContDiff ℝ n f) (t : ℝ) :
    iteratedDeriv n (fun r => L (f r)) t = L (iteratedDeriv n f t) := by
  have he := congrArg (fun F => F (fun _ : Fin n => (1 : ℝ)))
    (L.iteratedFDeriv_comp_left (hf.contDiffAt (x := t)) le_rfl)
  exact he

theorem iterated_deriv_linear_functional_bound (f : ℝ → E) (L : E →L[ℝ] ℝ)
    (n : ℕ) (hf : ContDiff ℝ n f) (t C B : ℝ) (hL : ‖L‖ ≤ C)
    (hfB : ‖iteratedDeriv n f t‖ ≤ B) :
    |iteratedDeriv n (fun r => L (f r)) t| ≤ C * B := by
  rw [iterated_deriv_linear_functional f L n hf t, ← Real.norm_eq_abs]
  exact (L.le_opNorm _).trans (mul_le_mul hL hfB (norm_nonneg _)
    ((norm_nonneg L).trans hL))

end
end PRA
