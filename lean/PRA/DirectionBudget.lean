import Mathlib

open MeasureTheory
namespace PRA
section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def directionBudget (A : ℝ → E →L[ℝ] F) (T : ℝ) (a : E) : ℝ :=
  ∫ t in (0 : ℝ)..T, ‖A t a‖

theorem directionBudget_zero (A : ℝ → E →L[ℝ] F) (T : ℝ) : directionBudget A T 0 = 0 := by
  simp [directionBudget]

theorem directionBudget_homogeneous (A : ℝ → E →L[ℝ] F) (T alpha : ℝ) (a : E) :
    directionBudget A T (alpha • a) = |alpha| * directionBudget A T a := by
  simp [directionBudget, norm_smul, Real.norm_eq_abs, intervalIntegral.integral_const_mul]

theorem paired_remainder_homogeneous (A : ℝ → E →L[ℝ] F) (T alpha kappa : ℝ)
    (a : E) (ha : 0 ≤ alpha) :
    directionBudget A T (alpha • a)*kappa^3/12 = alpha*(directionBudget A T a*kappa^3/12) := by
  rw [directionBudget_homogeneous, abs_of_nonneg ha]
  ring

end
end PRA
