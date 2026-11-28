import Mathlib

namespace PRA
section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem iterated_deriv_left_linear_ode (f : ℝ → A) (a : A)
    (hdf : ∀ t : ℝ, HasDerivAt f (a * f t) t) (q : ℕ) (t : ℝ) :
    iteratedDeriv q f t = a ^ q * f t := by
  induction q generalizing t with
  | zero => simp
  | succ q ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv q f = fun r => a ^ q * f r := funext ih
    rw [he]
    have hd := (hdf t).const_mul (a ^ q)
    rw [hd.deriv, ← mul_assoc, ← pow_succ]

theorem iterated_deriv_left_linear_ode_bound (f : ℝ → A) (a : A)
    (hdf : ∀ t : ℝ, HasDerivAt f (a * f t) t) (q : ℕ) (t : ℝ) :
    ‖iteratedDeriv q f t‖ ≤ ‖a‖ ^ q * ‖f t‖ := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [iterated_deriv_left_linear_ode f a hdf (q + 1) t, pow_succ', mul_assoc]
    have hb : ‖a ^ q * f t‖ ≤ ‖a‖ ^ q * ‖f t‖ := by
      rw [← iterated_deriv_left_linear_ode f a hdf q t]
      exact ih
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg a)).trans_eq (by ring))

end
end PRA
