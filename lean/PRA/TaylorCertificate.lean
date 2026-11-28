import Mathlib

open Set
namespace PRA

/- This proves the 1/6 Taylor factor, and hence the 1/12 constant when the
   third directional derivative has the paper's half-product budget. The
   quantum-channel derivation of that derivative budget is not assumed to
   have been formalized by this analytic statement. -/
theorem scalar_second_order_taylor_bound (f : ℝ → ℝ) (C : ℝ)
    (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1))
    (hd : DifferentiableOn ℝ (iteratedDerivWithin 2 f (Icc (0 : ℝ) 1)) (Ioo (0 : ℝ) 1))
    (hC : ∀ t ∈ Ioo (0 : ℝ) 1, |iteratedDerivWithin 3 f (Icc (0 : ℝ) 1) t| ≤ C) :
    |f 1-taylorWithinEval f 2 (Icc (0 : ℝ) 1) 0 1| ≤ C/6 := by
  obtain ⟨t, ht, heq⟩ := taylor_mean_remainder_lagrange (by norm_num : (0 : ℝ) < 1) hf hd
  have hr : f 1-taylorWithinEval f 2 (Icc (0 : ℝ) 1) 0 1 =
      iteratedDerivWithin 3 f (Icc (0 : ℝ) 1) t/6 := by
    convert heq using 1
    norm_num
  rw [hr]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  exact div_le_div_of_nonneg_right (hC t ht) (show (0 : ℝ) ≤ 6 by norm_num)

theorem half_budget_taylor_bound (f : ℝ → ℝ) (Kc kappa : ℝ)
    (hf : ContDiffOn ℝ 2 f (Icc (0 : ℝ) 1))
    (hd : DifferentiableOn ℝ (iteratedDerivWithin 2 f (Icc (0 : ℝ) 1)) (Ioo (0 : ℝ) 1))
    (hC : ∀ t ∈ Ioo (0 : ℝ) 1,
      |iteratedDerivWithin 3 f (Icc (0 : ℝ) 1) t| ≤ Kc*kappa^3/2) :
    |f 1-taylorWithinEval f 2 (Icc (0 : ℝ) 1) 0 1| ≤ Kc*kappa^3/12 := by
  have h := scalar_second_order_taylor_bound f (Kc*kappa^3/2) hf hd hC
  convert h using 1
  ring

end PRA
