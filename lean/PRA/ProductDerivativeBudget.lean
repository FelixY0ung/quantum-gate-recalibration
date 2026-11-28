import Mathlib

namespace PRA
section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem iterated_deriv_product_budget (f g : ℝ → A) (C D : ℝ)
    (hC : 0 ≤ C) (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    (hfn : ∀ q t, ‖iteratedDeriv q f t‖ ≤ C ^ q)
    (hgn : ∀ q t, ‖iteratedDeriv q g t‖ ≤ D ^ q) (q : ℕ) (t : ℝ) :
    ‖iteratedDeriv q (fun r => f r * g r) t‖ ≤ (C + D) ^ q := by
  have hb := norm_iteratedFDeriv_mul_le hf hg t (show (q : WithTop ℕ∞) ≤ ⊤ from le_top)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hb
  apply hb.trans
  rw [add_pow]
  apply Finset.sum_le_sum
  intro i _
  have hi := mul_le_mul_of_nonneg_left (hfn i t) (Nat.cast_nonneg (q.choose i) : (0 : ℝ) ≤ _)
  have hh := mul_le_mul hi (hgn (q - i) t) (norm_nonneg _) (by positivity : 0 ≤ (q.choose i : ℝ) * C ^ i)
  exact hh.trans_eq (by ring)

end
end PRA
