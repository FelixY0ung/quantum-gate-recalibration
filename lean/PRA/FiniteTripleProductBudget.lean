import PRA.FiniteOdeSmoothBudget

namespace PRA
section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem iterated_deriv_triple_product_budget (f0 f1 f2 : ℝ → A) (C0 C1 C2 : ℝ)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hf0 : ∀ n : ℕ, ContDiff ℝ n f0) (hf1 : ∀ n : ℕ, ContDiff ℝ n f1)
    (hf2 : ∀ n : ℕ, ContDiff ℝ n f2)
    (hb0 : ∀ n t, ‖iteratedDeriv n f0 t‖ ≤ C0 ^ n)
    (hb1 : ∀ n t, ‖iteratedDeriv n f1 t‖ ≤ C1 ^ n)
    (hb2 : ∀ n t, ‖iteratedDeriv n f2 t‖ ≤ C2 ^ n) (q : ℕ) (t : ℝ) :
    ‖iteratedDeriv q (fun r => f2 r * f1 r * f0 r) t‖ ≤ (C0 + C1 + C2) ^ q := by
  have h21 (n : ℕ) (r : ℝ) : ‖iteratedDeriv n (fun s => f2 s * f1 s) r‖ ≤ (C2 + C1) ^ n :=
    iterated_deriv_product_budget_finite f2 f1 C2 C1 n hC2 (hf2 n) (hf1 n) hb2 hb1 r
  have hb := iterated_deriv_product_budget_finite (fun r => f2 r * f1 r) f0 (C2 + C1) C0 q
    (add_nonneg hC2 hC1) ((hf2 q).mul (hf1 q)) (hf0 q) h21 hb0 t
  have he : C2 + C1 + C0 = C0 + C1 + C2 := by ring
  simpa only [he] using hb

end
end PRA
