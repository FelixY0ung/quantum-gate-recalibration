import PRA.LinearOdeIteratedDeriv

namespace PRA
section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem left_linear_ode_contDiff_nat (f : ℝ → A) (a : A)
    (hdf : ∀ t : ℝ, HasDerivAt f (a * f t) t) (q : ℕ) : ContDiff ℝ q f := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hdf t).continuousAt)
  have hd : Differentiable ℝ f := fun t => (hdf t).differentiableAt
  apply (contDiff_iff_iteratedDeriv (n := (q : ℕ∞))).mpr
  constructor
  · intro m _
    have he : iteratedDeriv m f = fun t => a ^ m * f t :=
      funext (iterated_deriv_left_linear_ode f a hdf m)
    rw [he]
    exact continuous_const.mul hc
  · intro m _
    have he : iteratedDeriv m f = fun t => a ^ m * f t :=
      funext (iterated_deriv_left_linear_ode f a hdf m)
    rw [he]
    exact (differentiable_const (a ^ m)).mul hd

theorem iterated_deriv_product_budget_finite (f g : ℝ → A) (C D : ℝ) (q : ℕ)
    (hC : 0 ≤ C) (hf : ContDiff ℝ q f) (hg : ContDiff ℝ q g)
    (hfn : ∀ i t, ‖iteratedDeriv i f t‖ ≤ C ^ i)
    (hgn : ∀ i t, ‖iteratedDeriv i g t‖ ≤ D ^ i) (t : ℝ) :
    ‖iteratedDeriv q (fun r => f r * g r) t‖ ≤ (C + D) ^ q := by
  have hb := norm_iteratedFDeriv_mul_le hf hg t (le_refl (q : WithTop ℕ∞))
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
