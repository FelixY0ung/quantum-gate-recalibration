import PRA.AnalyticCoefficients

open Set
namespace PRA
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def probabilityCoefficients (p : E → ℝ) (xe : E) : QuadraticCoefficients E :=
  ⟨fderiv ℝ p xe, fderiv ℝ (fderiv ℝ p) xe⟩

theorem iterated_deriv_single_jet (n : ℕ) (hn : n ≤ 3) (p : E → ℝ) (b h : E)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 p (b+t • h)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin n (fun r : ℝ => p (b+r • h)) (Icc (0 : ℝ) 1) t =
        directionalJet n p h (b+t • h) := by
  induction n with
  | zero =>
    intro t ht
    simp [iteratedDerivWithin_zero, directionalJet]
  | succ n ih =>
    intro t ht
    have hn' : n ≤ 3 := by omega
    rw [iteratedDerivWithin_succ]
    have heq := derivWithin_congr (s := Icc (0 : ℝ) 1) (ih hn') (ih hn' t ht)
    rw [heq]
    have hle : ((n+1 : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (show n+1 ≤ 3 by omega)
    exact (directional_jet_derivative n p b h t ((hs t ht).of_le hle)).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) t ht)

theorem probability_analytic_remainder (p : E → ℝ) (xe h : E) (kappa : ℝ)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 p (xe+t • h))
    (hbudget : ∀ t ∈ Icc (0 : ℝ) 1, |directionalJet 3 p h (xe+t • h)| ≤ kappa^3/2) :
    |p (xe+h)-p xe-quadraticEval h (probabilityCoefficients p xe)| ≤ kappa^3/12 := by
  let f := fun r : ℝ => p (xe+r • h)
  have hf3 : ContDiffOn ℝ 3 f (Icc (0 : ℝ) 1) := by
    intro t ht
    have hline : ContDiffAt ℝ 3 (fun r : ℝ => xe+r • h) t := by fun_prop
    exact ((hs t ht).comp t hline).contDiffWithinAt
  have hdiff := hf3.differentiableOn_iteratedDerivWithin (m := 2) (by decide)
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
  have hb3 : ∀ t ∈ Ioo (0 : ℝ) 1,
      |iteratedDerivWithin 3 f (Icc (0 : ℝ) 1) t| ≤ 1*kappa^3/2 := by
    intro t ht
    rw [iterated_deriv_single_jet 3 (by norm_num) p xe h hs t (Ioo_subset_Icc_self ht)]
    simpa using hbudget t (Ioo_subset_Icc_self ht)
  have hr := half_budget_taylor_bound f 1 kappa
    (hf3.of_le (show (2 : WithTop ℕ∞) ≤ 3 by decide)) (hdiff.mono Ioo_subset_Icc_self) hb3
  have h1 := iterated_deriv_single_jet 1 (by norm_num) p xe h hs 0 (by simp)
  have h2 := iterated_deriv_single_jet 2 (by norm_num) p xe h hs 0 (by simp)
  simpa [f, quadraticEval, probabilityCoefficients, taylorWithinEval_succ, h1, h2,
    directionalJet, iteratedFDeriv_two_apply, show (1 : ℝ)+1 = 2 by norm_num,
    sub_sub, div_eq_mul_inv, mul_comm, add_assoc] using hr

end
end PRA
