import PRA.PairedDerivative

open Set
namespace PRA
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def directionalJet (n : ℕ) (L : E → ℝ) (h x : E) : ℝ :=
  iteratedFDeriv ℝ n L x (fun _ => h)

noncomputable def pairedCurve (L : E → ℝ) (b0 b1 h : E) (t : ℝ) : ℝ :=
  L (b0+t • h)-L (b1+t • h)

noncomputable def pairedJet (n : ℕ) (L : E → ℝ) (b0 b1 h : E) (t : ℝ) : ℝ :=
  directionalJet n L h (b0+t • h)-directionalJet n L h (b1+t • h)

theorem directional_jet_derivative (n : ℕ) (L : E → ℝ) (b h : E) (t : ℝ)
    (hs : ContDiffAt ℝ (n+1) L (b+t • h)) :
    HasDerivAt (fun r => directionalJet n L h (b+r • h))
      (directionalJet (n+1) L h (b+t • h)) t := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n L) (b+t • h) :=
    (hs.iteratedFDeriv_right (m := 1) (i := n) (by simp [add_comm])).differentiableAt le_rfl
  have hf := hd.hasFDerivAt.continuousMultilinear_apply_const (fun _ : Fin n => h)
  have hline : HasDerivAt (fun r : ℝ => b+r • h) h t := by
    simpa using (hasDerivAt_const t b).add ((hasDerivAt_id t).smul_const h)
  exact hf.comp_hasDerivAt t hline

theorem paired_jet_derivative (n : ℕ) (L : E → ℝ) (b0 b1 h : E) (t : ℝ)
    (h0 : ContDiffAt ℝ (n+1) L (b0+t • h))
    (h1 : ContDiffAt ℝ (n+1) L (b1+t • h)) :
    HasDerivAt (pairedJet n L b0 b1 h) (pairedJet (n+1) L b0 b1 h t) t :=
  (directional_jet_derivative n L b0 h t h0).sub (directional_jet_derivative n L b1 h t h1)

theorem paired_curve_contDiffOn (L : E → ℝ) (b0 b1 h : E)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 4 L (b0+t • h) ∧ ContDiffAt ℝ 4 L (b1+t • h)) :
    ContDiffOn ℝ 3 (pairedCurve L b0 b1 h) (Icc (0 : ℝ) 1) := by
  intro t ht
  have hline0 : ContDiffAt ℝ 3 (fun r : ℝ => b0+r • h) t := by fun_prop
  have hline1 : ContDiffAt ℝ 3 (fun r : ℝ => b1+r • h) t := by fun_prop
  exact (((hs t ht).1.of_le (show (3 : WithTop ℕ∞) ≤ 4 by decide)).comp t hline0).sub
    (((hs t ht).2.of_le (show (3 : WithTop ℕ∞) ≤ 4 by decide)).comp t hline1) |>.contDiffWithinAt

theorem iterated_deriv_pair_jet (n : ℕ) (hn : n ≤ 3) (L : E → ℝ) (b0 b1 h : E)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 4 L (b0+t • h) ∧ ContDiffAt ℝ 4 L (b1+t • h)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin n (pairedCurve L b0 b1 h) (Icc (0 : ℝ) 1) t = pairedJet n L b0 b1 h t := by
  induction n with
  | zero =>
    intro t ht
    simp [iteratedDerivWithin_zero, pairedCurve, pairedJet, directionalJet]
  | succ n ih =>
    intro t ht
    have hn' : n ≤ 3 := by omega
    rw [iteratedDerivWithin_succ]
    have heq := derivWithin_congr (s := Icc (0 : ℝ) 1) (ih hn') (ih hn' t ht)
    rw [heq]
    have hle : ((n+1 : ℕ) : WithTop ℕ∞) ≤ 4 := by exact_mod_cast (show n+1 ≤ 4 by omega)
    exact (paired_jet_derivative n L b0 b1 h t ((hs t ht).1.of_le hle) ((hs t ht).2.of_le hle)).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) t ht)

/- The physical generator bound is an explicit input here. Unlike the old
   weak-duality interface, this theorem derives the candidate-dependent
   Taylor remainder from that fourth directional-derivative bound. -/
theorem paired_loss_taylor_from_fourth_budget (L : E → ℝ) (xe c h : E) (Kc kappa : ℝ)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 4 L (xe+t • h-v • c))
    (hbudget : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |fourthDirection L c h (xe+t • h-v • c)| ≤ Kc*kappa^3/2) :
    |pairedCurve L (xe-c) xe h 1-
      (pairedCurve L (xe-c) xe h 0+
        pairedJet 1 L (xe-c) xe h 0+pairedJet 2 L (xe-c) xe h 0/2)| ≤ Kc*kappa^3/12 := by
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 4 L ((xe-c)+t • h) ∧ ContDiffAt ℝ 4 L (xe+t • h) := by
    intro t ht
    constructor
    · have hh := hs t ht 1 (by simp)
      convert hh using 1
      simp only [one_smul]
      abel
    · simpa using hs t ht 0 (by simp)
  have hf3 := paired_curve_contDiffOn L (xe-c) xe h hpath
  have hdiff := hf3.differentiableOn_iteratedDerivWithin (m := 2) (by decide)
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
  have hb3 : ∀ t ∈ Ioo (0 : ℝ) 1,
      |iteratedDerivWithin 3 (pairedCurve L (xe-c) xe h) (Icc (0 : ℝ) 1) t| ≤ Kc*kappa^3/2 := by
    intro t ht
    rw [iterated_deriv_pair_jet 3 (by norm_num) L (xe-c) xe h hpath t (Ioo_subset_Icc_self ht)]
    have hh := paired_third_budget_from_fourth L (xe+t • h) c h Kc kappa
      (hs t (Ioo_subset_Icc_self ht)) (hbudget t (Ioo_subset_Icc_self ht))
    have heq : (xe-c)+t • h = xe+t • h-c := by abel
    simpa [pairedJet, directionalJet, thirdDirection, heq] using hh
  have hr := half_budget_taylor_bound (pairedCurve L (xe-c) xe h) Kc kappa
    (hf3.of_le (show (2 : WithTop ℕ∞) ≤ 3 by decide)) (hdiff.mono Ioo_subset_Icc_self) hb3
  have h1 := iterated_deriv_pair_jet 1 (by norm_num) L (xe-c) xe h hpath 0 (by simp)
  have h2 := iterated_deriv_pair_jet 2 (by norm_num) L (xe-c) xe h hpath 0 (by simp)
  simpa [taylorWithinEval_succ, h1, h2, show (1 : ℝ)+1 = 2 by norm_num, div_eq_mul_inv, mul_comm]
    using hr

end
end PRA
