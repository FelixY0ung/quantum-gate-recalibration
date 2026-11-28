import Mathlib

namespace PRA

noncomputable def bernoulliPartition (p t : ℝ) : ℝ := 1-p+p*Real.exp t
noncomputable def bernoulliGap (p t : ℝ) : ℝ :=
  t^2/8-Real.log (bernoulliPartition p t)+p*t
noncomputable def bernoulliGapDeriv (p t : ℝ) : ℝ :=
  t/4-p*Real.exp t/bernoulliPartition p t+p

theorem bernoulli_partition_pos (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < bernoulliPartition p t := by
  by_cases h : p = 1
  · simp [bernoulliPartition, h, Real.exp_pos]
  · have hlt : p < 1 := lt_of_le_of_ne hp1 h
    have hprod := mul_nonneg hp (Real.exp_pos t).le
    unfold bernoulliPartition
    linarith

theorem bernoulli_gap_derivative (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    HasDerivAt (bernoulliGap p) (bernoulliGapDeriv p t) t := by
  have hZ : HasDerivAt (bernoulliPartition p) (p*Real.exp t) t := by
    change HasDerivAt (fun r : ℝ => 1-p+p*Real.exp r) (p*Real.exp t) t
    simpa only [zero_add] using (hasDerivAt_const t (1-p)).add
      ((Real.hasDerivAt_exp t).const_mul p)
  convert (((hasDerivAt_id t).pow 2 |>.div_const 8).sub
    (hZ.log (ne_of_gt (bernoulli_partition_pos p t hp hp1)))).add
    ((hasDerivAt_id t).const_mul p) using 1
  simp [bernoulliGap, bernoulliGapDeriv]
  ring

theorem bernoulli_gap_second_derivative (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    HasDerivAt (bernoulliGapDeriv p)
      (1/4-p*(1-p)*Real.exp t/(bernoulliPartition p t)^2) t := by
  have hZ : HasDerivAt (bernoulliPartition p) (p*Real.exp t) t := by
    change HasDerivAt (fun r : ℝ => 1-p+p*Real.exp r) (p*Real.exp t) t
    simpa only [zero_add] using (hasDerivAt_const t (1-p)).add
      ((Real.hasDerivAt_exp t).const_mul p)
  have hz := ne_of_gt (bernoulli_partition_pos p t hp hp1)
  convert (((hasDerivAt_id t).div_const 4).sub
    (((Real.hasDerivAt_exp t).const_mul p).div hZ hz)).add
    (hasDerivAt_const t p) using 1
  dsimp only [id_eq, bernoulliGapDeriv]
  field_simp
  unfold bernoulliPartition
  ring

theorem bernoulli_gap_curvature_nonneg (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ 1/4-p*(1-p)*Real.exp t/(bernoulliPartition p t)^2 := by
  have hz := bernoulli_partition_pos p t hp hp1
  have hsq := sq_nonneg (1-p-p*Real.exp t)
  have hb : 4*(p*(1-p)*Real.exp t) ≤ (bernoulliPartition p t)^2 := by
    unfold bernoulliPartition
    nlinarith
  have hdiv : p*(1-p)*Real.exp t/(bernoulliPartition p t)^2 ≤ 1/4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hz)).2
    linarith
  linarith

theorem bernoulli_gap_nonneg (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ bernoulliGap p t := by
  have heq : deriv (bernoulliGap p) = bernoulliGapDeriv p := by
    funext r
    exact (bernoulli_gap_derivative p r hp hp1).deriv
  have hc : ConvexOn ℝ Set.univ (bernoulliGap p) := by
    apply convexOn_univ_of_deriv2_nonneg
    · exact fun r => (bernoulli_gap_derivative p r hp hp1).differentiableAt
    · rw [heq]
      exact fun r => (bernoulli_gap_second_derivative p r hp hp1).differentiableAt
    · intro r
      change 0 ≤ deriv (deriv (bernoulliGap p)) r
      rw [heq, (bernoulli_gap_second_derivative p r hp hp1).deriv]
      exact bernoulli_gap_curvature_nonneg p r hp hp1
  have hv : bernoulliGap p 0 = 0 := by simp [bernoulliGap, bernoulliPartition]
  have hd : HasDerivAt (bernoulliGap p) 0 0 := by
    simpa [bernoulliGapDeriv, bernoulliPartition] using bernoulli_gap_derivative p 0 hp hp1
  rcases lt_trichotomy 0 t with ht | ht | ht
  · have h := hc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ t) ht hd
    rw [slope_def_field, hv, sub_zero, sub_zero] at h
    simpa only [zero_mul] using (le_div_iff₀ ht).1 h
  · simp [← ht, hv]
  · have h := hc.slope_le_of_hasDerivAt (Set.mem_univ t) (Set.mem_univ 0) ht hd
    rw [slope_def_field, hv] at h
    have hh := (div_le_iff₀ (sub_pos.mpr ht)).1 h
    linarith

theorem bernoulli_centered_mgf_bound (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (1-p)*Real.exp (-t*p)+p*Real.exp (t*(1-p)) ≤ Real.exp (t^2/8) := by
  have hg := bernoulli_gap_nonneg p t hp hp1
  have hz := bernoulli_partition_pos p t hp hp1
  have hlog : Real.log (bernoulliPartition p t)-p*t ≤ t^2/8 := by
    unfold bernoulliGap at hg
    linarith
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_sub, Real.exp_log hz] at he
  have heq : (1-p)*Real.exp (-t*p)+p*Real.exp (t*(1-p)) =
      bernoulliPartition p t/Real.exp (p*t) := by
    rw [show t*(1-p) = t+(-t*p) by ring, Real.exp_add]
    rw [show -t*p = -(p*t) by ring, Real.exp_neg]
    unfold bernoulliPartition
    field_simp
  rw [heq]
  exact he

end PRA
