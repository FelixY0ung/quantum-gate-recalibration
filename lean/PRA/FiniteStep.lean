import Mathlib

open Filter Set
open scoped Topology

namespace PRA

noncomputable def stepBound (a b q s : ℝ) : ℝ := a*(1-Real.cos s)-b*Real.sin s+q*s

theorem stepBound_zero (a b q : ℝ) : stepBound a b q 0 = 0 := by
  simp [stepBound]

theorem toy_constants_valid (η R : ℝ) (hη : 0 < η) (hR : 0 < R) (hR2 : R < 2) :
    0 < η/2-η*R^2/8 ∧ 0 ≤ η*Real.sqrt 3*R^3/4 := by
  have hsq : R^2 < 4 := by nlinarith
  constructor
  · have hp := mul_pos hη (show 0 < 4-R^2 by linarith)
    nlinarith
  · positivity

theorem stepBound_decomposition (a b q s : ℝ) :
    stepBound a b q s = a*(1-Real.cos s)+q*(s-Real.sin s)+(q-b)*Real.sin s := by
  unfold stepBound
  ring

theorem stepBound_deriv (a b q s : ℝ) :
    HasDerivAt (stepBound a b q) (a*Real.sin s-b*Real.cos s+q) s := by
  convert (((hasDerivAt_const s a).mul
    ((hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s))).sub
    ((hasDerivAt_const s b).mul (Real.hasDerivAt_sin s))).add
    ((hasDerivAt_const s q).mul (hasDerivAt_id s)) using 1
  simp [stepBound]

theorem stepBound_second_deriv (a b q s : ℝ) :
    HasDerivAt (fun t => a*Real.sin t-b*Real.cos t+q)
      (a*Real.cos s+b*Real.sin s) s := by
  convert (((hasDerivAt_const s a).mul (Real.hasDerivAt_sin s)).sub
    ((hasDerivAt_const s b).mul (Real.hasDerivAt_cos s))).add
    (hasDerivAt_const s q) using 1
  simp

theorem stepBound_positive_if_b_le_q (a b q s : ℝ)
    (ha : 0 < a) (hq : 0 ≤ q) (hb : b ≤ q) (hs : 0 < s) (hπ : s < Real.pi/2) :
    0 < stepBound a b q s := by
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs (by linarith [Real.pi_pos])
  have hcos : Real.cos s < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := s)
      (by norm_num) (by linarith [Real.pi_pos]) hs
    simpa using this
  have hsine := Real.sin_le hs.le
  rw [stepBound_decomposition]
  have : 0 < a*(1-Real.cos s) := mul_pos ha (by linarith)
  have : 0 ≤ q*(s-Real.sin s) := mul_nonneg hq (by linarith)
  have : 0 ≤ (q-b)*Real.sin s := mul_nonneg (by linarith) hsin.le
  linarith

theorem stepBound_negative_exists_iff (a b q sbar : ℝ)
    (ha : 0 < a) (hq : 0 ≤ q) (hbar : 0 < sbar) (hπ : sbar < Real.pi/2) :
    (∃ s ∈ Ioc (0 : ℝ) sbar, stepBound a b q s < 0) ↔ q < b := by
  constructor
  · rintro ⟨s, hs, hneg⟩
    by_contra hnot
    have hpos := stepBound_positive_if_b_le_q a b q s ha hq (le_of_not_gt hnot)
      hs.1 (hs.2.trans_lt hπ)
    linarith
  · intro hqb
    have hd : HasDerivAt (stepBound a b q) (q-b) 0 := by
      simpa [sub_eq_add_neg, add_comm] using stepBound_deriv a b q 0
    have hlim := hd.tendsto_slope_zero_right
    have hsl : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ * stepBound a b q s < 0 := by
      have h := hlim.eventually (gt_mem_nhds (show q-b < 0 by linarith))
      simpa [stepBound_zero, smul_eq_mul] using h
    have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := eventually_mem_nhdsWithin
    have hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < sbar :=
      nhdsWithin_le_nhds (gt_mem_nhds hbar)
    obtain ⟨s, hs, hp, hb⟩ := (hsl.and (hpos.and hlt)).exists
    refine ⟨s, ⟨hp, hb.le⟩, ?_⟩
    by_contra hn
    have hn' := mul_nonneg (inv_nonneg.mpr hp.le) (le_of_not_gt hn)
    linarith

theorem stepBound_curvature_positive (a b q s sbar : ℝ)
    (ha : 0 < a) (hq : 0 ≤ q) (hb : q < b)
    (hs : s ∈ Icc (0 : ℝ) sbar) (hπ : sbar < Real.pi/2) :
    0 < a*Real.cos s+b*Real.sin s := by
  have hc : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩
  have hsn : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.pi_pos])
  have h1 := mul_pos ha hc
  have h2 := mul_nonneg (show 0 ≤ b by linarith) hsn
  linarith

theorem stepBound_strictConvex (a b q sbar : ℝ)
    (ha : 0 < a) (hq : 0 ≤ q) (hb : q < b) (hπ : sbar < Real.pi/2) :
    StrictConvexOn ℝ (Icc (0 : ℝ) sbar) (stepBound a b q) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Icc _ _) (by unfold stepBound; fun_prop)
  intro s hs
  have hderiv : deriv (stepBound a b q) = fun t => a*Real.sin t-b*Real.cos t+q := by
    funext t
    exact (stepBound_deriv a b q t).deriv
  change 0 < deriv (deriv (stepBound a b q)) s
  rw [hderiv, (stepBound_second_deriv a b q s).deriv]
  exact stepBound_curvature_positive a b q s sbar ha hq hb hs hπ

end PRA
