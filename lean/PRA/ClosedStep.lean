import PRA.FiniteStep

open Set
namespace PRA

/- Since a>0, atan2(b,a) is the first-quadrant angle arctan(b/a).
   The formal expression uses this equivalent real arctangent convention. -/
noncomputable def stationaryStep (a b q : ℝ) : ℝ :=
  Real.arctan (b/a)-Real.arcsin (q/Real.sqrt (a^2+b^2))

theorem stationaryStep_properties (a b q : ℝ) (ha : 0 < a) (hq : 0 ≤ q) (hb : q < b) :
    0 < stationaryStep a b q ∧ stationaryStep a b q < Real.pi/2 ∧
      a*Real.sin (stationaryStep a b q)-b*Real.cos (stationaryStep a b q)+q = 0 := by
  let r := Real.sqrt (a^2+b^2)
  let θ := Real.arctan (b/a)
  let β := Real.arcsin (q/r)
  have hbpos : 0 < b := by linarith
  have hrsq : r^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  have hrpos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hbr : b < r := by nlinarith [sq_pos_of_pos ha]
  have hden : Real.sqrt (1+(b/a)^2) = r/a := by
    have heq : 1+(b/a)^2 = (a^2+b^2)/a^2 := by field_simp
    rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, abs_of_pos ha]
  have hsinθ : Real.sin θ = b/r := by
    dsimp [θ]
    rw [Real.sin_arctan, hden]
    field_simp
  have hcosθ : Real.cos θ = a/r := by
    dsimp [θ]
    rw [Real.cos_arctan, hden]
    field_simp
  have hqlo : -1 ≤ q/r := (show -1 ≤ (0 : ℝ) by norm_num).trans (div_nonneg hq hrpos.le)
  have hqr : q/r < b/r := (div_lt_div_iff_of_pos_right hrpos).2 hb
  have hbr1 : b/r < 1 := (div_lt_one hrpos).2 hbr
  have hsinβ : Real.sin β = q/r := Real.sin_arcsin hqlo (hqr.trans hbr1).le
  have hθrange := Real.arctan_mem_Ioo (b/a)
  have hθarc : Real.arcsin (b/r) = θ :=
    Real.arcsin_eq_of_sin_eq hsinθ ⟨hθrange.1.le, hθrange.2.le⟩
  have hβθ : β < θ := by
    rw [← hθarc]
    exact Real.arcsin_lt_arcsin hqlo hqr hbr1.le
  have hβ0 : 0 ≤ β := Real.arcsin_nonneg.2 (div_nonneg hq hrpos.le)
  change 0 < θ-β ∧ θ-β < Real.pi/2 ∧ a*Real.sin (θ-β)-b*Real.cos (θ-β)+q = 0
  refine ⟨by linarith, by linarith [hθrange.2], ?_⟩
  rw [Real.sin_sub, Real.cos_sub, hsinθ, hcosθ, hsinβ]
  have hn : r ≠ 0 := ne_of_gt hrpos
  field_simp
  linear_combination q*r*hrsq

theorem clipped_stationaryStep_minimizes
    (a b q sbar : ℝ) (ha : 0 < a) (hq : 0 ≤ q) (hb : q < b)
    (hbar : 0 < sbar) (hπ : sbar < Real.pi/2) :
    IsMinOn (stepBound a b q) (Icc (0 : ℝ) sbar)
      (max 0 (min sbar (stationaryStep a b q))) := by
  let r := stationaryStep a b q
  have hroot := stationaryStep_properties a b q ha hq hb
  have hr : 0 < r := hroot.1
  have hrπ : r < Real.pi/2 := hroot.2.1
  have hdr : deriv (stepBound a b q) r = 0 := by
    rw [(stepBound_deriv a b q r).deriv]
    exact hroot.2.2
  let M := max sbar r
  have hMπ : M < Real.pi/2 := max_lt hπ hrπ
  have hc := (stepBound_strictConvex a b q M ha hq hb hMπ).convexOn
  have hdiff : ∀ x ∈ Icc (0 : ℝ) M, DifferentiableAt ℝ (stepBound a b q) x :=
    fun x _ => (stepBound_deriv a b q x).differentiableAt
  have hmono := hc.monotoneOn_deriv hdiff
  have hbarM : sbar ∈ Icc (0 : ℝ) M := ⟨hbar.le, le_max_left _ _⟩
  have hrM : r ∈ Icc (0 : ℝ) M := ⟨hr.le, le_max_right _ _⟩
  have hclip : max 0 (min sbar r) = min sbar r := max_eq_right (le_min hbar.le hr.le)
  change IsMinOn (stepBound a b q) (Icc (0 : ℝ) sbar) (max 0 (min sbar r))
  rw [hclip]
  intro y hy
  have hyM : y ∈ Icc (0 : ℝ) M := ⟨hy.1, hy.2.trans (le_max_left _ _)⟩
  by_cases hbr : sbar ≤ r
  · rw [min_eq_left hbr]
    rcases eq_or_lt_of_le hy.2 with heq | hlt
    · simp [heq]
    · have hdbar : deriv (stepBound a b q) sbar ≤ 0 := by
        have h := hmono hbarM hrM hbr
        simpa [hdr] using h
      have hs := (hc.slope_le_deriv hyM hbarM hlt (hdiff sbar hbarM)).trans hdbar
      rw [slope_def_field] at hs
      have hn := (div_le_iff₀ (sub_pos.mpr hlt)).mp hs
      simpa using hn
  · rw [min_eq_right (le_of_not_ge hbr)]
    rcases lt_trichotomy y r with hlt | heq | hgt
    · have hs := hc.slope_le_deriv hyM hrM hlt (hdiff r hrM)
      rw [hdr, slope_def_field] at hs
      have hn := (div_le_iff₀ (sub_pos.mpr hlt)).mp hs
      simpa using hn
    · simp [heq]
    · have hs := hc.deriv_le_slope hrM hyM hgt (hdiff r hrM)
      rw [hdr, slope_def_field] at hs
      have hn := (le_div_iff₀ (sub_pos.mpr hgt)).mp hs
      simpa using hn

end PRA
