import PRA.ThresholdGain

open Set Filter Asymptotics
open scoped Topology
namespace PRA

theorem positive_stationary_root_unique (a b q s r : ℝ)
    (ha : 0 < a) (hq : 0 ≤ q) (hb : q < b)
    (hs : s ∈ Ioo (0 : ℝ) (Real.pi/2)) (hr : r ∈ Ioo (0 : ℝ) (Real.pi/2))
    (hds : a*Real.sin s-b*Real.cos s+q = 0)
    (hdr : a*Real.sin r-b*Real.cos r+q = 0) : s = r := by
  let M := max s r
  have hM : M < Real.pi/2 := max_lt hs.2 hr.2
  have hc := stepBound_strictConvex a b q M ha hq hb hM
  have hm := hc.strictMonoOn_deriv (fun x _ => (stepBound_deriv a b q x).differentiableAt)
  apply hm.injOn ⟨hs.1.le, le_max_left _ _⟩ ⟨hr.1.le, le_max_right _ _⟩
  rw [(stepBound_deriv a b q s).deriv, (stepBound_deriv a b q r).deriv, hds, hdr]

theorem near_threshold_optimal_expansions (a q sbar : ℝ)
    (ha : 0 < a) (hq : 0 ≤ q) (hbar : 0 < sbar) (hpi : sbar < Real.pi/2) :
    ∃ s : ℝ → ℝ,
      (∀ᶠ t in 𝓝[>] (0 : ℝ),
        max 0 (min sbar (stationaryStep a (q+t) q)) = s t) ∧
      (fun t => s t-t/a) =O[𝓝 (0 : ℝ)] (fun t => t^2) ∧
      (fun t => -stepBound a (q+t) q (s t)-t^2/(2*a)) =O[𝓝 (0 : ℝ)] (fun t => t^3) := by
  obtain ⟨s, hs0, hsc, hsd, hroot, hexp⟩ := threshold_local_inverse a q ha
  have hgain := threshold_gain_expansion a q ha s hs0 (hsc.of_le (by decide)) hsd
  refine ⟨s, ?_, hexp, hgain⟩
  have hlim := hsd.tendsto_slope_zero_right
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹*s t := by
    have hh := hlim.eventually (lt_mem_nhds (show (0 : ℝ) < 1/a by positivity))
    simpa [hs0, smul_eq_mul] using hh
  have hupper : ∀ᶠ t in 𝓝[>] (0 : ℝ), s t < sbar :=
    nhdsWithin_le_nhds (hsd.continuousAt.eventually (gt_mem_nhds (by simpa [hs0] using hbar)))
  have hroot' := nhdsWithin_le_nhds hroot (s := Ioi (0 : ℝ))
  have htpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  filter_upwards [hpos, hupper, hroot', htpos] with t hpt hut hrt ht
  have hst : 0 < s t := by
    have hh : 0 < t⁻¹ := inv_pos.2 ht
    by_contra hn
    have hh' := mul_nonpos_of_nonneg_of_nonpos hh.le (le_of_not_gt hn)
    linarith
  have hb : q < q+t := by linarith
  have hp := stationaryStep_properties a (q+t) q ha hq hb
  have he := positive_stationary_root_unique a (q+t) q (s t) (stationaryStep a (q+t) q)
    ha hq hb ⟨hst, hut.trans hpi⟩ ⟨hp.1, hp.2.1⟩ hrt hp.2.2
  rw [← he, min_eq_right hut.le, max_eq_right hst.le]

end PRA
