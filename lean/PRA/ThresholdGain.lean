import PRA.ThresholdInverse
import PRA.HigherTaylor

open Set Filter Asymptotics
open scoped Topology
namespace PRA

theorem threshold_gain_expansion (a q : ℝ) (ha : 0 < a) (s : ℝ → ℝ)
    (hs0 : s 0 = 0) (hsc : ContDiffAt ℝ 2 s 0) (hsd : HasDerivAt s (1/a) 0) :
    (fun t => -stepBound a (q+t) q (s t)-t^2/(2*a)) =O[𝓝 (0 : ℝ)]
      (fun t => t^3) := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hsO : s =O[𝓝 (0 : ℝ)] (fun t => t) := by
    simpa only [hs0, sub_zero] using hsd.isBigO_sub
  have hsin := (sine_local_cubic_remainder.comp_tendsto
    (show Tendsto s (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) by simpa [hs0] using hsd.continuousAt.tendsto)).trans
      (hsO.pow 3)
  have hcos := (cosine_local_cubic_remainder.comp_tendsto
    (show Tendsto s (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) by simpa [hs0] using hsd.continuousAt.tendsto)).trans
      (hsO.pow 3)
  have herr2 : (fun t => s t-t/a) =O[𝓝 (0 : ℝ)] (fun t => t^2) := by
    simpa [hs0, div_eq_mul_inv, mul_comm] using local_c2_linear_remainder s (1/a) hsc hsd
  have hed : HasDerivAt (fun t => s t-t/a) 0 0 := by
    convert hsd.sub ((hasDerivAt_id 0).div_const a) using 1
    simp
  have herr1 : (fun t => s t-t/a) =O[𝓝 (0 : ℝ)] (fun t => t) := by
    simpa [hs0] using hed.isBigO_sub
  have herr3 : (fun t => (s t-t/a)^2) =O[𝓝 (0 : ℝ)] (fun t => t^3) := by
    convert herr2.mul herr1 using 1
    funext t
    ring
  have hb : (fun t : ℝ => q+t) =O[𝓝 (0 : ℝ)] (fun _ => (1 : ℝ)) := by
    apply IsBigO.of_bound (|q|+1)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with t ht
    have ht1 : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    simp only [Real.norm_eq_abs, abs_one, mul_one]
    exact (abs_add_le _ _).trans (by linarith)
  have hp : (fun t => (q+t)*(Real.sin (s t)-s t)) =O[𝓝 (0 : ℝ)] (fun t => t^3) := by
    simpa using hb.mul hsin
  have hh := ((hcos.const_mul_left a).add hp).sub (herr3.const_mul_left (a/2))
  convert hh using 1
  funext t
  dsimp [stepBound]
  field_simp
  ring

theorem near_threshold_local_solution (a q : ℝ) (ha : 0 < a) :
    ∃ s : ℝ → ℝ, s 0 = 0 ∧ ContDiffAt ℝ 3 s 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), a*Real.sin (s t)-(q+t)*Real.cos (s t)+q = 0) ∧
      (fun t => s t-t/a) =O[𝓝 (0 : ℝ)] (fun t => t^2) ∧
      (fun t => -stepBound a (q+t) q (s t)-t^2/(2*a)) =O[𝓝 (0 : ℝ)] (fun t => t^3) := by
  obtain ⟨s, hs0, hsc, hsd, hr, hex⟩ := threshold_local_inverse a q ha
  exact ⟨s, hs0, hsc, hr, hex,
    threshold_gain_expansion a q ha s hs0 (hsc.of_le (by decide)) hsd⟩

end PRA
