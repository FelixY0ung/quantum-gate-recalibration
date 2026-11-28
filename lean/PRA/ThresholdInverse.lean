import PRA.SmoothWitness
import PRA.ClosedStep

open Set Filter Asymptotics
open scoped Topology
namespace PRA

noncomputable def thresholdParameter (a q s : ℝ) : ℝ :=
  (a*Real.sin s+q*(1-Real.cos s))/Real.cos s

theorem threshold_parameter_smooth (a q : ℝ) :
    ContDiffAt ℝ 3 (thresholdParameter a q) 0 := by
  unfold thresholdParameter
  exact ((contDiffAt_const.mul Real.contDiff_sin.contDiffAt).add
    (contDiffAt_const.mul (contDiffAt_const.sub Real.contDiff_cos.contDiffAt))).div
      Real.contDiff_cos.contDiffAt (by norm_num)

theorem threshold_parameter_derivative (a q : ℝ) :
    HasDerivAt (thresholdParameter a q) a 0 := by
  have hh := (((Real.hasDerivAt_sin 0).const_mul a).add
    (((Real.hasDerivAt_cos 0).const_sub 1).const_mul q)).div
      (Real.hasDerivAt_cos 0) (by norm_num : Real.cos 0 ≠ 0)
  simpa [thresholdParameter] using hh

theorem threshold_local_inverse (a q : ℝ) (ha : 0 < a) :
    ∃ s : ℝ → ℝ, s 0 = 0 ∧ ContDiffAt ℝ 3 s 0 ∧ HasDerivAt s (1/a) 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        a*Real.sin (s t)-(q+t)*Real.cos (s t)+q = 0) ∧
      (fun t => s t-t/a) =O[𝓝 (0 : ℝ)] (fun t => t^2) := by
  have hc := threshold_parameter_smooth a q
  have hd := threshold_parameter_derivative a q
  have hn : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
  have ha0 : a ≠ 0 := ne_of_gt ha
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha0)
  have hd' : HasFDerivAt (thresholdParameter a q) (e : ℝ →L[ℝ] ℝ) 0 :=
    hd.hasFDerivAt_equiv ha0
  let s := hc.localInverse hd' hn
  have hf0 : thresholdParameter a q 0 = 0 := by simp [thresholdParameter]
  have hs0 : s 0 = 0 := by
    simpa only [hf0] using hc.localInverse_apply_image hd' hn
  have hsc : ContDiffAt ℝ 3 s 0 := by
    simpa only [hf0] using hc.to_localInverse hd' hn
  have hsd : HasDerivAt s (1/a) 0 := by
    have hh := (hc.hasStrictDerivAt' hd hn).to_localInverse ha0
    simpa only [hf0, one_div] using hh.hasDerivAt
  have hr : ∀ᶠ t in 𝓝 (0 : ℝ), thresholdParameter a q (s t) = t := by
    simpa only [hf0] using (hc.hasStrictFDerivAt' hd' hn).eventually_right_inverse
  have hcos : ∀ᶠ t in 𝓝 (0 : ℝ), Real.cos (s t) ≠ 0 := by
    have hh : ContinuousAt (fun t => Real.cos (s t)) 0 :=
      Real.continuous_cos.continuousAt.comp hsd.continuousAt
    exact hh.eventually_ne (by simp [hs0])
  refine ⟨s, hs0, hsc, hsd, ?_, ?_⟩
  · filter_upwards [hr, hcos] with t ht hct
    have hh := (div_eq_iff hct).1 ht
    linarith
  · have hsc2 : ContDiffAt ℝ 2 s 0 := hsc.of_le (by decide)
    have hh := local_c2_linear_remainder s (1/a) hsc2 hsd
    simpa [hs0, div_eq_mul_inv, mul_comm] using hh

end PRA
