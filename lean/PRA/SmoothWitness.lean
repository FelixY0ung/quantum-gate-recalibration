import PRA.Geometry
import PRA.PenroseProjection

open Set Filter Asymptotics
open scoped Topology

namespace PRA

section Taylor
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/- Local C² suffices: no global smoothness hypothesis is substituted. -/
theorem local_c2_linear_remainder (f : ℝ → F) (v : F)
    (hf : ContDiffAt ℝ 2 f 0) (hd : HasDerivAt f v 0) :
    (fun t => f t-f 0-t • v) =O[𝓝 (0 : ℝ)] (fun t => t^2) := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := 2) le_rfl (by norm_num)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hu
  let s := Metric.ball (0 : ℝ) ε
  have hsnhds : s ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hε
  have hfs : ContDiffOn ℝ 2 f s := hfu.mono hsub
  have ht := taylor_isLittleO (convex_ball (0 : ℝ) ε)
    (show (0 : ℝ) ∈ s by simpa [s] using hε) hfs
  have hseries : (fun t => f t-taylorWithinEval f 2 s 0 t) =O[𝓝 (0 : ℝ)] (fun t => t^2) := by
    have hn : 𝓝[Metric.ball (0 : ℝ) ε] 0 = 𝓝 (0 : ℝ) :=
      nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hε)
    rw [hn] at ht
    simpa using ht.isBigO
  let c := (1/2 : ℝ) • iteratedDerivWithin 2 f s 0
  have hc : (fun t : ℝ => t^2 • c) =O[𝓝 (0 : ℝ)] (fun t => t^2) := by
    apply IsBigO.of_bound ‖c‖
    exact Eventually.of_forall fun t => by simp [norm_smul, mul_comm]
  have hpoly : ∀ t, taylorWithinEval f 2 s 0 t = f 0+t • v+t^2 • c := by
    intro t
    norm_num [taylorWithinEval_succ, derivWithin_of_mem_nhds hsnhds, hd.deriv, c,
      smul_smul, mul_comm]
  have h := hseries.add hc
  convert h using 1
  funext t
  rw [hpoly]
  abel

theorem local_c2_zero_derivative (f : ℝ → F)
    (hf : ContDiffAt ℝ 2 f 0) (hd : HasDerivAt f 0 0) :
    (fun t => f t-f 0) =O[𝓝 (0 : ℝ)] (fun t => t^2) := by
  simpa using local_c2_linear_remainder f 0 hf hd

omit [NormedSpace ℝ F] in
theorem squared_norm_difference_bound (a b : F) :
    |‖a‖^2-‖b‖^2| ≤ ‖a-b‖*(‖a‖+‖b‖) := by
  have hid : ‖a‖^2-‖b‖^2 = (‖a‖-‖b‖)*(‖a‖+‖b‖) := by ring
  rw [hid, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b) (by positivity)

theorem local_c2_squared_norm_remainder (f : ℝ → F) (v : F)
    (hf : ContDiffAt ℝ 2 f 0) (hd : HasDerivAt f v 0) :
    (fun t => ‖f t-f 0‖^2-t^2*‖v‖^2) =O[𝓝 (0 : ℝ)] (fun t => |t|^3) := by
  have hr := (local_c2_linear_remainder f v hf hd).norm_left
  have ha : (fun t => ‖f t-f 0‖) =O[𝓝 (0 : ℝ)] (fun t => t) := by
    simpa using hd.isBigO_sub.norm_left
  have hb : (fun t : ℝ => ‖t • v‖) =O[𝓝 (0 : ℝ)] (fun t => t) := by
    apply IsBigO.of_bound ‖v‖
    exact Eventually.of_forall fun t => by simp [norm_smul, mul_comm]
  have hprod := hr.mul (ha.add hb)
  have hpoint : (fun t : ℝ => ‖f t-f 0‖^2-t^2*‖v‖^2) =O[𝓝 (0 : ℝ)]
      (fun t => ‖f t-f 0-t • v‖*(‖f t-f 0‖+‖t • v‖)) := by
    apply IsBigO.of_norm_le
    intro t
    have h := squared_norm_difference_bound (f t-f 0) (t • v)
    simpa [norm_smul, Real.norm_eq_abs, mul_pow] using h
  have h := hpoint.trans hprod
  convert h.norm_right using 1
  funext t
  simp only [Real.norm_eq_abs, abs_mul, abs_pow]
  ring

end Taylor
end PRA
