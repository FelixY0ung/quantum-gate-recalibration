import PRA.SmoothWitness

open Set Filter Asymptotics
open scoped Topology
namespace PRA

theorem local_c3_quadratic_remainder (f : ℝ → ℝ) (v w : ℝ)
    (hf : ContDiffAt ℝ 3 f 0) (hd : HasDerivAt f v 0)
    (hd2 : HasDerivAt (deriv f) w 0) :
    (fun t => f t-f 0-t*v-t^2*w/2) =O[𝓝 (0 : ℝ)] (fun t => t^3) := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := 3) le_rfl (by norm_num)
  obtain ⟨eps, heps, hsub⟩ := Metric.mem_nhds_iff.mp hu
  let s := Metric.ball (0 : ℝ) eps
  have hsnhds : s ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 heps
  have hfs : ContDiffOn ℝ 3 f s := hfu.mono hsub
  have ht := taylor_isLittleO (convex_ball (0 : ℝ) eps)
    (show (0 : ℝ) ∈ s by simpa [s] using heps) hfs
  have hseries : (fun t => f t-taylorWithinEval f 3 s 0 t) =O[𝓝 (0 : ℝ)]
      (fun t => t^3) := by
    have hn : 𝓝[Metric.ball (0 : ℝ) eps] 0 = 𝓝 (0 : ℝ) :=
      nhdsWithin_eq_nhds.mpr hsnhds
    rw [hn] at ht
    simpa using ht.isBigO
  have he : derivWithin f s =ᶠ[𝓝 (0 : ℝ)] deriv f := by
    filter_upwards [hsnhds] with x hx
    exact derivWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hx)
  have hsecond : iteratedDerivWithin 2 f s 0 = w := by
    simp only [show (2 : ℕ) = 1+1 from rfl, iteratedDerivWithin_succ',
      iteratedDerivWithin_one, iteratedDerivWithin_zero]
    rw [derivWithin_of_mem_nhds hsnhds, he.deriv_eq, hd2.deriv]
  let c := iteratedDerivWithin 3 f s 0/6
  have hc : (fun t : ℝ => t^3*c) =O[𝓝 (0 : ℝ)] (fun t => t^3) := by
    apply IsBigO.of_bound |c|
    exact Eventually.of_forall fun t => by simp [Real.norm_eq_abs, abs_mul, mul_comm]
  have hpoly : ∀ t, taylorWithinEval f 3 s 0 t = f 0+t*v+t^2*w/2+t^3*c := by
    intro t
    norm_num [taylorWithinEval_succ, derivWithin_of_mem_nhds hsnhds,
      hd.deriv, hsecond, c, smul_eq_mul]
    ring
  have hh := hseries.add hc
  convert hh using 1
  funext t
  rw [hpoly]
  ring

theorem sine_local_cubic_remainder :
    (fun t : ℝ => Real.sin t-t) =O[𝓝 (0 : ℝ)] (fun t => t^3) := by
  have hd2 : HasDerivAt (deriv Real.sin) 0 0 := by
    simpa [Real.deriv_sin] using Real.hasDerivAt_cos 0
  simpa using local_c3_quadratic_remainder Real.sin 1 0 Real.contDiff_sin.contDiffAt
    (by simpa using Real.hasDerivAt_sin 0) hd2

theorem cosine_local_cubic_remainder :
    (fun t : ℝ => Real.cos t-1+t^2/2) =O[𝓝 (0 : ℝ)] (fun t => t^3) := by
  have hd2 : HasDerivAt (deriv Real.cos) (-1) 0 := by
    simpa [Real.deriv_cos] using (Real.hasDerivAt_sin 0).neg
  have hh := local_c3_quadratic_remainder Real.cos 0 (-1)
    Real.contDiff_cos.contDiffAt (by simpa using Real.hasDerivAt_cos 0) hd2
  convert hh using 1
  funext t
  simp only [Real.cos_zero]
  ring

end PRA
