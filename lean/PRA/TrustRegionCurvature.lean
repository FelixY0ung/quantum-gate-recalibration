import PRA.TrustRegionStationarity

open Set Filter
open scoped Topology
namespace PRA
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem trust_region_interior_curvature (b : E) (G : E →L[ℝ] E) (u z : E)
    (hG : ∀ x y, inner (𝕜 := ℝ) (G x) y = inner (𝕜 := ℝ) x (G y))
    (hu : ‖u‖ < 1) (hstationary : b + G u = 0)
    (hmax : IsMaxOn (trustQuadratic b G) (Metric.closedBall (0 : E) 1) u) :
    inner (𝕜 := ℝ) z (G z) ≤ 0 := by
  have hc : Continuous (fun t : ℝ => ‖u + t • z‖) := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖u + t • z‖ < 1 := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact (hc.continuousAt (x := 0)).eventually
      (isOpen_Iio.mem_nhds (by simpa using hu))
  obtain ⟨t, ht, htpos⟩ := (he.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)).exists
  have hmem : u + t • z ∈ Metric.closedBall (0 : E) 1 := by
    simpa using ht.le
  have hst : b + G u = (0 : ℝ) • u := by simpa using hstationary
  have hgap := trust_region_gap_identity b G u (u + t • z) 0 hG hst
  simp only [zero_mul, zero_sub, add_sub_cancel_left, map_smul,
    real_inner_smul_left, inner_smul_right] at hgap
  have hm := hmax hmem
  change trustQuadratic b G (u + t • z) ≤ trustQuadratic b G u at hm
  have htsq : 0 < t ^ 2 := sq_pos_of_pos htpos
  have hmul : t ^ 2 * inner (𝕜 := ℝ) z (G z) ≤ 0 := by nlinarith only [hgap, hm]
  exact (mul_le_mul_left htsq).mp (by simpa only [mul_zero] using hmul)

theorem trust_region_transversal_curvature (b : E) (G : E →L[ℝ] E)
    (u z : E) (lam : ℝ)
    (hG : ∀ x y, inner (𝕜 := ℝ) (G x) y = inner (𝕜 := ℝ) x (G y))
    (hu : ‖u‖ = 1) (hstationary : b + G u = lam • u)
    (hcross : inner (𝕜 := ℝ) u z ≠ 0)
    (hmax : IsMaxOn (trustQuadratic b G) (Metric.closedBall (0 : E) 1) u) :
    inner (𝕜 := ℝ) z (G z) ≤ lam * ‖z‖ ^ 2 := by
  have hz : z ≠ 0 := by intro hz; apply hcross; simp [hz]
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  let t : ℝ := -(2 * inner (𝕜 := ℝ) u z) / ‖z‖ ^ 2
  have ht : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hcross))
    (pow_ne_zero 2 hzn)
  have he : 2 * t * inner (𝕜 := ℝ) u z + t ^ 2 * ‖z‖ ^ 2 = 0 := by
    dsimp [t]
    field_simp
    ring
  have hv2 : ‖u + t • z‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, hu]
    nlinarith only [he]
  have hv : ‖u + t • z‖ = 1 := by nlinarith [norm_nonneg (u + t • z)]
  have hm := hmax (show u + t • z ∈ Metric.closedBall (0 : E) 1 by simp [hv])
  change trustQuadratic b G (u + t • z) ≤ trustQuadratic b G u at hm
  have hgap := trust_region_gap_identity b G u (u + t • z) lam hG hstationary
  simp only [hv, hu, sub_self, mul_zero, zero_div, zero_sub, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, map_smul,
    real_inner_smul_left, inner_smul_right] at hgap
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have hmul : 0 ≤ t ^ 2 * (lam * ‖z‖ ^ 2 - inner (𝕜 := ℝ) z (G z)) := by
    nlinarith only [hgap, hm]
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left ht2).mp hmul)

theorem trust_region_boundary_curvature (b : E) (G : E →L[ℝ] E)
    (u : E) (lam : ℝ)
    (hG : ∀ x y, inner (𝕜 := ℝ) (G x) y = inner (𝕜 := ℝ) x (G y))
    (hu : ‖u‖ = 1) (hstationary : b + G u = lam • u)
    (hmax : IsMaxOn (trustQuadratic b G) (Metric.closedBall (0 : E) 1) u) :
    ∀ z, inner (𝕜 := ℝ) z (G z) ≤ lam * ‖z‖ ^ 2 := by
  intro z
  by_cases hcross : inner (𝕜 := ℝ) u z = 0
  · have hc : Continuous (fun t : ℝ =>
        lam * ‖z + t • u‖ ^ 2 - inner (𝕜 := ℝ) (z + t • u) (G (z + t • u))) := by fun_prop
    have htend : Tendsto (fun t : ℝ =>
        lam * ‖z + t • u‖ ^ 2 - inner (𝕜 := ℝ) (z + t • u) (G (z + t • u)))
        (𝓝[>] 0) (𝓝 (lam * ‖z‖ ^ 2 - inner (𝕜 := ℝ) z (G z))) := by
      simpa only [zero_smul, add_zero] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hnonneg : 0 ≤ lam * ‖z‖ ^ 2 - inner (𝕜 := ℝ) z (G z) := by
      apply ge_of_tendsto htend
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hneq : inner (𝕜 := ℝ) u (z + t • u) ≠ 0 := by
        simp only [inner_add_right, inner_smul_right, hcross, real_inner_self_eq_norm_sq,
          hu, one_pow, mul_one, zero_add]
        exact ht.ne'
      exact sub_nonneg.mpr (trust_region_transversal_curvature b G u (z + t • u)
        lam hG hu hstationary hneq hmax)
    linarith
  · exact trust_region_transversal_curvature b G u z lam hG hu hstationary hcross hmax

end
end PRA
