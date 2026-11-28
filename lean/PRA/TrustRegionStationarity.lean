import PRA.TrustRegionCertificate

open Set Filter
open scoped Topology
namespace PRA
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem trust_quadratic_hasFDerivAt (b : E) (G : E →L[ℝ] E) (u : E)
    (hG : ∀ x y, inner (𝕜 := ℝ) (G x) y = inner (𝕜 := ℝ) x (G y)) :
    HasFDerivAt (trustQuadratic b G) (innerSL ℝ (b + G u)) u := by
  have hlin := (hasFDerivAt_const (c := b) u).inner ℝ (hasFDerivAt_id u)
  have hquad := ((hasFDerivAt_id u).inner ℝ G.hasFDerivAt).mul_const (1 / 2 : ℝ)
  convert hlin.add hquad using 1
  · ext z
    simp only [trustQuadratic, id_eq]
    ring
  · ext z
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.id_apply, id_eq, innerSL_apply,
      inner_zero_left, add_zero, inner_add_left, smul_eq_mul]
    rw [← hG u z, real_inner_comm z (G u)]
    ring

theorem trust_region_gradient_normal (b : E) (G : E →L[ℝ] E) (u v : E)
    (hG : ∀ x y, inner (𝕜 := ℝ) (G x) y = inner (𝕜 := ℝ) x (G y))
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hmax : IsMaxOn (trustQuadratic b G) (Metric.closedBall (0 : E) 1) u) :
    inner (𝕜 := ℝ) (b + G u) (v - u) ≤ 0 := by
  have hsegment := (convex_closedBall (0 : E) (1 : ℝ)).segment_subset
    (show u ∈ Metric.closedBall (0 : E) 1 by simpa using hu)
    (show v ∈ Metric.closedBall (0 : E) 1 by simpa using hv)
  exact hmax.localize.hasFDerivWithinAt_nonpos
    (trust_quadratic_hasFDerivAt b G u hG).hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hsegment)

theorem trust_region_stationary_multiplier (b : E) (G : E →L[ℝ] E) (u : E)
    (hG : ∀ x y, inner (𝕜 := ℝ) (G x) y = inner (𝕜 := ℝ) x (G y))
    (hu : ‖u‖ ≤ 1)
    (hmax : IsMaxOn (trustQuadratic b G) (Metric.closedBall (0 : E) 1) u) :
    ∃ lam : ℝ, 0 ≤ lam ∧ b + G u = lam • u ∧ lam * (‖u‖ ^ 2 - 1) = 0 := by
  let g := b + G u
  by_cases hg : g = 0
  · refine ⟨0, le_rfl, ?_, by simp⟩
    simpa only [zero_smul] using hg
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hv : ‖(‖g‖⁻¹ : ℝ) • g‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgn), inv_mul_cancel₀ hgn.ne']
  have hn := trust_region_gradient_normal b G u ((‖g‖⁻¹ : ℝ) • g) hG hu hv hmax
  change inner (𝕜 := ℝ) g ((‖g‖⁻¹ : ℝ) • g - u) ≤ 0 at hn
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hn
  have hinv : ‖g‖⁻¹ * ‖g‖ ^ 2 = ‖g‖ := by field_simp; ring
  rw [hinv] at hn
  have hc := real_inner_le_norm g u
  have hnorm : ‖u‖ = 1 := by nlinarith
  have heq : inner (𝕜 := ℝ) g u = ‖g‖ * ‖u‖ := by nlinarith
  have hs := (inner_eq_norm_mul_iff_real.mp heq)
  rw [hnorm, one_smul] at hs
  exact ⟨‖g‖, hgn.le, hs, by rw [hnorm]; ring⟩

end
end PRA
