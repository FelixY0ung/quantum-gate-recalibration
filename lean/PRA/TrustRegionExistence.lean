import PRA.TrustRegionCurvature

open Set
namespace PRA
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem trust_region_certificate_at_maximum (b : E) (G : E →L[ℝ] E) (u : E)
    (hG : ∀ x y, inner (𝕜 := ℝ) (G x) y = inner (𝕜 := ℝ) x (G y))
    (hu : ‖u‖ ≤ 1)
    (hmax : IsMaxOn (trustQuadratic b G) (Metric.closedBall (0 : E) 1) u) :
    ∃ lam : ℝ, 0 ≤ lam ∧ b + G u = lam • u ∧
      lam * (‖u‖ ^ 2 - 1) = 0 ∧
      ∀ z, inner (𝕜 := ℝ) z (G z) ≤ lam * ‖z‖ ^ 2 := by
  obtain ⟨lam, hlam, hs, hcomp⟩ := trust_region_stationary_multiplier b G u hG hu hmax
  refine ⟨lam, hlam, hs, hcomp, ?_⟩
  rcases lt_or_eq_of_le hu with hint | hboundary
  · have hnorm : ‖u‖ ^ 2 - 1 < 0 := by nlinarith [norm_nonneg u]
    have hlam0 : lam = 0 := (mul_eq_zero.mp hcomp).resolve_right hnorm.ne
    have hzero : b + G u = 0 := by simpa [hlam0] using hs
    intro z
    simpa [hlam0] using trust_region_interior_curvature b G u z hG hint hzero hmax
  · exact trust_region_boundary_curvature b G u lam hG hboundary hs hmax

theorem trust_region_optimality_iff_certificate (b : E) (G : E →L[ℝ] E) (u : E)
    (hG : ∀ x y, inner (𝕜 := ℝ) (G x) y = inner (𝕜 := ℝ) x (G y))
    (hu : ‖u‖ ≤ 1) :
    IsMaxOn (trustQuadratic b G) (Metric.closedBall (0 : E) 1) u ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ b + G u = lam • u ∧
        lam * (‖u‖ ^ 2 - 1) = 0 ∧
        ∀ z, inner (𝕜 := ℝ) z (G z) ≤ lam * ‖z‖ ^ 2 := by
  constructor
  · exact trust_region_certificate_at_maximum b G u hG hu
  · rintro ⟨lam, hlam, hs, hcomp, hpsd⟩
    exact trust_region_certificate_maximizes b G u lam hG hs hpsd hlam hu hcomp

theorem trust_region_certificate_exists [FiniteDimensional ℝ E]
    (b : E) (G : E →L[ℝ] E)
    (hG : ∀ x y, inner (𝕜 := ℝ) (G x) y = inner (𝕜 := ℝ) x (G y)) :
    ∃ (u : E) (lam : ℝ), ‖u‖ ≤ 1 ∧ 0 ≤ lam ∧ b + G u = lam • u ∧
      lam * (‖u‖ ^ 2 - 1) = 0 ∧
      (∀ z, inner (𝕜 := ℝ) z (G z) ≤ lam * ‖z‖ ^ 2) ∧
      IsMaxOn (trustQuadratic b G) (Metric.closedBall (0 : E) 1) u := by
  have hc : Continuous (trustQuadratic b G) := by unfold trustQuadratic; fun_prop
  obtain ⟨u, hu, hmax⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    (show (Metric.closedBall (0 : E) 1).Nonempty from ⟨0, by simp⟩) hc.continuousOn
  have hun : ‖u‖ ≤ 1 := by simpa using hu
  obtain ⟨lam, hlam, hs, hcomp, hpsd⟩ := trust_region_certificate_at_maximum b G u hG hun hmax
  exact ⟨u, lam, hun, hlam, hs, hcomp, hpsd, hmax⟩

theorem trust_region_support_exact [FiniteDimensional ℝ E]
    (b : E) (G : E →L[ℝ] E)
    (hG : ∀ x y, inner (𝕜 := ℝ) (G x) y = inner (𝕜 := ℝ) x (G y)) :
    ∃ (u : E) (lam : ℝ), ‖u‖ ≤ 1 ∧ 0 ≤ lam ∧ b + G u = lam • u ∧
      lam * (‖u‖ ^ 2 - 1) = 0 ∧
      (∀ z, inner (𝕜 := ℝ) z (G z) ≤ lam * ‖z‖ ^ 2) ∧
      functionSupport (Metric.closedBall (0 : E) 1) (trustQuadratic b G) =
        trustQuadratic b G u ∧
      trustQuadratic b G u = (lam + inner (𝕜 := ℝ) b u) / 2 := by
  obtain ⟨u, lam, hu, hlam, hs, hcomp, hpsd, hmax⟩ := trust_region_certificate_exists b G hG
  have he := trust_region_exact_support b G u lam hG hs hpsd hlam hu hcomp
  have hbdd : BddAbove ((trustQuadratic b G) '' Metric.closedBall (0 : E) 1) :=
    ⟨trustQuadratic b G u, by rintro _ ⟨v, hv, rfl⟩; exact hmax hv⟩
  have hsup : functionSupport (Metric.closedBall (0 : E) 1) (trustQuadratic b G) =
      trustQuadratic b G u := by
    apply le_antisymm
    · exact csSup_le ⟨_, u, by simpa using hu, rfl⟩
        (by rintro _ ⟨v, hv, rfl⟩; exact hmax hv)
    · exact le_functionSupport hbdd (by simpa using hu)
  exact ⟨u, lam, hu, hlam, hs, hcomp, hpsd, hsup, hsup.symm.trans he⟩

end
end PRA
