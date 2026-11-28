import PRA.ObservationBound

open Set
namespace PRA
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def trustQuadratic (b : E) (G : E →L[ℝ] E) (x : E) : ℝ :=
  inner (𝕜 := ℝ) b x+inner (𝕜 := ℝ) x (G x)/2

theorem trust_region_gap_identity (b : E) (G : E →L[ℝ] E) (u v : E) (lam : ℝ)
    (hG : ∀ x y, inner (𝕜 := ℝ) (G x) y = inner (𝕜 := ℝ) x (G y))
    (hstationary : b+G u = lam • u) :
    trustQuadratic b G v-trustQuadratic b G u =
      lam*(‖v‖^2-‖u‖^2)/2-
        (lam*‖v-u‖^2-inner (𝕜 := ℝ) (v-u) (G (v-u)))/2 := by
  have hb : b = lam • u-G u := eq_sub_of_add_eq hstationary
  have hs : inner (𝕜 := ℝ) u (G v) = inner (𝕜 := ℝ) v (G u) := by
    rw [← hG, real_inner_comm]
  rw [norm_sub_sq_real]
  simp only [trustQuadratic, hb, inner_sub_left, inner_smul_left, map_sub,
    inner_sub_right, real_inner_self_eq_norm_sq, hs, starRingEnd_apply, star_trivial]
  rw [hG u v, ← hs, real_inner_comm u v, hG u u]
  ring

theorem trust_region_certificate_maximizes (b : E) (G : E →L[ℝ] E) (u : E) (lam : ℝ)
    (hG : ∀ x y, inner (𝕜 := ℝ) (G x) y = inner (𝕜 := ℝ) x (G y))
    (hstationary : b+G u = lam • u)
    (hpsd : ∀ z, inner (𝕜 := ℝ) z (G z) ≤ lam*‖z‖^2)
    (hlam : 0 ≤ lam) (_hu : ‖u‖ ≤ 1) (hcomp : lam*(‖u‖^2-1) = 0) :
    IsMaxOn (trustQuadratic b G) (Metric.closedBall (0 : E) 1) u := by
  intro v hv
  have hv' : ‖v‖ ≤ 1 := by simpa using hv
  have hv2 : ‖v‖^2 ≤ 1 := by nlinarith [norm_nonneg v]
  have hnorm := mul_le_mul_of_nonneg_left hv2 hlam
  have hgap := trust_region_gap_identity b G u v lam hG hstationary
  have hd := hpsd (v-u)
  have hn : lam*(‖v‖^2-‖u‖^2) ≤ 0 := by nlinarith only [hnorm, hcomp]
  have hh : trustQuadratic b G v-trustQuadratic b G u ≤ 0 := by
    rw [hgap]
    linarith only [hn, hd]
  exact sub_nonpos.mp hh

theorem trust_region_exact_support (b : E) (G : E →L[ℝ] E) (u : E) (lam : ℝ)
    (hG : ∀ x y, inner (𝕜 := ℝ) (G x) y = inner (𝕜 := ℝ) x (G y))
    (hstationary : b+G u = lam • u)
    (hpsd : ∀ z, inner (𝕜 := ℝ) z (G z) ≤ lam*‖z‖^2)
    (hlam : 0 ≤ lam) (hu : ‖u‖ ≤ 1) (hcomp : lam*(‖u‖^2-1) = 0) :
    functionSupport (Metric.closedBall (0 : E) 1) (trustQuadratic b G) =
      (lam+inner (𝕜 := ℝ) b u)/2 := by
  have hm := trust_region_certificate_maximizes b G u lam hG hstationary hpsd hlam hu hcomp
  have hmem : u ∈ Metric.closedBall (0 : E) 1 := by simpa using hu
  have heq : functionSupport (Metric.closedBall (0 : E) 1) (trustQuadratic b G) =
      trustQuadratic b G u := by
    apply le_antisymm
    · exact csSup_le ⟨_,u,hmem,rfl⟩ (by rintro _ ⟨v,hv,rfl⟩; exact hm hv)
    · exact le_functionSupport ⟨_, by rintro _ ⟨v,hv,rfl⟩; exact hm hv⟩ hmem
  rw [heq]
  have hs := congrArg (fun x => inner (𝕜 := ℝ) x u) hstationary
  simp only [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
    starRingEnd_apply, star_trivial] at hs
  unfold trustQuadratic
  rw [hG u u] at hs
  nlinarith

end
end PRA
