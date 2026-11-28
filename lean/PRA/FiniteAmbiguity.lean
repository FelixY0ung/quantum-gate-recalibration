import PRA.PenroseProjection

namespace PRA
section
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def finiteResponses (A : E →L[ℝ] F) (B : E →L[ℝ] G) (W : F →L[ℝ] F)
    (ρ t scale : ℝ) : Set ℝ :=
  {v | ∃ x : E, ‖x‖ ≤ ρ ∧ scale*‖W (A x)‖ ≤ t ∧ v = ‖B x‖}

theorem finite_response_pointwise_upper
    (A : E →L[ℝ] F) (B : E →L[ℝ] G) (D : F →L[ℝ] E)
    (R W : F →L[ℝ] F) (hRW : R.comp W = ContinuousLinearMap.id ℝ F)
    (ρ t scale : ℝ) (hscale : 0 < scale) {x : E}
    (hx : ‖x‖ ≤ ρ) (hn : scale*‖W (A x)‖ ≤ t) :
    ‖B x‖ ≤ ρ*‖B.comp (ContinuousLinearMap.id ℝ E-D.comp A)‖+
      t*‖(B.comp D).comp R‖/scale := by
  let P := ContinuousLinearMap.id ℝ E-D.comp A
  let T := (B.comp D).comp R
  have heq : B x = (B.comp P) x+T (W (A x)) := by
    have hr : R (W (A x)) = A x := congrArg (fun f : F →L[ℝ] F => f (A x)) hRW
    simp [P, T, hr, map_sub]
  have hwhite : ‖W (A x)‖ ≤ t/scale := by
    apply (le_div_iff₀ hscale).2
    nlinarith
  have h1 := (B.comp P).le_opNorm x
  have h2 := T.le_opNorm (W (A x))
  have h3 := mul_le_mul_of_nonneg_left hx (norm_nonneg (B.comp P))
  have h4 := mul_le_mul_of_nonneg_left hwhite (norm_nonneg T)
  rw [heq]
  calc
    ‖(B.comp P) x+T (W (A x))‖ ≤ ‖(B.comp P) x‖+‖T (W (A x))‖ := norm_add_le _ _
    _ ≤ ‖B.comp P‖*ρ+‖T‖*(t/scale) := add_le_add (h1.trans h3) (h2.trans h4)
    _ = ρ*‖B.comp P‖+t*‖T‖/scale := by ring

theorem finite_ambiguity_upper
    (A : E →L[ℝ] F) (B : E →L[ℝ] G) (D : F →L[ℝ] E)
    (R W : F →L[ℝ] F) (hRW : R.comp W = ContinuousLinearMap.id ℝ F)
    (ρ t scale : ℝ) (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (hscale : 0 < scale) :
    sSup (finiteResponses A B W ρ t scale) ≤
      min (ρ*‖B‖) (ρ*‖B.comp (ContinuousLinearMap.id ℝ E-D.comp A)‖+
        t*‖(B.comp D).comp R‖/scale) := by
  have hne : (finiteResponses A B W ρ t scale).Nonempty :=
    ⟨0, 0, by simpa, by simpa, by simp⟩
  apply csSup_le hne
  rintro _ ⟨x, hx, hn, rfl⟩
  apply le_min
  · exact (B.le_opNorm x).trans (by nlinarith [norm_nonneg B])
  · exact finite_response_pointwise_upper A B D R W hRW ρ t scale hscale hx hn

theorem finite_ambiguity_lower
    (A : E →L[ℝ] F) (B : E →L[ℝ] G) (W : F →L[ℝ] F)
    (ρ t scale : ℝ) (hρ : 0 ≤ ρ) (ht : 0 ≤ t) :
    ρ*‖B.comp (LinearMap.ker A.toLinearMap).subtypeL‖ ≤
      sSup (finiteResponses A B W ρ t scale) := by
  let K := LinearMap.ker A.toLinearMap
  let L := B.comp K.subtypeL
  let S := finiteResponses A B W ρ t scale
  have hz : (0 : ℝ) ∈ S := ⟨0, by simpa, by simpa, by simp⟩
  have hbdd : BddAbove S := by
    refine ⟨ρ*‖B‖, ?_⟩
    rintro _ ⟨x, hx, _, rfl⟩
    exact (B.le_opNorm x).trans (by nlinarith [norm_nonneg B])
  have hn : 0 ≤ sSup S := le_csSup hbdd hz
  rcases hρ.eq_or_lt with heq | hpos
  · calc
      ρ*‖B.comp K.subtypeL‖ = 0 := by rw [← heq, zero_mul]
      _ ≤ sSup S := hn
  · have hL : ‖L‖ ≤ sSup S/ρ := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hn hpos.le)
      intro x hx
      have hx' : ‖(x : E)‖ = 1 := hx
      have hAx : A (x : E) = 0 := x.property
      have hmem : ρ*‖L x‖ ∈ S := by
        refine ⟨ρ • (x : E), ?_, ?_, ?_⟩
        · simp [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hx']
        · simpa [hAx]
        · simp [L, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      have hu := le_csSup hbdd hmem
      apply (le_div_iff₀ hpos).2
      nlinarith
    have hm := (le_div_iff₀ hpos).mp hL
    nlinarith

theorem finite_ambiguity_penrose_bounds
    (A : E →L[ℝ] F) (B : E →L[ℝ] G) (D : F →L[ℝ] E)
    [(LinearMap.ker A.toLinearMap).HasOrthogonalProjection]
    (hADA : A.comp (D.comp A) = A)
    (hsym : ∀ x y, inner (𝕜 := ℝ) (D (A x)) y = inner (𝕜 := ℝ) x (D (A y)))
    (R W : F →L[ℝ] F) (hRW : R.comp W = ContinuousLinearMap.id ℝ F)
    (ρ t scale : ℝ) (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (hscale : 0 < scale) :
    ρ*‖B.comp (ContinuousLinearMap.id ℝ E-D.comp A)‖ ≤
        sSup (finiteResponses A B W ρ t scale) ∧
    sSup (finiteResponses A B W ρ t scale) ≤
      min (ρ*‖B‖) (ρ*‖B.comp (ContinuousLinearMap.id ℝ E-D.comp A)‖+
        t*‖(B.comp D).comp R‖/scale) := by
  have hnorm : ‖B.comp (ContinuousLinearMap.id ℝ E-D.comp A)‖ =
      ‖B.comp (LinearMap.ker A.toLinearMap).subtypeL‖ := by
    have h1 := hidden_diameter A B 1 (by norm_num)
    have h2 := hidden_diameter_penrose A B D hADA hsym 1 (by norm_num)
    rw [h1] at h2
    linarith
  constructor
  · rw [hnorm]
    exact finite_ambiguity_lower A B W ρ t scale hρ ht
  · exact finite_ambiguity_upper A B D R W hRW ρ t scale hρ ht hscale

theorem zero_separation_ambiguity
    (A : E →L[ℝ] F) (B : E →L[ℝ] G) (D : F →L[ℝ] E)
    [(LinearMap.ker A.toLinearMap).HasOrthogonalProjection]
    (hADA : A.comp (D.comp A) = A)
    (hsym : ∀ x y, inner (𝕜 := ℝ) (D (A x)) y = inner (𝕜 := ℝ) x (D (A y)))
    (R W : F →L[ℝ] F) (hRW : R.comp W = ContinuousLinearMap.id ℝ F)
    (ρ scale : ℝ) (hρ : 0 ≤ ρ) (hscale : 0 < scale) :
    sSup (finiteResponses A B W ρ 0 scale) =
      ρ*‖B.comp (ContinuousLinearMap.id ℝ E-D.comp A)‖ := by
  have h := finite_ambiguity_penrose_bounds A B D hADA hsym R W hRW
    ρ 0 scale hρ (by norm_num) hscale
  apply le_antisymm _ h.1
  simpa using h.2.trans (min_le_right _ _)

end
end PRA
