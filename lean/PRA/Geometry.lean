import PRA.ScalarBounds

open Set
namespace PRA

section Normed
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def equalDiagnosticResponses (A : E →L[ℝ] F) (B : E →L[ℝ] G) (ρ : ℝ) : Set ℝ :=
  {v | ∃ x y : E, A x = A y ∧ ‖x‖ ≤ ρ ∧ ‖y‖ ≤ ρ ∧ v = ‖B (x-y)‖}

theorem kernel_response_upper (A : E →L[ℝ] F) (B : E →L[ℝ] G)
    (ρ : ℝ) {x y : E} (hA : A x = A y) (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) :
    ‖B (x-y)‖ ≤ 2*ρ*‖B.comp (LinearMap.ker A.toLinearMap).subtypeL‖ := by
  let K := LinearMap.ker A.toLinearMap
  have hxy : x-y ∈ K := by simp [K, LinearMap.mem_ker, map_sub, hA]
  have h := (B.comp K.subtypeL).le_opNorm (⟨x-y, hxy⟩ : K)
  have hn : ‖x-y‖ ≤ 2*ρ := (norm_sub_le x y).trans (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hn (norm_nonneg (B.comp K.subtypeL))
  change ‖B (x-y)‖ ≤ ‖B.comp K.subtypeL‖ * ‖x-y‖ at h
  calc
    ‖B (x-y)‖ ≤ ‖B.comp K.subtypeL‖ * ‖x-y‖ := h
    _ ≤ ‖B.comp K.subtypeL‖*(2*ρ) := hmul
    _ = 2*ρ*‖B.comp K.subtypeL‖ := by ring

/- Exact maximum hidden diameter, expressed using the restriction of B to
   ker A. This is equivalent to ||BP₀|| when P₀ is its orthogonal projection. -/
theorem hidden_diameter (A : E →L[ℝ] F) (B : E →L[ℝ] G) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    sSup (equalDiagnosticResponses A B ρ) =
      2*ρ*‖B.comp (LinearMap.ker A.toLinearMap).subtypeL‖ := by
  let K := LinearMap.ker A.toLinearMap
  let L := B.comp K.subtypeL
  let S := equalDiagnosticResponses A B ρ
  have hz : (0 : ℝ) ∈ S := ⟨0, 0, by simp, by simpa, by simpa, by simp⟩
  have hbound : ∀ v ∈ S, v ≤ 2*ρ*‖L‖ := by
    rintro v ⟨x, y, hA, hx, hy, rfl⟩
    exact kernel_response_upper A B ρ hA hx hy
  have hbdd : BddAbove S := ⟨2*ρ*‖L‖, hbound⟩
  have hnonneg : 0 ≤ sSup S := le_csSup hbdd hz
  apply le_antisymm (csSup_le ⟨0, hz⟩ hbound)
  rcases hρ.eq_or_lt with hzero | hpos
  · simp [← hzero, hnonneg]
  · have hn : ‖L‖ ≤ sSup S/(2*ρ) := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hnonneg (by positivity))
      intro x hx
      have hx' : ‖(x : E)‖ = 1 := hx
      have hmem : 2*ρ*‖L x‖ ∈ S := by
        refine ⟨ρ • (x : E), -(ρ • (x : E)), ?_, ?_, ?_, ?_⟩
        · have hAx : A (x : E) = 0 := x.property
          simp [hAx]
        · simp [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hx']
        · simp [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hx']
        · have heq : ρ • (x : E) - -(ρ • (x : E)) = (2*ρ) • (x : E) := by module
          rw [heq, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2*ρ)]
          rfl
      have hle := le_csSup hbdd hmem
      apply (le_div_iff₀ (by positivity : 0 < 2*ρ)).2
      nlinarith
    have hm := (le_div_iff₀ (by positivity : 0 < 2*ρ)).mp hn
    nlinarith

theorem restricted_min_gain_le (K : E →L[ℝ] F) (ζ : E) :
    sInf {v : ℝ | ∃ u : E, ‖u‖ = 1 ∧ v = ‖K u‖} * ‖ζ‖ ≤ ‖K ζ‖ := by
  by_cases hz : ζ = 0
  · simp [hz]
  · have hnorm : 0 < ‖ζ‖ := norm_pos_iff.mpr hz
    let u := ‖ζ‖⁻¹ • ζ
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, hnorm.ne']
    have hb : BddBelow {v : ℝ | ∃ u : E, ‖u‖ = 1 ∧ v = ‖K u‖} := by
      refine ⟨0, ?_⟩
      rintro _ ⟨x, _, rfl⟩
      exact norm_nonneg _
    have h := csInf_le hb (show ‖K u‖ ∈ {v : ℝ | ∃ u : E, ‖u‖ = 1 ∧ v = ‖K u‖} from ⟨u, hu, rfl⟩)
    have heq : ‖K u‖ = ‖K ζ‖/‖ζ‖ := by simp [u, norm_smul, div_eq_inv_mul]
    rw [heq] at h
    exact (le_div_iff₀ hnorm).mp h

theorem restricted_diagnostic_bound (K : E →L[ℝ] F) (ζ : E) (y ν rem : F)
    (ε L r σ : ℝ) (hL : 0 ≤ L) (hr : ‖ζ‖ ≤ r) (hgap : 0 < σ-L*r/2)
    (hgain : σ*‖ζ‖ ≤ ‖K ζ‖) (hmodel : y = K ζ+ν+rem)
    (hν : ‖ν‖ ≤ ε) (hrem : ‖rem‖ ≤ L*‖ζ‖^2/2) :
    ‖ζ‖ ≤ (‖y‖+ε)/(σ-L*r/2) := by
  have heq : K ζ = y-ν-rem := by rw [hmodel]; abel
  have hnorm : ‖K ζ‖ ≤ ‖y‖+ε+L*‖ζ‖^2/2 := by
    rw [heq]
    exact (norm_sub_le (y-ν) rem).trans
      (add_le_add ((norm_sub_le y ν).trans (add_le_add_left hν _)) hrem)
  exact restricted_scalar_bound ‖ζ‖ ‖y‖ ε L r σ (norm_nonneg _) hL hr hgap (hgain.trans hnorm)

end Normed

section Hilbert
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem projection_composition_norm (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (L : K →L[ℝ] F) : ‖L.comp K.orthogonalProjection‖ = ‖L‖ := by
  apply le_antisymm
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left K.orthogonalProjection_norm_le (norm_nonneg L)).trans_eq (mul_one _))
  · apply L.opNorm_le_bound (norm_nonneg _)
    intro x
    have h := (L.comp K.orthogonalProjection).le_opNorm (x : E)
    simpa using h

theorem orthogonal_control_floor (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (response : E) (control : K) :
    ‖response-(control : E)‖^2 =
      ‖response-(K.orthogonalProjection response : E)‖^2+
      ‖(K.orthogonalProjection response : E)-control‖^2 := by
  have ho : inner (𝕜 := ℝ) (response-(K.orthogonalProjection response : E))
      ((K.orthogonalProjection response : E)-control) = 0 :=
    K.orthogonalProjection_inner_eq_zero response _
      (K.sub_mem (K.orthogonalProjection response).property control.property)
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (response-(K.orthogonalProjection response : E))
    ((K.orthogonalProjection response : E)-control) ho
  simpa [pow_two] using hp

theorem orthogonal_control_floor_le (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (response : E) (control : K) :
    ‖response-(K.orthogonalProjection response : E)‖^2 ≤ ‖response-(control : E)‖^2 := by
  rw [orthogonal_control_floor K response control]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Hilbert
end PRA
