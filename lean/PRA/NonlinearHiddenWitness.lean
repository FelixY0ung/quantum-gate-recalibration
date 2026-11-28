import PRA.SmoothWitness

open Set Filter Asymptotics
open scoped Topology
namespace PRA

section Attainment
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem finite_dimensional_norm_attainer (L : E →L[ℝ] F) (hL : 0 < ‖L‖) :
    ∃ h : E, ‖h‖ = 1 ∧ ‖L h‖ = ‖L‖ := by
  obtain ⟨h, hh, hmax⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    (show (Metric.closedBall (0 : E) 1).Nonempty from ⟨0, by simp⟩)
    L.continuous.norm.continuousOn
  have hnorm : ‖h‖ ≤ 1 := by simpa using hh
  have hle : ‖L‖ ≤ ‖L h‖ := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
    intro x hx
    exact hmax (by simpa using hx.le)
  have hval : ‖L h‖ = ‖L‖ := le_antisymm (L.unit_le_opNorm h hnorm) hle
  have hb := L.le_opNorm h
  rw [hval] at hb
  refine ⟨h, ?_, hval⟩
  nlinarith

end Attainment

section Curves
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem c2_directional_curve (f : E → F) (h : E) (hf : ContDiffAt ℝ 2 f 0) :
    ContDiffAt ℝ 2 (fun t : ℝ => f (t • h)) 0 := by
  have hline : ContDiffAt ℝ 2 (fun t : ℝ => t • h) 0 :=
    contDiffAt_id.smul contDiffAt_const
  have hf' : ContDiffAt ℝ 2 f ((0 : ℝ) • h) := by simpa using hf
  exact hf'.comp 0 hline

theorem directional_derivative (f : E → F) (B : E →L[ℝ] F) (h : E)
    (hB : HasFDerivAt f B 0) :
    HasDerivAt (fun t : ℝ => f (t • h)) (B h) 0 := by
  have hline : HasDerivAt (fun t : ℝ => t • h) h 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const h
  exact hB.comp_hasDerivAt_of_eq 0 hline (by simp)

end Curves

section Main
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/- The response codomain is an arbitrary real normed space. In the paper it
   is the Choi perturbation space with its Frobenius norm, or its isometric
   coordinate realization. No purity or complete positivity is used here. -/
theorem nonlinear_hidden_witness
    (A : E →L[ℝ] F) (B : E →L[ℝ] G) (D : F →L[ℝ] E)
    (hADA : A.comp (D.comp A) = A)
    (hsym : ∀ x y, inner (𝕜 := ℝ) (D (A x)) y = inner (𝕜 := ℝ) x (D (A y)))
    (y : E → F) (J : E → G)
    (hy : ContDiffAt ℝ 2 y 0) (hJ : ContDiffAt ℝ 2 J 0)
    (hDy : HasFDerivAt y A 0) (hDJ : HasFDerivAt J B 0)
    (hχ : 0 < ‖B.comp (ContinuousLinearMap.id ℝ E-D.comp A)‖) :
    ∃ h : E, A h = 0 ∧ ‖h‖ = 1 ∧
      ‖B h‖ = ‖B.comp (ContinuousLinearMap.id ℝ E-D.comp A)‖ ∧
      (fun t : ℝ => y (t • h)-y 0) =O[𝓝 0] (fun t => t^2) ∧
      (fun t : ℝ => (1/2 : ℝ)*‖J (t • h)-J 0‖^2-
        (1/2 : ℝ)*‖B.comp (ContinuousLinearMap.id ℝ E-D.comp A)‖^2*t^2)
          =O[𝓝 0] (fun t => |t|^3) := by
  let K := LinearMap.ker A.toLinearMap
  let L := B.comp K.subtypeL
  have hnorm : ‖L‖ = ‖B.comp (ContinuousLinearMap.id ℝ E-D.comp A)‖ := by
    have h1 := hidden_diameter A B 1 (by norm_num)
    have h2 := hidden_diameter_penrose A B D hADA hsym 1 (by norm_num)
    rw [h1] at h2
    linarith
  obtain ⟨h, hunit, hvalue⟩ := finite_dimensional_norm_attainer L (by rwa [hnorm])
  have hAh : A (h : E) = 0 := h.property
  have hBh : ‖B (h : E)‖ = ‖B.comp (ContinuousLinearMap.id ℝ E-D.comp A)‖ :=
    hvalue.trans hnorm
  refine ⟨h, hAh, hunit, hBh, ?_, ?_⟩
  · have hd := directional_derivative y A (h : E) hDy
    rw [hAh] at hd
    simpa using local_c2_zero_derivative (fun t : ℝ => y (t • (h : E)))
      (c2_directional_curve y h hy) hd
  · have ht := local_c2_squared_norm_remainder (fun t : ℝ => J (t • (h : E)))
      (B h) (c2_directional_curve J h hJ) (directional_derivative J B h hDJ)
    have hc := ht.const_mul_left (1/2 : ℝ)
    convert hc using 1
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, hBh, zero_smul]
    ring

end Main
end PRA
