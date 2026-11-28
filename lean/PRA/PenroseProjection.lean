import PRA.Geometry

namespace PRA
section
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/- Two of the defining Moore--Penrose properties suffice here: A A† A=A,
   and A† A is self-adjoint. No existence or numerical implementation of the
   Moore--Penrose inverse is being taken as a new result. -/
theorem penrose_kernel_projection
    (A : E →L[ℝ] F) (D : F →L[ℝ] E)
    [(LinearMap.ker A.toLinearMap).HasOrthogonalProjection]
    (hADA : A.comp (D.comp A) = A)
    (hsym : ∀ x y, inner (𝕜 := ℝ) (D (A x)) y = inner (𝕜 := ℝ) x (D (A y)))
    (x : E) :
    x-D (A x) = ((LinearMap.ker A.toLinearMap).orthogonalProjection x : E) := by
  let K := LinearMap.ker A.toLinearMap
  symm
  apply K.eq_orthogonalProjection_of_mem_of_inner_eq_zero
  · change A (x-D (A x)) = 0
    have h := congrArg (fun T : E →L[ℝ] F => T x) hADA
    simpa [map_sub] using sub_eq_zero.mpr h.symm
  · intro y hy
    have hAy : A y = 0 := hy
    have heq : x-(x-D (A x)) = D (A x) := by abel
    rw [heq, hsym, hAy, map_zero, inner_zero_right]

theorem hidden_diameter_penrose
    (A : E →L[ℝ] F) (B : E →L[ℝ] G) (D : F →L[ℝ] E)
    [(LinearMap.ker A.toLinearMap).HasOrthogonalProjection]
    (hADA : A.comp (D.comp A) = A)
    (hsym : ∀ x y, inner (𝕜 := ℝ) (D (A x)) y = inner (𝕜 := ℝ) x (D (A y)))
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    sSup (equalDiagnosticResponses A B ρ) =
      2*ρ*‖B.comp (ContinuousLinearMap.id ℝ E-D.comp A)‖ := by
  rw [hidden_diameter A B ρ hρ]
  let K := LinearMap.ker A.toLinearMap
  have heq : B.comp (ContinuousLinearMap.id ℝ E-D.comp A) =
      (B.comp K.subtypeL).comp K.orthogonalProjection := by
    ext x
    change B (x-D (A x)) = B (K.orthogonalProjection x)
    rw [penrose_kernel_projection A D hADA hsym x]
  rw [heq, projection_composition_norm]

end
end PRA
