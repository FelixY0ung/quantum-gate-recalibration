import PRA.NonlinearHiddenWitness

namespace PRA
section
variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/- An orthonormal coordinate map on the Choi perturbation subspace is a
   linear isometry. These results transfer the norm-space witness to those
   coordinates without changing the hidden gain. The ambient channel is
   represented by its difference from J0, which lies in that subspace. -/
theorem isometric_response_operator_norm (e : G →ₗᵢ[ℝ] H) (B : E →L[ℝ] G) :
    ‖e.toContinuousLinearMap.comp B‖ = ‖B‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B)
    intro x
    simpa using B.le_opNorm x
  · apply B.opNorm_le_bound (norm_nonneg _)
    intro x
    simpa using (e.toContinuousLinearMap.comp B).le_opNorm x

theorem hidden_gain_coordinate_invariance (e : G →ₗᵢ[ℝ] H)
    (B : E →L[ℝ] G) (P : E →L[ℝ] E) :
    ‖(e.toContinuousLinearMap.comp B).comp P‖ = ‖B.comp P‖ := by
  rw [ContinuousLinearMap.comp_assoc]
  exact isometric_response_operator_norm e (B.comp P)

omit [NormedSpace ℝ E] in
theorem response_difference_coordinate_norm (e : G →ₗᵢ[ℝ] H) (J : E → G) (x : E) :
    ‖e (J x-J 0)‖ = ‖J x-J 0‖ := e.norm_map _

theorem response_coordinate_derivative (e : G →ₗᵢ[ℝ] H) (J : E → G) (B : E →L[ℝ] G)
    (hB : HasFDerivAt J B 0) :
    HasFDerivAt (fun x => e (J x-J 0)) (e.toContinuousLinearMap.comp B) 0 := by
  exact e.toContinuousLinearMap.hasFDerivAt.comp 0 (hB.sub_const (J 0))

end

section Basis
variable {G ι : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [Fintype ι]

theorem orthonormal_basis_coordinate_norm (b : OrthonormalBasis ι ℝ G) (z : G) :
    ‖b.repr z‖ = ‖z‖ := b.repr.norm_map z

end Basis
end PRA
