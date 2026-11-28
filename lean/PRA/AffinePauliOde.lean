import PRA.PauliChannelBridge

open Matrix
open scoped Matrix.L2OpNorm
namespace PRA

theorem affine_pauli_rotation_ode (j : Fin 3) (theta h t : ℝ) :
    HasDerivAt (fun r => indexedPauliRotation j (theta + r * h))
      (((-Complex.I) • ((h / 2) • indexedPauli j)) * indexedPauliRotation j (theta + t * h)) t := by
  have hl : HasDerivAt (fun r : ℝ => theta + r * h) h t := by
    simpa using ((hasDerivAt_id t).mul_const h).const_add theta
  have hr : HasDerivAt (fun r => indexedPauliRotation j (theta + r * h))
      (h • (((1 / 2 : ℝ) • ((-Complex.I) • indexedPauli j)) * indexedPauliRotation j (theta + t * h))) t :=
    HasDerivAt.scomp (𝕜 := ℝ) (𝕜' := ℝ) (F := QubitMatrix) t
      (g₁ := indexedPauliRotation j) (h := fun r => theta + r * h)
      (indexed_pauli_rotation_derivative j (theta + t * h)) hl
  have he : (-Complex.I) • ((h / 2) • indexedPauli j) =
      h • ((1 / 2 : ℝ) • ((-Complex.I) • indexedPauli j)) := by
    rw [smul_comm (-Complex.I) (h / 2) (indexedPauli j)]
    module
  rw [he, smul_mul_assoc]
  exact hr

theorem affine_pauli_channel_ode (j : Fin 3) (theta h t : ℝ) :
    HasDerivAt (fun r => indexedPauliChannel j (theta + r * h))
      ((hamiltonianDirection ((h / 2) • indexedPauli j)).toContinuousLinearMap *
        indexedPauliChannel j (theta + t * h)) t := by
  have hH : ((h / 2) • indexedPauli j).IsHermitian := by
    change ((h / 2) • indexedPauli j)ᴴ = (h / 2) • indexedPauli j
    rw [Matrix.conjTranspose_smul, indexed_pauli_hermitian, star_trivial]
  have ha : (((-Complex.I) • ((h / 2) • indexedPauli j)) : QubitMatrix)ᴴ =
      -((-Complex.I) • ((h / 2) • indexedPauli j)) := by
    rw [Matrix.conjTranspose_smul, hH]
    simp
  have hd := unitary_conjugation_linear_ode (fun r => indexedPauliRotation j (theta + r * h))
    ((-Complex.I) • ((h / 2) • indexedPauli j)) ha t (affine_pauli_rotation_ode j theta h t)
  rw [hamiltonian_conjugation_generator] at hd
  exact hd

end PRA
