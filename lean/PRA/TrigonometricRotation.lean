import PRA.PauliModel

namespace PRA
section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

noncomputable def trigonometricRotation (a : A) (t : ℝ) : A :=
  Real.cos (t / 2) • (1 : A) + Real.sin (t / 2) • a

theorem trigonometric_rotation_zero (a : A) : trigonometricRotation a 0 = 1 := by
  simp [trigonometricRotation]

theorem trigonometric_rotation_derivative (a : A) (ha : a * a = -1) (t : ℝ) :
    HasDerivAt (trigonometricRotation a) (((1 / 2 : ℝ) • a) * trigonometricRotation a t) t := by
  have hd := (hasDerivAt_id t).div_const 2
  have hc := hd.cos.smul_const (1 : A)
  have hs := hd.sin.smul_const a
  convert hc.add hs using 1
  simp only [trigonometricRotation, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, ha,
    smul_neg, smul_smul, id_eq]
  module

end

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A]

theorem trigonometric_rotation_unitary (a : A) (ha : a * a = -1) (hstar : star a = -a) (t : ℝ) :
    trigonometricRotation a t ∈ unitary A := by
  have hs := Real.sin_sq_add_cos_sq (t / 2)
  rw [unitary.mem_iff]
  constructor
  all_goals
    simp only [trigonometricRotation, star_add, star_smul, star_one, star_trivial, hstar,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ha,
      neg_mul, mul_neg, neg_neg, smul_neg, smul_smul]
    calc
      _ = (Real.sin (t / 2) ^ 2 + Real.cos (t / 2) ^ 2) • (1 : A) := by module
      _ = 1 := by rw [hs, one_smul]

end

open Matrix
open scoped Matrix.L2OpNorm

def indexedPauli (j : Fin 3) : QubitMatrix := ![pauliX, pauliY, pauliZ] j

noncomputable def indexedPauliRotation (j : Fin 3) (t : ℝ) : QubitMatrix :=
  ![rotateX t, rotateY t, rotateZ t] j

theorem indexed_pauli_hermitian (j : Fin 3) : (indexedPauli j).IsHermitian := by
  fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    norm_num [indexedPauli, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]

theorem indexed_pauli_square (j : Fin 3) : indexedPauli j * indexedPauli j = 1 := by
  fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    norm_num [indexedPauli, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem indexed_pauli_skew_square (j : Fin 3) :
    ((-Complex.I) • indexedPauli j) * ((-Complex.I) • indexedPauli j) = -1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, indexed_pauli_square]
  norm_num [Complex.I_sq]

theorem indexed_pauli_skew_star (j : Fin 3) :
    (((-Complex.I) • indexedPauli j) : QubitMatrix)ᴴ = -((-Complex.I) • indexedPauli j) := by
  rw [Matrix.conjTranspose_smul, indexed_pauli_hermitian]
  simp

theorem indexed_pauli_rotation_formula (j : Fin 3) (t : ℝ) :
    indexedPauliRotation j t = trigonometricRotation ((-Complex.I) • indexedPauli j) t := by
  fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [indexedPauliRotation, indexedPauli, trigonometricRotation,
      rotateX, rotateY, rotateZ, pauliX, pauliY, pauliZ, Complex.real_smul] <;> ring

theorem indexed_pauli_rotation_unitary (j : Fin 3) (t : ℝ) :
    indexedPauliRotation j t ∈ unitary QubitMatrix := by
  rw [indexed_pauli_rotation_formula]
  exact trigonometric_rotation_unitary _ (indexed_pauli_skew_square j) (indexed_pauli_skew_star j) t

theorem indexed_pauli_rotation_derivative (j : Fin 3) (t : ℝ) :
    HasDerivAt (indexedPauliRotation j)
      (((1 / 2 : ℝ) • ((-Complex.I) • indexedPauli j)) * indexedPauliRotation j t) t := by
  have he : indexedPauliRotation j = trigonometricRotation ((-Complex.I) • indexedPauli j) :=
    funext (indexed_pauli_rotation_formula j)
  rw [he]
  exact trigonometric_rotation_derivative _ (indexed_pauli_skew_square j) t

theorem indexed_pauli_norm (j : Fin 3) : ‖indexedPauli j‖ = 1 := by
  apply CStarRing.norm_of_mem_unitary
  rw [unitary.mem_iff]
  constructor
  · change (indexedPauli j)ᴴ * indexedPauli j = 1
    rw [indexed_pauli_hermitian, indexed_pauli_square]
  · change indexedPauli j * (indexedPauli j)ᴴ = 1
    rw [indexed_pauli_hermitian, indexed_pauli_square]

end PRA
