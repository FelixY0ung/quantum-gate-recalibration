import PRA.BlockOperatorNorm

open Matrix
open scoped Matrix.L2OpNorm
namespace PRA
section
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

noncomputable def sumInjectionLeft : Matrix (m ⊕ n) m ℂ :=
  fun i j => Sum.elim (fun a => (1 : Matrix m m ℂ) a j) (fun _ => 0) i

noncomputable def sumInjectionRight : Matrix (m ⊕ n) n ℂ :=
  fun i j => Sum.elim (fun _ => 0) (fun a => (1 : Matrix n n ℂ) a j) i

omit [Fintype n] [DecidableEq n] in
theorem sum_injection_left_action (x : m → ℂ) :
    (sumInjectionLeft (m := m) (n := n)) *ᵥ x = Sum.elim x (0 : n → ℂ) := by
  ext i
  cases i <;> simp [sumInjectionLeft, Matrix.mulVec, dotProduct, Matrix.one_apply]

omit [Fintype m] [DecidableEq m] in
theorem sum_injection_right_action (x : n → ℂ) :
    (sumInjectionRight (m := m) (n := n)) *ᵥ x = Sum.elim (0 : m → ℂ) x := by
  ext i
  cases i <;> simp [sumInjectionRight, Matrix.mulVec, dotProduct, Matrix.one_apply]

theorem sum_injection_left_norm_le : ‖sumInjectionLeft (m := m) (n := n)‖ ≤ 1 := by
  apply matrix_operator_norm_le_of_action _ 1 (by norm_num)
  intro x
  rw [sum_injection_left_action]
  have hh := euclidean_sum_elim_norm_sq (fun i => x i) (0 : n → ℂ)
  simp only [map_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] at hh
  have hxe : (EuclideanSpace.equiv m ℂ).symm (fun i => x i) = x := rfl
  rw [hxe] at hh
  nlinarith [norm_nonneg ((EuclideanSpace.equiv (m ⊕ n) ℂ).symm (Sum.elim (fun i => x i) 0)),
    norm_nonneg x]

theorem sum_injection_right_norm_le : ‖sumInjectionRight (m := m) (n := n)‖ ≤ 1 := by
  apply matrix_operator_norm_le_of_action _ 1 (by norm_num)
  intro x
  rw [sum_injection_right_action]
  have hh := euclidean_sum_elim_norm_sq (0 : m → ℂ) (fun i => x i)
  simp only [map_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add] at hh
  have hxe : (EuclideanSpace.equiv n ℂ).symm (fun i => x i) = x := rfl
  rw [hxe] at hh
  nlinarith [norm_nonneg ((EuclideanSpace.equiv (m ⊕ n) ℂ).symm (Sum.elim 0 (fun i => x i))),
    norm_nonneg x]

theorem block_upper_right_compression (M : Matrix (m ⊕ n) (m ⊕ n) ℂ) :
    M.toBlocks₁₂ = (sumInjectionLeft (m := m) (n := n))ᴴ * M * sumInjectionRight := by
  ext i j
  simp [sumInjectionLeft, sumInjectionRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_sum_type, Matrix.toBlocks₁₂, Matrix.one_apply]

theorem block_upper_right_norm_le (M : Matrix (m ⊕ n) (m ⊕ n) ℂ) :
    ‖M.toBlocks₁₂‖ ≤ ‖M‖ := by
  rw [block_upper_right_compression]
  have hl : ‖(sumInjectionLeft (m := m) (n := n))ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact sum_injection_left_norm_le
  have hr : ‖sumInjectionRight (m := m) (n := n)‖ ≤ 1 := sum_injection_right_norm_le
  calc
    _ ≤ (‖(sumInjectionLeft (m := m) (n := n))ᴴ‖ * ‖M‖) * ‖sumInjectionRight‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (1 * ‖M‖) * 1 := by gcongr
    _ = _ := by ring

theorem block_lower_left_norm_le (M : Matrix (m ⊕ n) (m ⊕ n) ℂ) :
    ‖M.toBlocks₂₁‖ ≤ ‖M‖ := by
  have hh := block_upper_right_norm_le Mᴴ
  have he : (Mᴴ).toBlocks₁₂ = (M.toBlocks₂₁)ᴴ := rfl
  rw [he, Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose] at hh
  exact hh

end
end PRA
