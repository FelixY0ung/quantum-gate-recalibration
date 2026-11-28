import PRA.BlockCompression

open Matrix
open scoped Matrix.L2OpNorm
namespace PRA
section
variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def hermitianDilation (X : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks 0 X Xᴴ 0

omit [Fintype n] [DecidableEq n] in
theorem hermitian_dilation_isHermitian (X : Matrix n n ℂ) :
    (hermitianDilation X).IsHermitian := by
  exact Matrix.IsHermitian.fromBlocks (by simp) rfl (by simp)

omit [DecidableEq n] in
theorem hermitian_dilation_square (X : Matrix n n ℂ) :
    (hermitianDilation X)ᴴ * hermitianDilation X =
      Matrix.fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X) := by
  simp [hermitianDilation, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]

theorem hermitian_dilation_operator_norm (X : Matrix n n ℂ) :
    ‖hermitianDilation X‖ = ‖X‖ := by
  apply le_antisymm
  · have hleft : ‖X * Xᴴ‖ ≤ ‖X‖ * ‖X‖ := by
      simpa only [Matrix.l2_opNorm_conjTranspose] using Matrix.l2_opNorm_mul X Xᴴ
    have hright : ‖Xᴴ * X‖ ≤ ‖X‖ * ‖X‖ := by
      simpa only [Matrix.l2_opNorm_conjTranspose] using Matrix.l2_opNorm_mul Xᴴ X
    have hb := block_diagonal_operator_norm_le (X * Xᴴ) (Xᴴ * X) (‖X‖ * ‖X‖)
      (mul_self_nonneg ‖X‖) hleft hright
    have hs := Matrix.l2_opNorm_conjTranspose_mul_self (hermitianDilation X)
    rw [hermitian_dilation_square] at hs
    nlinarith only [hb, hs, norm_nonneg X, norm_nonneg (hermitianDilation X)]
  · simpa only [hermitianDilation, Matrix.toBlocks_fromBlocks₁₂] using
      block_upper_right_norm_le (hermitianDilation X)

end

theorem matrix_trace_fromBlocks {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ) :
    trace (Matrix.fromBlocks A B C D) = trace A + trace D := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

theorem hermitian_dilation_trace_mul {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (M : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    trace (hermitianDilation X * M) = trace (X * M.toBlocks₂₁) + trace (Xᴴ * M.toBlocks₁₂) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  simp only [hermitianDilation, Matrix.fromBlocks_multiply, Matrix.zero_mul, zero_add, add_zero,
    matrix_trace_fromBlocks]

end PRA
