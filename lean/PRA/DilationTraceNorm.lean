import PRA.HermitianDilation

open Matrix
open scoped Matrix.L2OpNorm
namespace PRA
section
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem hermitian_dilation_trace_norm_upper (X : Matrix n n ℂ) :
    matrixTraceNorm (hermitianDilation X) ≤ 2 * matrixTraceNorm X := by
  apply ContinuousLinearMap.opNorm_le_bound (matrixTracePair (hermitianDilation X))
    (mul_nonneg (by norm_num) (matrix_trace_norm_nonneg X))
  intro M
  change |(trace (hermitianDilation X * M)).re| ≤ (2 * matrixTraceNorm X) * ‖M‖
  rw [hermitian_dilation_trace_mul, Complex.add_re]
  have hl := (matrixTracePair X).le_opNorm M.toBlocks₂₁
  have hr := (matrixTracePair Xᴴ).le_opNorm M.toBlocks₁₂
  change |(trace (X * M.toBlocks₂₁)).re| ≤ matrixTraceNorm X * ‖M.toBlocks₂₁‖ at hl
  change |(trace (Xᴴ * M.toBlocks₁₂)).re| ≤ matrixTraceNorm Xᴴ * ‖M.toBlocks₁₂‖ at hr
  rw [matrix_trace_norm_conjTranspose] at hr
  calc
    _ ≤ |(trace (X * M.toBlocks₂₁)).re| + |(trace (Xᴴ * M.toBlocks₁₂)).re| := abs_add_le _ _
    _ ≤ matrixTraceNorm X * ‖M.toBlocks₂₁‖ + matrixTraceNorm X * ‖M.toBlocks₁₂‖ :=
      add_le_add hl hr
    _ ≤ matrixTraceNorm X * ‖M‖ + matrixTraceNorm X * ‖M‖ := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (block_lower_left_norm_le M) (matrix_trace_norm_nonneg X))
        (mul_le_mul_of_nonneg_left (block_upper_right_norm_le M) (matrix_trace_norm_nonneg X))
    _ = _ := by ring

theorem hermitian_dilation_trace_pair (X M : Matrix n n ℂ) :
    matrixTracePair (hermitianDilation X) (hermitianDilation Mᴴ) = 2 * matrixTracePair X M := by
  rw [matrix_trace_pair_apply, hermitian_dilation_trace_mul, Complex.add_re]
  simp only [hermitianDilation, Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.conjTranspose_conjTranspose]
  change matrixTracePair X M + matrixTracePair Xᴴ Mᴴ = 2 * matrixTracePair X M
  rw [matrix_trace_pair_conjTranspose, Matrix.conjTranspose_conjTranspose]
  ring

theorem hermitian_dilation_trace_norm_lower (X : Matrix n n ℂ) :
    2 * matrixTraceNorm X ≤ matrixTraceNorm (hermitianDilation X) := by
  have hb : matrixTraceNorm X ≤ matrixTraceNorm (hermitianDilation X) / 2 := by
    apply ContinuousLinearMap.opNorm_le_bound (matrixTracePair X)
      (div_nonneg (matrix_trace_norm_nonneg _) (by norm_num))
    intro M
    have hh := (matrixTracePair (hermitianDilation X)).le_opNorm (hermitianDilation Mᴴ)
    rw [hermitian_dilation_trace_pair, hermitian_dilation_operator_norm,
      Matrix.l2_opNorm_conjTranspose] at hh
    change |2 * matrixTracePair X M| ≤ matrixTraceNorm (hermitianDilation X) * ‖M‖ at hh
    rw [abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at hh
    change |matrixTracePair X M| ≤ (matrixTraceNorm (hermitianDilation X) / 2) * ‖M‖
    nlinarith only [hh]
  linarith

theorem hermitian_dilation_trace_norm (X : Matrix n n ℂ) :
    matrixTraceNorm (hermitianDilation X) = 2 * matrixTraceNorm X :=
  le_antisymm (hermitian_dilation_trace_norm_upper X) (hermitian_dilation_trace_norm_lower X)

end
end PRA
