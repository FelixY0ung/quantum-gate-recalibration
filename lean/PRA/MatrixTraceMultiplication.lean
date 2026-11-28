import PRA.HamiltonianDirections

open Matrix
open scoped Matrix.L2OpNorm
namespace PRA
section
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem matrix_trace_norm_mul_left (A X : Matrix n n ℂ) :
    matrixTraceNorm (A * X) ≤ ‖A‖ * matrixTraceNorm X := by
  change ‖matrixTracePair (A * X)‖ ≤ ‖A‖ * ‖matrixTracePair X‖
  apply ContinuousLinearMap.opNorm_le_bound (matrixTracePair (A * X))
    (mul_nonneg (norm_nonneg A) (norm_nonneg (matrixTracePair X)))
  intro M
  change |(trace (A * X * M)).re| ≤ (‖A‖ * matrixTraceNorm X) * ‖M‖
  rw [Matrix.mul_assoc, ← Matrix.trace_mul_cycle' X M A]
  have hh := (matrixTracePair X).le_opNorm (M * A)
  change |(trace (X * (M * A))).re| ≤ matrixTraceNorm X * ‖M * A‖ at hh
  calc
    _ ≤ matrixTraceNorm X * ‖M * A‖ := hh
    _ ≤ matrixTraceNorm X * (‖M‖ * ‖A‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le M A) (matrix_trace_norm_nonneg X)
    _ = _ := by ring

theorem matrix_trace_norm_mul_right (X A : Matrix n n ℂ) :
    matrixTraceNorm (X * A) ≤ ‖A‖ * matrixTraceNorm X := by
  change ‖matrixTracePair (X * A)‖ ≤ ‖A‖ * ‖matrixTracePair X‖
  apply ContinuousLinearMap.opNorm_le_bound (matrixTracePair (X * A))
    (mul_nonneg (norm_nonneg A) (norm_nonneg (matrixTracePair X)))
  intro M
  change |(trace (X * A * M)).re| ≤ (‖A‖ * matrixTraceNorm X) * ‖M‖
  rw [Matrix.mul_assoc]
  have hh := (matrixTracePair X).le_opNorm (A * M)
  change |(trace (X * (A * M))).re| ≤ matrixTraceNorm X * ‖A * M‖ at hh
  calc
    _ ≤ matrixTraceNorm X * ‖A * M‖ := hh
    _ ≤ matrixTraceNorm X * (‖A‖ * ‖M‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le A M) (matrix_trace_norm_nonneg X)
    _ = _ := by ring

theorem matrix_trace_norm_sub (X Y : Matrix n n ℂ) :
    matrixTraceNorm (X - Y) ≤ matrixTraceNorm X + matrixTraceNorm Y := by
  have he : matrixTracePair (X - Y) = matrixTracePair X - matrixTracePair Y :=
    (matrixTracePairLinear (n := n)).map_sub X Y
  unfold matrixTraceNorm
  rw [he]
  exact norm_sub_le (matrixTracePair X) (matrixTracePair Y)

theorem matrix_trace_norm_complex_smul_bound (c : ℂ) (X : Matrix n n ℂ) :
    matrixTraceNorm (c • X) ≤ ‖c‖ * matrixTraceNorm X := by
  change ‖matrixTracePair (c • X)‖ ≤ ‖c‖ * ‖matrixTracePair X‖
  apply ContinuousLinearMap.opNorm_le_bound (matrixTracePair (c • X))
    (mul_nonneg (norm_nonneg c) (norm_nonneg (matrixTracePair X)))
  intro M
  have he : matrixTracePair (c • X) M = matrixTracePair X (c • M) := by
    simp only [matrix_trace_pair_apply, Matrix.smul_mul, Matrix.mul_smul]
  rw [he]
  have hh := (matrixTracePair X).le_opNorm (c • M)
  simpa only [norm_smul, mul_left_comm, mul_assoc] using hh

theorem hamiltonian_direction_trace_norm_bound (H X : Matrix n n ℂ) :
    matrixTraceNorm (hamiltonianDirection H X) ≤ 2 * ‖H‖ * matrixTraceNorm X := by
  calc
    _ ≤ ‖(-Complex.I : ℂ)‖ * matrixTraceNorm (H * X - X * H) :=
      matrix_trace_norm_complex_smul_bound _ _
    _ = matrixTraceNorm (H * X - X * H) := by simp
    _ ≤ matrixTraceNorm (H * X) + matrixTraceNorm (X * H) := matrix_trace_norm_sub _ _
    _ ≤ ‖H‖ * matrixTraceNorm X + ‖H‖ * matrixTraceNorm X :=
      add_le_add (matrix_trace_norm_mul_left H X) (matrix_trace_norm_mul_right X H)
    _ = _ := by ring

theorem matrix_trace_pair_conjTranspose (X M : Matrix n n ℂ) :
    matrixTracePair Xᴴ M = matrixTracePair X Mᴴ := by
  change (trace (Xᴴ * M)).re = (trace (X * Mᴴ)).re
  have he : Xᴴ * M = (Mᴴ * X)ᴴ := by simp
  rw [he, Matrix.trace_conjTranspose]
  change (trace (Mᴴ * X)).re = (trace (X * Mᴴ)).re
  rw [Matrix.trace_mul_comm]

theorem matrix_trace_norm_conjTranspose_le (X : Matrix n n ℂ) :
    matrixTraceNorm Xᴴ ≤ matrixTraceNorm X := by
  apply ContinuousLinearMap.opNorm_le_bound (matrixTracePair Xᴴ)
    (matrix_trace_norm_nonneg X)
  intro M
  rw [matrix_trace_pair_conjTranspose]
  have hh := (matrixTracePair X).le_opNorm Mᴴ
  simpa only [Matrix.l2_opNorm_conjTranspose] using hh

theorem matrix_trace_norm_conjTranspose (X : Matrix n n ℂ) :
    matrixTraceNorm Xᴴ = matrixTraceNorm X := by
  apply le_antisymm (matrix_trace_norm_conjTranspose_le X)
  simpa only [Matrix.conjTranspose_conjTranspose] using matrix_trace_norm_conjTranspose_le Xᴴ

end
end PRA
