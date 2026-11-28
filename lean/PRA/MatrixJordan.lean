import PRA.HermitianTraceNorm

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
namespace PRA

section
variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def matrixPositivePart (X : Matrix n n ℂ) (hX : X.IsHermitian) : Matrix n n ℂ :=
  (hX.eigenvectorUnitary : Matrix n n ℂ)*
    diagonal (fun i => ((max (hX.eigenvalues i) 0 : ℝ) : ℂ))*star (hX.eigenvectorUnitary : Matrix n n ℂ)

noncomputable def matrixNegativePart (X : Matrix n n ℂ) (hX : X.IsHermitian) : Matrix n n ℂ :=
  (hX.eigenvectorUnitary : Matrix n n ℂ)*
    diagonal (fun i => ((max (-hX.eigenvalues i) 0 : ℝ) : ℂ))*star (hX.eigenvectorUnitary : Matrix n n ℂ)

theorem matrix_positive_part_psd (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (matrixPositivePart X hX).PosSemidef := by
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  exact Complex.zero_le_real.2 (le_max_right _ _)

theorem matrix_negative_part_psd (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (matrixNegativePart X hX).PosSemidef := by
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  exact Complex.zero_le_real.2 (le_max_right _ _)

theorem matrix_jordan_difference (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    X = matrixPositivePart X hX-matrixNegativePart X hX := by
  have he (x : ℝ) : max x 0-max (-x) 0 = x := by
    by_cases hx : 0 ≤ x
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (le_of_not_ge hx), max_eq_left (by linarith)]; ring
  conv_lhs => rw [hX.spectral_theorem]
  rw [matrixPositivePart, matrixNegativePart, ← Matrix.sub_mul, ← Matrix.mul_sub,
    Matrix.diagonal_sub]
  congr 2
  apply Matrix.diagonal_eq_diagonal_iff.2
  intro i
  change (hX.eigenvalues i : ℂ) = (max (hX.eigenvalues i) 0 : ℝ)-
    (max (-hX.eigenvalues i) 0 : ℝ)
  exact_mod_cast (he (hX.eigenvalues i)).symm

theorem trace_unitary_conjugate (U : unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    trace ((U : Matrix n n ℂ)*M*star (U : Matrix n n ℂ)) = trace M := by
  rw [Matrix.trace_mul_cycle, unitary.coe_star_mul_self, Matrix.one_mul]

theorem hermitian_trace_spectral (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (trace X).re = ∑ i, hX.eigenvalues i := by
  conv_lhs => rw [hX.spectral_theorem, trace_unitary_conjugate]
  simp [Matrix.trace, Matrix.diag]

theorem positive_matrix_trace_norm (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    matrixTraceNorm X = (trace X).re := by
  rw [hermitian_trace_norm_spectral X hX.1, hermitian_trace_spectral X hX.1]
  exact Finset.sum_congr rfl (fun i _ => abs_of_nonneg (hX.eigenvalues_nonneg i))

theorem matrix_jordan_trace_budget (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (trace (matrixPositivePart X hX)).re+(trace (matrixNegativePart X hX)).re = matrixTraceNorm X := by
  rw [hermitian_trace_norm_spectral X hX]
  simp only [matrixPositivePart, matrixNegativePart, trace_unitary_conjugate,
    Matrix.trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : 0 ≤ hX.eigenvalues i
  · rw [max_eq_left hx, max_eq_right (by linarith), abs_of_nonneg hx]; ring
  · rw [max_eq_right (le_of_not_ge hx), max_eq_left (by linarith), abs_of_neg (lt_of_not_ge hx)]
    ring

end
end PRA
