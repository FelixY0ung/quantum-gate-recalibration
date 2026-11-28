import PRA.MatrixTraceDual

open Matrix
open scoped Matrix.L2OpNorm
namespace PRA

section
variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def realSignChoice (x : ℝ) : ℝ := if x < 0 then -1 else 1

theorem real_sign_choice_square (x : ℝ) : realSignChoice x*realSignChoice x = 1 := by
  by_cases hx : x < 0 <;> simp [realSignChoice, hx]

theorem real_sign_choice_product (x : ℝ) : x*realSignChoice x = |x| := by
  by_cases hx : x < 0
  · simp [realSignChoice, hx, abs_of_neg hx]
  · simp [realSignChoice, hx, abs_of_nonneg (le_of_not_gt hx)]

noncomputable def diagonalSignUnitary (v : n → ℝ) : unitaryGroup n ℂ :=
  ⟨diagonal (fun i => (realSignChoice (v i) : ℂ)), by
    apply Matrix.mem_unitaryGroup_iff.2
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.mul_apply, Pi.star_apply,
        Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast real_sign_choice_square (v i)
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]⟩

noncomputable def hermitianSignUnitary (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    unitaryGroup n ℂ := hX.eigenvectorUnitary*diagonalSignUnitary hX.eigenvalues*star hX.eigenvectorUnitary

theorem hermitian_sign_pair (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (trace (X*(hermitianSignUnitary X hX : Matrix n n ℂ))).re =
      ∑ i, |hX.eigenvalues i| := by
  rw [hermitian_trace_pair_spectral X _ hX]
  have hdiag : (star (hX.eigenvectorUnitary : Matrix n n ℂ))*
      (hermitianSignUnitary X hX : Matrix n n ℂ)*(hX.eigenvectorUnitary : Matrix n n ℂ) =
      diagonal (fun i => (realSignChoice (hX.eigenvalues i) : ℂ)) := by
    simp [hermitianSignUnitary, diagonalSignUnitary, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, unitary.coe_star_mul_self, Matrix.one_mul]
  rw [hdiag]
  apply Finset.sum_congr rfl
  intro i _
  simpa using real_sign_choice_product (hX.eigenvalues i)

theorem hermitian_trace_norm_spectral (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    matrixTraceNorm X = ∑ i, |hX.eigenvalues i| := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg (fun i _ => abs_nonneg _))
    intro M
    exact hermitian_trace_pair_bound X M hX
  · by_cases hn : Nonempty n
    · letI := hn
      have hh := (matrixTracePair X).le_opNorm (hermitianSignUnitary X hX)
      rw [matrix_trace_pair_apply, hermitian_sign_pair, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg _)),
        CStarRing.norm_coe_unitary, mul_one] at hh
      exact hh
    · haveI : IsEmpty n := not_nonempty_iff.mp hn
      simp [matrixTraceNorm, matrixTracePair, Matrix.trace]

theorem matrix_trace_norm_triangle (X Y : Matrix n n ℂ) :
    matrixTraceNorm (X+Y) ≤ matrixTraceNorm X+matrixTraceNorm Y := by
  have hh : matrixTracePair (X+Y) = matrixTracePair X+matrixTracePair Y := by
    ext M
    simp [Matrix.add_mul]
  simpa only [matrixTraceNorm, hh] using norm_add_le (matrixTracePair X) (matrixTracePair Y)

theorem matrix_trace_norm_nonneg (X : Matrix n n ℂ) : 0 ≤ matrixTraceNorm X := by
  change 0 ≤ ‖matrixTracePair X‖
  exact norm_nonneg (matrixTracePair X)

theorem matrix_trace_norm_neg (X : Matrix n n ℂ) : matrixTraceNorm (-X) = matrixTraceNorm X := by
  have hh : matrixTracePair (-X) = -matrixTracePair X := by
    ext M
    simp
  change ‖matrixTracePair (-X)‖ = ‖matrixTracePair X‖
  rw [hh]
  exact norm_neg (matrixTracePair X)

end
end PRA
