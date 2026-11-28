import PRA.MatrixHilbert

open Matrix
namespace PRA

theorem pure_matrix_frobenius_norm_one {n : Type*} [Fintype n]
    (T : Matrix n n ℂ) (hT : T.IsHermitian) (hTsq : trace (T*T) = 1) :
    matrixFrobeniusNorm T = 1 := by
  have hsq := hermitian_frobenius_square T hT
  rw [hTsq] at hsq
  norm_num only [Complex.one_re] at hsq
  nlinarith [show 0 ≤ matrixFrobeniusNorm T from norm_nonneg _]

theorem centered_choi_trace_bound {n : Type*} [Fintype n] [Nonempty n]
    (T X : Matrix n n ℂ) (hT : T.IsHermitian)
    (hTsq : trace (T*T) = 1) (hTtrace : trace T = 1) (hXtrace : trace X = 0) :
    |(trace (T*X)).re| ≤ Real.sqrt (1-1/(Fintype.card n : ℝ))*matrixFrobeniusNorm X := by
  classical
  let H : Matrix n n ℂ := (1/(Fintype.card n : ℝ)) • (1 : Matrix n n ℂ)
  have hN : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hH : H.IsHermitian := by
    simp [H, Matrix.IsHermitian]
  have hsize : ‖matrixHilbertEquiv n n H‖^2 = 1/(Fintype.card n : ℝ) := by
    change matrixFrobeniusNorm H^2 = _
    rw [hermitian_frobenius_square H hH]
    simp [H, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.real_smul]
  have hpair : inner (𝕜 := ℝ) (matrixHilbertEquiv n n T) (matrixHilbertEquiv n n H) =
      1/(Fintype.card n : ℝ) := by
    rw [matrix_hilbert_inner, hT]
    simp [H, Matrix.mul_smul, hTtrace, Complex.real_smul]
  have hzero : inner (𝕜 := ℝ) (matrixHilbertEquiv n n H) (matrixHilbertEquiv n n X) = 0 := by
    rw [matrix_hilbert_inner, hH]
    simp [H, Matrix.smul_mul, hXtrace]
  have h := centered_target_bound (matrixHilbertEquiv n n T) (matrixHilbertEquiv n n H)
    (matrixHilbertEquiv n n X) (1/(Fintype.card n : ℝ))
    (pure_matrix_frobenius_norm_one T hT hTsq) hsize hpair hzero
  rwa [matrix_hilbert_inner, hT] at h

theorem centered_choi_loss_difference {n : Type*} [Fintype n] [Nonempty n]
    (T J0 J1 : Matrix n n ℂ) (hT : T.IsHermitian)
    (hTsq : trace (T*T) = 1) (hTtrace : trace T = 1) (htrace : trace J1 = trace J0) :
    |(1-(trace (T*J1)).re)-(1-(trace (T*J0)).re)| ≤
      Real.sqrt (1-1/(Fintype.card n : ℝ))*matrixFrobeniusNorm (J1-J0) := by
  have ht : trace (J1-J0) = 0 := by simp [htrace]
  have h := centered_choi_trace_bound T (J1-J0) hT hTsq hTtrace ht
  have heq : (1-(trace (T*J1)).re)-(1-(trace (T*J0)).re) = -(trace (T*(J1-J0))).re := by
    simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    ring
  rw [heq, abs_neg]
  exact h

end PRA
