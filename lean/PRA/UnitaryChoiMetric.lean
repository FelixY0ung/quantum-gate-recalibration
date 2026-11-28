import PRA.RankOneMetric

open Matrix
namespace PRA

theorem matrix_frobenius_norm_sum {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℂ) :
    matrixFrobeniusNorm X = Real.sqrt (∑ i, ∑ j, ‖X i j‖^2) := by
  rw [matrixFrobeniusNorm, EuclideanSpace.norm_eq]
  simp [matrixHilbertEquiv, Fintype.sum_prod_type]

theorem matrix_frobenius_square_trace {n : Type*} [Fintype n] (X : Matrix n n ℂ) :
    matrixFrobeniusNorm X^2 = (trace (Xᴴ*X)).re := by
  rw [matrixFrobeniusNorm, ← real_inner_self_eq_norm_sq, matrix_hilbert_inner]

theorem unitary_left_frobenius_square {n : Type*} [Fintype n] [DecidableEq n]
    (U X : Matrix n n ℂ) (hU : Uᴴ*U = 1) :
    matrixFrobeniusNorm (U*X)^2 = matrixFrobeniusNorm X^2 := by
  rw [matrix_frobenius_square_trace, matrix_frobenius_square_trace]
  have he : (U*X)ᴴ*(U*X) = Xᴴ*((Uᴴ*U)*X) := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [he, hU, Matrix.one_mul]

theorem unitary_choi_direction_metric {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (U X : Matrix n n ℂ) (hU : Uᴴ*U = 1) (hXtrace : trace X = 0) :
    let r : ℝ := 1/Real.sqrt (Fintype.card n : ℝ)
    let u := (r : ℂ) • matrixHilbertEquiv n n U
    let v := (r : ℂ) • matrixHilbertEquiv n n (U*X)
    matrixFrobeniusNorm (matrixRankOne v u+matrixRankOne u v)^2 =
      (2/(Fintype.card n : ℝ))*matrixFrobeniusNorm X^2 := by
  dsimp only
  let d : ℝ := Fintype.card n
  let r : ℝ := 1/Real.sqrt d
  let u := (r : ℂ) • matrixHilbertEquiv n n U
  let v := (r : ℂ) • matrixHilbertEquiv n n (U*X)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  have hrsq : r^2 = 1/d := by
    dsimp [r]
    rw [div_pow, Real.sq_sqrt hd.le]
    norm_num
  have hUnorm : matrixFrobeniusNorm U^2 = d := by
    rw [matrix_frobenius_square_trace, hU]
    simp [d]
  have hu2 : ‖u‖^2 = 1 := by
    calc
      ‖u‖^2 = r^2*matrixFrobeniusNorm U^2 := by
        simp [u, matrixFrobeniusNorm, norm_smul, mul_pow, Complex.norm_real,
          Real.norm_eq_abs]
      _ = 1 := by rw [hrsq, hUnorm]; field_simp
  have hu : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
  have huv : inner (𝕜 := ℂ) u v = 0 := by
    change inner (𝕜 := ℂ) ((r : ℂ) • matrixHilbertEquiv n n U)
      ((r : ℂ) • matrixHilbertEquiv n n (U*X)) = 0
    rw [inner_smul_left, inner_smul_right, matrix_hilbert_inner_complex,
      ← Matrix.mul_assoc, hU, Matrix.one_mul, hXtrace]
    simp
  have hv2 : ‖v‖^2 = matrixFrobeniusNorm X^2/d := by
    calc
      ‖v‖^2 = r^2*matrixFrobeniusNorm (U*X)^2 := by
        simp [v, matrixFrobeniusNorm, norm_smul, mul_pow, Complex.norm_real,
          Real.norm_eq_abs]
      _ = matrixFrobeniusNorm X^2/d := by
        rw [hrsq, unitary_left_frobenius_square U X hU]
        ring
  have h := pure_choi_tangent_metric u v hu huv
  rw [hv2] at h
  convert h using 1
  ring

theorem gram_scale_of_squared_norm {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (B : E →ₗ[ℝ] F) (Bu : E →ₗ[ℝ] G) (scale : ℝ)
    (h : ∀ x, ‖B x‖^2 = scale*‖Bu x‖^2) (x y : E) :
    inner (𝕜 := ℝ) (B x) (B y) = scale*inner (𝕜 := ℝ) (Bu x) (Bu y) := by
  have hxy := h (x+y)
  rw [map_add, map_add, norm_add_sq_real, norm_add_sq_real, h x, h y] at hxy
  nlinarith

end PRA
