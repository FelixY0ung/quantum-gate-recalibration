import PRA.MatrixHilbert

open Matrix
namespace PRA

noncomputable def matrixRankOne {n : Type*} [Fintype n]
    (v w : EuclideanSpace ℂ n) : Matrix n n ℂ :=
  fun i j => v i*star (w j)

theorem matrix_rank_one_star {n : Type*} [Fintype n] (v w : EuclideanSpace ℂ n) :
    (matrixRankOne v w)ᴴ = matrixRankOne w v := by
  ext i j
  simp [matrixRankOne, Matrix.conjTranspose_apply, mul_comm]

theorem matrix_rank_one_trace {n : Type*} [Fintype n] (v w : EuclideanSpace ℂ n) :
    trace (matrixRankOne v w) = inner (𝕜 := ℂ) w v := by
  simp [matrixRankOne, Matrix.trace, Matrix.diag,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

theorem matrix_rank_one_mul {n : Type*} [Fintype n]
    (v w x y : EuclideanSpace ℂ n) :
    matrixRankOne v w*matrixRankOne x y =
      (inner (𝕜 := ℂ) w x) • matrixRankOne v y := by
  ext i j
  simp [matrixRankOne, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_comm, mul_left_comm]

theorem matrix_rank_one_self_hermitian {n : Type*} [Fintype n] (v : EuclideanSpace ℂ n) :
    (matrixRankOne v v).IsHermitian := matrix_rank_one_star v v

theorem matrix_rank_one_projector {n : Type*} [Fintype n] (v : EuclideanSpace ℂ n)
    (hv : ‖v‖ = 1) :
    matrixRankOne v v*matrixRankOne v v = matrixRankOne v v ∧
      trace (matrixRankOne v v) = 1 := by
  rw [matrix_rank_one_mul, matrix_rank_one_trace, inner_self_eq_norm_sq_to_K, hv]
  simp

theorem pure_rank_one_choi_loss {n : Type*} [Fintype n] (v : EuclideanSpace ℂ n)
    (hv : ‖v‖ = 1) (J : Matrix n n ℂ) (hJ : J.IsHermitian) :
    1-(trace (matrixRankOne v v*J)).re = matrixFrobeniusNorm (J-matrixRankOne v v)^2/2+
      (1-(trace (J*J)).re)/2 := by
  apply choi_pure_target_loss_identity J (matrixRankOne v v) hJ
    (matrix_rank_one_self_hermitian v)
  rw [(matrix_rank_one_projector v hv).1, (matrix_rank_one_projector v hv).2]

theorem pure_choi_tangent_metric {n : Type*} [Fintype n] (u v : EuclideanSpace ℂ n)
    (hu : ‖u‖ = 1) (huv : inner (𝕜 := ℂ) u v = 0) :
    matrixFrobeniusNorm (matrixRankOne v u+matrixRankOne u v)^2 = 2*‖v‖^2 := by
  have hvu : inner (𝕜 := ℂ) v u = 0 := by
    rw [← inner_conj_symm, huv, map_zero]
  have hself : (matrixRankOne v u+matrixRankOne u v).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_add, matrix_rank_one_star, add_comm]
  rw [hermitian_frobenius_square _ hself]
  simp only [Matrix.add_mul, Matrix.mul_add, matrix_rank_one_mul, huv, hvu,
    zero_smul, add_zero, zero_add, inner_self_eq_norm_sq_to_K, hu,
    one_pow, Complex.ofReal_one, one_smul, Matrix.trace_add, Matrix.trace_smul,
    matrix_rank_one_trace]
  simp [inner_self_eq_norm_sq_to_K, hu, ← Complex.ofReal_pow]
  ring

end PRA
