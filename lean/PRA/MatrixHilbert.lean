import PRA.HilbertLoss
import PRA.HermitianDimension

open Matrix
namespace PRA

noncomputable def matrixHilbertEquiv (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℂ ≃ₗ[ℝ] EuclideanSpace ℂ (m × n) where
  toFun X := (WithLp.equiv 2 _).symm (fun ij => X ij.1 ij.2)
  invFun v i j := v (i,j)
  left_inv X := rfl
  right_inv v := by ext ⟨i,j⟩; rfl
  map_add' X Y := by ext ⟨i,j⟩; rfl
  map_smul' r X := by ext ⟨i,j⟩; rfl

noncomputable def matrixFrobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℂ) : ℝ := ‖matrixHilbertEquiv m n X‖

theorem matrix_hilbert_inner_complex {n : Type*} [Fintype n] (X Y : Matrix n n ℂ) :
    inner (𝕜 := ℂ) (matrixHilbertEquiv n n X) (matrixHilbertEquiv n n Y) =
      trace (Xᴴ*Y) := by
  simp [matrixHilbertEquiv, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem matrix_hilbert_inner {n : Type*} [Fintype n] (X Y : Matrix n n ℂ) :
    inner (𝕜 := ℝ) (matrixHilbertEquiv n n X) (matrixHilbertEquiv n n Y) =
      (trace (Xᴴ*Y)).re := by
  have hi : inner (𝕜 := ℝ) (matrixHilbertEquiv n n X) (matrixHilbertEquiv n n Y) =
      (inner (𝕜 := ℂ) (matrixHilbertEquiv n n X) (matrixHilbertEquiv n n Y)).re := by
    simp only [PiLp.inner_apply, map_sum, real_inner_eq_re_inner]
    exact (map_sum Complex.reAddGroupHom _ _).symm
  rw [hi, matrix_hilbert_inner_complex]

theorem hermitian_frobenius_square {n : Type*} [Fintype n]
    (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    matrixFrobeniusNorm X ^ 2 = (trace (X*X)).re := by
  rw [matrixFrobeniusNorm, ← real_inner_self_eq_norm_sq, matrix_hilbert_inner, hX]

theorem choi_pure_target_loss_identity {n : Type*} [Fintype n]
    (J T : Matrix n n ℂ) (hJ : J.IsHermitian) (hT : T.IsHermitian)
    (hTsq : trace (T*T) = 1) :
    1-(trace (T*J)).re = matrixFrobeniusNorm (J-T)^2/2+
      (1-(trace (J*J)).re)/2 := by
  have hnorm : matrixFrobeniusNorm T = 1 := by
    have hsq := hermitian_frobenius_square T hT
    rw [hTsq] at hsq
    have hn : 0 ≤ matrixFrobeniusNorm T := norm_nonneg _
    norm_num only [Complex.one_re] at hsq
    nlinarith
  have h := pure_target_loss_identity (matrixHilbertEquiv n n J)
    (matrixHilbertEquiv n n T) hnorm
  rw [matrix_hilbert_inner, hT, ← map_sub] at h
  change 1-(trace (T*J)).re = matrixFrobeniusNorm (J-T)^2/2+
    (1-matrixFrobeniusNorm J^2)/2 at h
  rw [hermitian_frobenius_square J hJ] at h
  exact h

end PRA
