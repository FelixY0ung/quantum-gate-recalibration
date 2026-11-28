import PRA.TraceOperatorNorm

open Matrix
open scoped Matrix.L2OpNorm
namespace PRA

theorem amplification_star_preserving {n m k : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hstar : ∀ Y, E Yᴴ = (E Y)ᴴ) (X : Matrix (n × k) (n × k) ℂ) :
    matrixAmplification E Xᴴ = (matrixAmplification E X)ᴴ := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have hh := congrArg (fun M : Matrix m m ℂ => M i j)
    (hstar (fun p q => X (p,b) (q,a)))
  exact hh

theorem amplification_trace_annihilating {n m k : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (htrace : ∀ Y, trace (E Y) = 0)
    (X : Matrix (n × k) (n × k) ℂ) : trace (matrixAmplification E X) = 0 := by
  calc
    _ = ∑ a : k, trace (E (fun i j => X (i,a) (j,a))) := by
      simp only [Matrix.trace, Matrix.diag, matrixAmplification, LinearMap.coe_mk,
        AddHom.coe_mk, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    _ = 0 := by simp only [htrace, Finset.sum_const_zero]

noncomputable def hamiltonianDirection {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := (-Complex.I) • (H*X-X*H)
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_sub, smul_add]
    abel
  map_smul' r X := by
    simp [Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul, mul_comm]

theorem hamiltonian_direction_star {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (hH : H.IsHermitian) (X : Matrix n n ℂ) :
    hamiltonianDirection H Xᴴ = (hamiltonianDirection H X)ᴴ := by
  change (-Complex.I) • (H*Xᴴ-Xᴴ*H) = ((-Complex.I) • (H*X-X*H))ᴴ
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH]
  have hi : star (-Complex.I) = Complex.I := by simp
  rw [hi, show Xᴴ*H-H*Xᴴ = -(H*Xᴴ-Xᴴ*H) by abel, smul_neg, ← neg_smul]

theorem hamiltonian_direction_trace_zero {n : Type*} [Fintype n] [DecidableEq n]
    (H X : Matrix n n ℂ) : trace (hamiltonianDirection H X) = 0 := by
  change trace ((-Complex.I) • (H*X-X*H)) = 0
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm H X, sub_self, smul_zero]

theorem hamiltonian_amplification_hermitian {n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (X : Matrix (n × k) (n × k) ℂ) (hX : X.IsHermitian) :
    (matrixAmplification (hamiltonianDirection H) X).IsHermitian := by
  change (matrixAmplification (hamiltonianDirection H) X)ᴴ = _
  rw [← amplification_star_preserving (hamiltonianDirection H)
    (hamiltonian_direction_star H hH), hX]

end PRA
