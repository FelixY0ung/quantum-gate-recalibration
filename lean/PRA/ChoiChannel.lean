import PRA.RankOneMetric

open Matrix
namespace PRA

noncomputable def normalizedChoi {n : Type*} [Fintype n] [DecidableEq n]
    (channel : Matrix n n ℂ → Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  fun i j => channel (stdBasisMatrix i.2 j.2 1) i.1 j.1/(Fintype.card n : ℂ)

noncomputable def unitaryChoi {n : Type*} [Fintype n] (U : Matrix n n ℂ) :
    Matrix (n × n) (n × n) ℂ :=
  (Fintype.card n : ℂ)⁻¹ • matrixRankOne (matrixHilbertEquiv n n U) (matrixHilbertEquiv n n U)

theorem unitary_channel_choi {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) :
    normalizedChoi (fun rho => U*rho*Uᴴ) = unitaryChoi U := by
  ext ⟨i,k⟩ ⟨j,l⟩
  have he : (U*stdBasisMatrix k l (1 : ℂ)*Uᴴ) i j = U i k*star (U j l) := by
    simp [Matrix.mul_apply, stdBasisMatrix, Matrix.conjTranspose_apply, ite_and]
  change (U*stdBasisMatrix k l (1 : ℂ)*Uᴴ) i j/(Fintype.card n : ℂ) =
    (Fintype.card n : ℂ)⁻¹*(U i k*star (U j l))
  rw [he]
  ring

theorem choi_channel_linear_combination {n : Type*} [Fintype n] [DecidableEq n]
    (E F : Matrix n n ℂ → Matrix n n ℂ) (a b : ℂ) :
    normalizedChoi (fun rho => a • E rho+b • F rho) =
      a • normalizedChoi E+b • normalizedChoi F := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [normalizedChoi, add_div, mul_div_assoc]

theorem unitary_choi_overlap {n : Type*} [Fintype n]
    (W U : Matrix n n ℂ) :
    trace (unitaryChoi W*unitaryChoi U) =
      (Complex.normSq (trace (Wᴴ*U)) : ℂ)/(Fintype.card n : ℂ)^2 := by
  rw [unitaryChoi, unitaryChoi, Matrix.smul_mul, Matrix.mul_smul,
    matrix_rank_one_mul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, matrix_rank_one_trace]
  rw [← inner_conj_symm (𝕜 := ℂ) (matrixHilbertEquiv n n U) (matrixHilbertEquiv n n W),
    matrix_hilbert_inner_complex]
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [smul_eq_mul]
  ring

end PRA
