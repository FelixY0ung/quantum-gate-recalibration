import PRA.ChoiChannel
import PRA.MatrixEffectTraceBound

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
namespace PRA

theorem unitary_choi_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) : (unitaryChoi U).IsHermitian := by
  change ((Fintype.card n : ℂ)⁻¹ • matrixRankOne (matrixHilbertEquiv n n U)
    (matrixHilbertEquiv n n U))ᴴ = _
  simp [Matrix.conjTranspose_smul, matrix_rank_one_star, unitaryChoi]

theorem unitary_choi_idempotent {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) : unitaryChoi U * unitaryChoi U = unitaryChoi U := by
  have hd : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [unitaryChoi, Matrix.smul_mul, Matrix.mul_smul, matrix_rank_one_mul,
    matrix_hilbert_inner_complex, hU]
  simp [unitaryChoi, smul_smul, hd, mul_assoc]

theorem unitary_choi_trace_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) : trace (unitaryChoi U) = 1 := by
  have hd : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [unitaryChoi, Matrix.trace_smul, matrix_rank_one_trace, matrix_hilbert_inner_complex, hU]
  simp [smul_eq_mul, hd]

theorem unitary_choi_effect {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) :
    (unitaryChoi U).PosSemidef ∧ (1 - unitaryChoi U).PosSemidef := by
  have hh := unitary_choi_hermitian U
  have hp := unitary_choi_idempotent U hU
  have hpos := Matrix.posSemidef_conjTranspose_mul_self (unitaryChoi U)
  rw [hh, hp] at hpos
  refine ⟨hpos, ?_⟩
  have hn : (1 - unitaryChoi U).IsHermitian := Matrix.isHermitian_one.sub hh
  have hs : (1 - unitaryChoi U) * (1 - unitaryChoi U) = 1 - unitaryChoi U := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hp, sub_self, sub_zero]
  have hc := Matrix.posSemidef_conjTranspose_mul_self (1 - unitaryChoi U)
  rw [hn, hs] at hc
  exact hc

end PRA
