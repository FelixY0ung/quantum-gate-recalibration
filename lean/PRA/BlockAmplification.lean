import PRA.DilationTraceNorm

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
namespace PRA

noncomputable def blockAmplification {n m : Type*}
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ →ₗ[ℂ] Matrix (m ⊕ m) (m ⊕ m) ℂ where
  toFun M := Matrix.fromBlocks (E M.toBlocks₁₁) (E M.toBlocks₁₂)
    (E M.toBlocks₂₁) (E M.toBlocks₂₂)
  map_add' M N := by
    ext i j
    cases i <;> cases j <;>
      change E ((fun a b => M _ _) + (fun a b => N _ _)) _ _ = _
    all_goals rw [E.map_add]; rfl
  map_smul' c M := by
    ext i j
    cases i <;> cases j <;>
      change E (c • (fun a b => M _ _)) _ _ = _
    all_goals rw [E.map_smul]; rfl

def doubleIndex (n : Type*) : (n ⊕ n) ≃ n × Bool where
  toFun := Sum.elim (fun i => (i, false)) (fun i => (i, true))
  invFun p := if p.2 then Sum.inr p.1 else Sum.inl p.1
  left_inv := by intro i; cases i <;> rfl
  right_inv := by intro p; rcases p with ⟨i, b⟩; cases b <;> rfl

theorem block_amplification_as_reindex {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (M : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    blockAmplification E M =
      (matrixAmplification E (M.submatrix (doubleIndex n).symm (doubleIndex n).symm)).submatrix
        (doubleIndex m) (doubleIndex m) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem block_amplification_positive {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hCP : ∀ Y : Matrix (n × Bool) (n × Bool) ℂ,
      Y.PosSemidef → (matrixAmplification E Y).PosSemidef)
    (M : Matrix (n ⊕ n) (n ⊕ n) ℂ) (hM : M.PosSemidef) :
    (blockAmplification E M).PosSemidef := by
  rw [block_amplification_as_reindex]
  exact (hCP _ (hM.submatrix (doubleIndex n).symm)).submatrix (doubleIndex m)

theorem block_amplification_trace_preserving {n m : Type*}
    [Fintype n] [Fintype m]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hTP : ∀ Y, trace (E Y) = trace Y)
    (M : Matrix (n ⊕ n) (n ⊕ n) ℂ) : trace (blockAmplification E M) = trace M := by
  change trace (Matrix.fromBlocks _ _ _ _) = _
  rw [matrix_trace_fromBlocks, hTP, hTP]
  conv_rhs => rw [← Matrix.fromBlocks_toBlocks M, matrix_trace_fromBlocks]

end PRA
