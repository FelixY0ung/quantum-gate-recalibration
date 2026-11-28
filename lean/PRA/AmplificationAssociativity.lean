import PRA.ComplexTraceContraction

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
namespace PRA

theorem amplification_associativity {n m k l : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (X : Matrix ((n × k) × l) ((n × k) × l) ℂ) :
    matrixAmplification (matrixAmplification (k := k) E) X =
      (matrixAmplification E
        (X.submatrix (Equiv.prodAssoc n k l).symm (Equiv.prodAssoc n k l).symm)).submatrix
          (Equiv.prodAssoc m k l) (Equiv.prodAssoc m k l) := by
  ext ⟨⟨i, a⟩, c⟩ ⟨⟨j, b⟩, d⟩
  rfl

theorem amplification_two_positive {n m k : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hCP : ∀ Y : Matrix (n × (k × Bool)) (n × (k × Bool)) ℂ,
      Y.PosSemidef → (matrixAmplification E Y).PosSemidef)
    (X : Matrix ((n × k) × Bool) ((n × k) × Bool) ℂ) (hX : X.PosSemidef) :
    (matrixAmplification (matrixAmplification (k := k) E) X).PosSemidef := by
  rw [amplification_associativity]
  exact (hCP _ (hX.submatrix (Equiv.prodAssoc n k Bool).symm)).submatrix
    (Equiv.prodAssoc m k Bool)

theorem completely_positive_complex_amplified_contraction {n m k : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hCP : ∀ Y : Matrix (n × (k × Bool)) (n × (k × Bool)) ℂ,
      Y.PosSemidef → (matrixAmplification E Y).PosSemidef)
    (hTP : ∀ Y, trace (E Y) = trace Y)
    (X : Matrix (n × k) (n × k) ℂ) :
    matrixTraceNorm (matrixAmplification E X) ≤ matrixTraceNorm X := by
  exact two_positive_trace_preserving_complex_contraction (matrixAmplification E)
    (amplification_two_positive E hCP) (amplification_trace_preserving E hTP) X

end PRA
