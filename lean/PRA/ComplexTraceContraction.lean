import PRA.BlockAmplification

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
namespace PRA
section
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem two_positive_star_preserving
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hCP : ∀ Y : Matrix (n × Bool) (n × Bool) ℂ,
      Y.PosSemidef → (matrixAmplification E Y).PosSemidef)
    (X : Matrix n n ℂ) : E Xᴴ = (E X)ᴴ := by
  have hh := positive_map_hermiticity (blockAmplification E)
    (block_amplification_positive E hCP) (hermitianDilation X)
    (hermitian_dilation_isHermitian X)
  change (Matrix.fromBlocks (E 0) (E X) (E Xᴴ) (E 0)).IsHermitian at hh
  exact (Matrix.isHermitian_fromBlocks_iff.mp hh).2.1.symm

theorem block_amplification_dilation
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hCP : ∀ Y : Matrix (n × Bool) (n × Bool) ℂ,
      Y.PosSemidef → (matrixAmplification E Y).PosSemidef)
    (X : Matrix n n ℂ) :
    blockAmplification E (hermitianDilation X) = hermitianDilation (E X) := by
  change Matrix.fromBlocks (E 0) (E X) (E Xᴴ) (E 0) = Matrix.fromBlocks 0 (E X) (E X)ᴴ 0
  rw [E.map_zero, two_positive_star_preserving E hCP X]

theorem two_positive_trace_preserving_complex_contraction
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hCP : ∀ Y : Matrix (n × Bool) (n × Bool) ℂ,
      Y.PosSemidef → (matrixAmplification E Y).PosSemidef)
    (hTP : ∀ Y, trace (E Y) = trace Y)
    (X : Matrix n n ℂ) : matrixTraceNorm (E X) ≤ matrixTraceNorm X := by
  have hh := positive_trace_preserving_contraction (blockAmplification E)
    (block_amplification_positive E hCP) (block_amplification_trace_preserving E hTP)
    (hermitianDilation X) (hermitian_dilation_isHermitian X)
  rw [block_amplification_dilation E hCP, hermitian_dilation_trace_norm,
    hermitian_dilation_trace_norm] at hh
  linarith

end
end PRA
