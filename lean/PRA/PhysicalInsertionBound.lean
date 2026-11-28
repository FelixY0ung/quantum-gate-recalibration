import PRA.HamiltonianDirections
import PRA.TraceIntegral

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
namespace PRA

theorem physical_insertion_bound {n : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hCP : ∀ Y : Matrix (n × n) (n × n) ℂ,
      Y.PosSemidef → (matrixAmplification E Y).PosSemidef)
    (hTP : ∀ Y, trace (E Y) = trace Y)
    (hAstar : ∀ Y, A Yᴴ = (A Y)ᴴ) (hAT : ∀ Y, trace (A Y) = 0)
    (X : Matrix (n × n) (n × n) ℂ) (hX : X.IsHermitian) :
    (matrixAmplification E (matrixAmplification A X)).IsHermitian ∧
      trace (matrixAmplification E (matrixAmplification A X)) = 0 ∧
      matrixTraceNorm (matrixAmplification E (matrixAmplification A X)) ≤
        fixedAncillaDiamondNorm A*matrixTraceNorm X := by
  have hAX : (matrixAmplification A X).IsHermitian := by
    change (matrixAmplification A X)ᴴ = _
    rw [← amplification_star_preserving A hAstar, hX]
  refine ⟨positive_map_hermiticity (matrixAmplification E) hCP _ hAX, ?_, ?_⟩
  · rw [amplification_trace_preserving E hTP, amplification_trace_annihilating A hAT]
  · exact (completely_positive_amplified_contraction E hCP hTP _ hAX).trans
      (diamond_choi_action_bound A X)

theorem physical_insertion_effect_bound {n : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hCP : ∀ Y : Matrix (n × n) (n × n) ℂ,
      Y.PosSemidef → (matrixAmplification E Y).PosSemidef)
    (hTP : ∀ Y, trace (E Y) = trace Y)
    (hAstar : ∀ Y, A Yᴴ = (A Y)ᴴ) (hAT : ∀ Y, trace (A Y) = 0)
    (X M : Matrix (n × n) (n × n) ℂ) (hX : X.IsHermitian)
    (hM : M.PosSemidef) (hI : (1-M).PosSemidef) :
    |(trace (M*matrixAmplification E (matrixAmplification A X))).re| ≤
      fixedAncillaDiamondNorm A*matrixTraceNorm X/2 := by
  have hh := physical_insertion_bound E A hCP hTP hAstar hAT X hX
  exact (matrix_traceless_effect_half _ M hh.1 hh.2.1 hM hI).trans
    (div_le_div_of_nonneg_right hh.2.2 (by norm_num))

theorem hamiltonian_insertion_effect_bound {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (hCP : ∀ Y : Matrix (n × n) (n × n) ℂ,
      Y.PosSemidef → (matrixAmplification E Y).PosSemidef)
    (hTP : ∀ Y, trace (E Y) = trace Y)
    (X M : Matrix (n × n) (n × n) ℂ) (hX : X.IsHermitian)
    (hM : M.PosSemidef) (hI : (1-M).PosSemidef) :
    |(trace (M*matrixAmplification E (matrixAmplification (hamiltonianDirection H) X))).re| ≤
      fixedAncillaDiamondNorm (hamiltonianDirection H)*matrixTraceNorm X/2 :=
  physical_insertion_effect_bound E (hamiltonianDirection H) hCP hTP
    (hamiltonian_direction_star H hH) (hamiltonian_direction_trace_zero H) X M hX hM hI

end PRA
