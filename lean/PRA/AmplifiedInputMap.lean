import PRA.BornDerivativeBridge

open Matrix
open scoped Matrix.L2OpNorm
namespace PRA

noncomputable def amplifiedInputLinearMap {n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (X : Matrix (n × k) (n × k) ℂ) : QuantumOperator n →ₗ[ℝ] Matrix (n × k) (n × k) ℂ where
  toFun E := matrixAmplification E.toLinearMap X
  map_add' E F := by
    change matrixAmplification (E.toLinearMap + F.toLinearMap) X = _
    rw [amplification_add]
    rfl
  map_smul' c E := by
    change matrixAmplification (c • E.toLinearMap) X = _
    rw [amplification_smul]
    rfl

noncomputable def amplifiedInputMap {n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (X : Matrix (n × k) (n × k) ℂ) : QuantumOperator n →L[ℝ] Matrix (n × k) (n × k) ℂ :=
  { toLinearMap := amplifiedInputLinearMap X
    cont := LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := QuantumOperator n)
      (F' := Matrix (n × k) (n × k) ℂ) (amplifiedInputLinearMap X) }

theorem amplified_input_product {n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (X : Matrix (n × k) (n × k) ℂ) (E F : QuantumOperator n) :
    amplifiedInputMap X (E * F) = matrixAmplification E.toLinearMap (amplifiedInputMap X F) := by
  change matrixAmplification (E.toLinearMap.comp F.toLinearMap) X = _
  rw [amplification_comp]
  rfl

end PRA
