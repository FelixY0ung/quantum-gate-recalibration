import PRA.ToyChannelIdentity
import PRA.DirectionalJetLink

open Matrix Filter
open scoped Matrix.L2OpNorm
namespace PRA

theorem three_rotation_z_curve_derivative (theta : Fin 3 → ℝ) :
    HasDerivAt (fun r : ℝ => threeRotationChannel (theta + r • zCorrection 1))
      ((hamiltonianDirection ((1 / 2 : ℝ) • pauliZ)).toContinuousLinearMap * threeRotationChannel theta) 0 := by
  have hf : (fun r : ℝ => threeRotationChannel (theta + r • zCorrection 1)) =
      fun r => indexedPauliChannel 2 (theta 2 + r * 1) *
        indexedPauliChannel 1 (theta 1) * indexedPauliChannel 0 (theta 0) := by
    funext r
    simp only [threeRotationChannel, Pi.add_apply, Pi.smul_apply, zCorrection,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, mul_zero, add_zero]
    rfl
  rw [hf]
  have hd := ((affine_pauli_channel_ode 2 (theta 2) 1 0).mul_const
    (indexedPauliChannel 1 (theta 1))).mul_const (indexedPauliChannel 0 (theta 0))
  simpa only [zero_mul, add_zero, threeRotationChannel, mul_assoc] using hd

theorem rotation_loss_z_partial_identity (theta : Fin 3 → ℝ) :
    fderiv ℝ (rotationLossFunction 1) theta (zCorrection 1) =
      qubitBellEffect zTargetDerivative (amplifiedTraceMap 2 (threeRotationChannel theta)) := by
  let M := unitaryChoi (1 : QubitMatrix)
  let A : QuantumOperator (Fin 2) := (hamiltonianDirection ((1 / 2 : ℝ) • pauliZ)).toContinuousLinearMap
  have hE := three_rotation_z_curve_derivative theta
  have hJ : HasDerivAt (fun r : ℝ => normalizedChoi (threeRotationChannel (theta + r • zCorrection 1)))
      (normalizedChoi (A * threeRotationChannel theta : QuantumOperator (Fin 2))) 0 :=
    (normalizedChoiMap (n := Fin 2)).hasFDerivAt (𝕜 := ℝ) |>.comp_hasDerivAt (𝕜 := ℝ) 0 hE
  have hP : HasDerivAt (fun r : ℝ => (trace (M * normalizedChoi
        (threeRotationChannel (theta + r • zCorrection 1)))).re)
      ((trace (M * normalizedChoi (A * threeRotationChannel theta : QuantumOperator (Fin 2)))).re) 0 :=
    (matrixTracePair M).hasFDerivAt (𝕜 := ℝ) |>.comp_hasDerivAt (𝕜 := ℝ) 0 hJ
  have hLoss : HasDerivAt (fun r : ℝ => rotationLossFunction 1 (theta + r • zCorrection 1))
      (-(trace (M * normalizedChoi (A * threeRotationChannel theta : QuantumOperator (Fin 2)))).re) 0 := by
    apply (hP.const_sub 1).congr_of_eventuallyEq
    exact Eventually.of_forall (fun r => (three_rotation_channel_target_loss (theta + r • zCorrection 1)).symm)
  have hLine : HasDerivAt (fun r : ℝ => rotationLossFunction 1 (theta + r • zCorrection 1))
      (fderiv ℝ (rotationLossFunction 1) theta (zCorrection 1)) 0 := by
    simpa [directionalJet] using line_first_derivative (rotationLossFunction 1)
      (rotation_loss_contDiff 1) theta (zCorrection 1) 0
  have he := hLine.unique hLoss
  dsimp only [A, M] at he
  rw [normalized_choi_hamiltonian_composition, hamiltonian_trace_antisymmetric,
    Complex.neg_re, neg_neg, z_target_derivative_hamiltonian] at he
  exact he.trans (qubit_bell_effect_channel zTargetDerivative (threeRotationChannel theta)).symm

end PRA
