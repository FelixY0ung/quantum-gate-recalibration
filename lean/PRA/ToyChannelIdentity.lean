import PRA.BellEffectFunctional
import PRA.AffinePauliOde
import PRA.QubitChoi
import PRA.ToySmoothness

open Matrix
open scoped Matrix.L2OpNorm
namespace PRA

noncomputable def threeRotationChannel (theta : Fin 3 → ℝ) : QuantumOperator (Fin 2) :=
  indexedPauliChannel 2 (theta 2) * indexedPauliChannel 1 (theta 1) * indexedPauliChannel 0 (theta 0)

theorem three_rotation_channel_unitary (theta : Fin 3 → ℝ) :
    threeRotationChannel theta = unitaryConjugationOperator
      (rotateZ (theta 2) * rotateY (theta 1) * rotateX (theta 0)) := by
  rw [unitary_conjugation_product, unitary_conjugation_product]
  rfl

theorem qubit_choi_normalization_agrees (f : QubitMatrix → QubitMatrix) :
    normalizedChoi f = normalizedQubitChoi f := by
  rfl

theorem qubit_unitary_choi_agrees (U : QubitMatrix) : unitaryChoi U = unitaryQubitChoi U := by
  rw [← unitary_channel_choi, qubit_choi_normalization_agrees, unitary_choi_formula]

theorem three_rotation_channel_target_loss (theta : Fin 3 → ℝ) :
    1 - (trace (unitaryChoi (1 : QubitMatrix) * normalizedChoi (threeRotationChannel theta))).re =
      rotationLossFunction 1 theta := by
  let U := rotateZ (theta 2) * rotateY (theta 1) * rotateX (theta 0)
  have hD : depolarizedUnitaryChannel 1 U = fun rho => U * rho * Uᴴ := by
    funext rho
    simp [depolarizedUnitaryChannel]
  have he := congrArg Complex.re (rotation_process_loss 1 (theta 0) (theta 1) (theta 2))
  change (1 - trace (unitaryQubitChoi (1 : QubitMatrix) *
    normalizedQubitChoi (depolarizedUnitaryChannel 1 U))).re = _ at he
  rw [hD] at he
  rw [three_rotation_channel_unitary]
  change 1 - (trace (unitaryChoi (1 : QubitMatrix) * normalizedChoi (fun rho => U * rho * Uᴴ))).re = _
  rw [qubit_unitary_choi_agrees, qubit_choi_normalization_agrees]
  simpa only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, rotationLossFunction] using he

theorem hamiltonian_trace_antisymmetric {n : Type*} [Fintype n] [DecidableEq n]
    (H M X : Matrix n n ℂ) :
    trace (M * hamiltonianDirection H X) = -trace (hamiltonianDirection H M * X) := by
  have he : trace (M * X * H) = trace (H * M * X) := by
    rw [Matrix.trace_mul_comm (M * X) H, Matrix.mul_assoc]
  change trace (M * (-Complex.I • (H * X - X * H))) =
    -trace ((-Complex.I • (H * M - M * H)) * X)
  simp only [Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
  simp only [← Matrix.mul_assoc]
  rw [he]
  ring

theorem normalized_choi_hamiltonian_composition (H : QubitMatrix) (E : QuantumOperator (Fin 2)) :
    normalizedChoi ((hamiltonianDirection H).toContinuousLinearMap * E) =
      hamiltonianDirection (hamiltonianLift (k := Fin 2) H) (normalizedChoi E) := by
  change normalizedChoi ((hamiltonianDirection H).comp E.toLinearMap) = _
  rw [normalized_choi_is_bell_amplification, amplification_comp, LinearMap.comp_apply,
    hamiltonian_direction_amplification, ← normalized_choi_is_bell_amplification E.toLinearMap]
  rfl

end PRA
