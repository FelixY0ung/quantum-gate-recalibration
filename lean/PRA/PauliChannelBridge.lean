import PRA.TrigonometricRotation
import PRA.UnitaryConjugation
import PRA.HamiltonianLift
import PRA.AmplifiedTraceMap

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
namespace PRA

theorem hamiltonian_lift_conjTranspose {n k : Type*} [DecidableEq k]
    (U : Matrix n n ℂ) : (hamiltonianLift (k := k) U)ᴴ = hamiltonianLift Uᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : a = b <;> simp [hamiltonianLift, Matrix.conjTranspose_apply, h, eq_comm]

theorem unitary_conjugation_amplification {n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (U : Matrix n n ℂ) (X : Matrix (n × k) (n × k) ℂ) :
    matrixAmplification (unitaryConjugationOperator U).toLinearMap X =
      hamiltonianLift U * X * (hamiltonianLift U)ᴴ := by
  rw [hamiltonian_lift_conjTranspose]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [matrixAmplification, unitaryConjugationOperator, matrixSandwichOperator,
    matrixSandwichLinearMap, hamiltonianLift, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_eq', eq_comm,
    Finset.sum_mul, Finset.mul_sum, Finset.sum_ite_irrel]

theorem unitary_conjugation_completely_positive {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) : channelCompletelyPositive (unitaryConjugationOperator U).toLinearMap := by
  intro d X hX
  rw [unitary_conjugation_amplification]
  exact hX.mul_mul_conjTranspose_same _

theorem unitary_conjugation_product {n : Type*} [Fintype n] [DecidableEq n]
    (U V : Matrix n n ℂ) :
    unitaryConjugationOperator (U * V) = unitaryConjugationOperator U * unitaryConjugationOperator V := by
  apply ContinuousLinearMap.ext
  intro X
  change (U * V) * X * (U * V)ᴴ = U * (V * X * Vᴴ) * Uᴴ
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem unitary_conjugation_identity {n : Type*} [Fintype n] [DecidableEq n] :
    unitaryConjugationOperator (1 : Matrix n n ℂ) = 1 := by
  apply ContinuousLinearMap.ext
  intro X
  simp [unitary_conjugation_operator_apply]

theorem unitary_conjugation_linear_ode {n : Type*} [Fintype n] [DecidableEq n]
    (U : ℝ → Matrix n n ℂ) (a : Matrix n n ℂ) (ha : aᴴ = -a) (t : ℝ)
    (hU : HasDerivAt U (a * U t) t) :
    HasDerivAt (fun r => unitaryConjugationOperator (U r))
      ((matrixSandwichOperator a 1 - matrixSandwichOperator 1 a) * unitaryConjugationOperator (U t)) t := by
  convert unitary_conjugation_operator_derivative U (a * U t) t hU using 1
  apply ContinuousLinearMap.ext
  intro X
  change a * (U t * X * (U t)ᴴ) * 1 - 1 * (U t * X * (U t)ᴴ) * a =
    (a * U t) * X * (U t)ᴴ + U t * X * (a * U t)ᴴ
  rw [Matrix.conjTranspose_mul, ha]
  noncomm_ring

theorem hamiltonian_conjugation_generator {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) :
    matrixSandwichOperator ((-Complex.I) • H) 1 - matrixSandwichOperator 1 ((-Complex.I) • H) =
      (hamiltonianDirection H).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro X
  change ((-Complex.I) • H) * X * 1 - 1 * X * ((-Complex.I) • H) = (-Complex.I) • (H * X - X * H)
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

noncomputable def indexedPauliChannel (j : Fin 3) (t : ℝ) : QuantumOperator (Fin 2) :=
  unitaryConjugationOperator (indexedPauliRotation j t)

theorem indexed_pauli_channel_ode (j : Fin 3) (t : ℝ) :
    HasDerivAt (indexedPauliChannel j)
      ((hamiltonianDirection ((1 / 2 : ℝ) • indexedPauli j)).toContinuousLinearMap * indexedPauliChannel j t) t := by
  have he : (-Complex.I) • ((1 / 2 : ℝ) • indexedPauli j) =
      (1 / 2 : ℝ) • ((-Complex.I) • indexedPauli j) := smul_comm _ _ _
  have ha : (((-Complex.I) • ((1 / 2 : ℝ) • indexedPauli j)) : QubitMatrix)ᴴ =
      -((-Complex.I) • ((1 / 2 : ℝ) • indexedPauli j)) := by
    rw [he, Matrix.conjTranspose_smul, indexed_pauli_skew_star, star_trivial, smul_neg]
  have hd := unitary_conjugation_linear_ode (indexedPauliRotation j)
    ((-Complex.I) • ((1 / 2 : ℝ) • indexedPauli j)) ha t
    (by rw [he]; exact indexed_pauli_rotation_derivative j t)
  rw [hamiltonian_conjugation_generator] at hd
  exact hd

end PRA
