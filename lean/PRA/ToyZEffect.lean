import PRA.UnitaryTargetEffect
import PRA.NormalizedBellInput
import PRA.HamiltonianLift
import PRA.PauliModel

open Matrix
open scoped Matrix.L2OpNorm
namespace PRA

theorem hermitian_projection_operator_norm_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (hP : P.IsHermitian) (hPP : P * P = P) : ‖P‖ ≤ 1 := by
  have hs := CStarRing.norm_star_mul_self (x := P)
  change ‖Pᴴ * P‖ = ‖P‖ * ‖P‖ at hs
  rw [hP, hPP] at hs
  nlinarith [norm_nonneg P]

noncomputable def zTargetDerivative : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j => if i = (0, 0) ∧ j = (1, 1) then -Complex.I / 2
    else if i = (1, 1) ∧ j = (0, 0) then Complex.I / 2 else 0

noncomputable def zTargetProjection : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  diagonal (fun i => if i.1 = i.2 then 1 else 0)

theorem z_target_projection_hermitian : zTargetProjection.IsHermitian := by
  rw [zTargetProjection, Matrix.isHermitian_diagonal_iff]
  intro i
  split_ifs <;> simp

theorem z_target_projection_idempotent : zTargetProjection * zTargetProjection = zTargetProjection := by
  unfold zTargetProjection
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  split_ifs <;> simp

theorem z_target_derivative_square :
    zTargetDerivativeᴴ * zTargetDerivative = (1 / 4 : ℝ) • zTargetProjection := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [zTargetDerivative, zTargetProjection, Matrix.diagonal, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat, Prod.ext_iff] <;>
        ring_nf <;> norm_num [Complex.I_sq]

theorem z_target_derivative_operator_norm : ‖zTargetDerivative‖ ≤ 1 / 2 := by
  have hP := hermitian_projection_operator_norm_le_one zTargetProjection
    z_target_projection_hermitian z_target_projection_idempotent
  have hs := CStarRing.norm_star_mul_self (x := zTargetDerivative)
  change ‖zTargetDerivativeᴴ * zTargetDerivative‖ = ‖zTargetDerivative‖ * ‖zTargetDerivative‖ at hs
  rw [z_target_derivative_square, norm_smul, Real.norm_eq_abs] at hs
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hs
  nlinarith [norm_nonneg zTargetDerivative]

theorem z_target_derivative_trace_bound
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    |(trace (zTargetDerivative * X)).re| ≤ matrixTraceNorm X / 2 := by
  have hh := (matrixTracePair X).le_opNorm zTargetDerivative
  rw [matrix_trace_pair_apply, Matrix.trace_mul_comm, Real.norm_eq_abs] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left z_target_derivative_operator_norm (norm_nonneg _)).trans_eq (by rw [matrixTraceNorm]; ring))

theorem qubit_identity_choi_is_bell : unitaryChoi (1 : QubitMatrix) = normalizedBellInput (Fin 2) := by
  rw [← unitary_channel_choi]
  have he := normalized_choi_is_bell_amplification (LinearMap.id : QubitMatrix →ₗ[ℂ] QubitMatrix)
  change normalizedChoi (fun rho : QubitMatrix => rho) = normalizedBellInput (Fin 2) at he
  simpa only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using he

theorem z_target_derivative_hamiltonian :
    hamiltonianDirection (hamiltonianLift (k := Fin 2) ((1 / 2 : ℝ) • pauliZ))
      (unitaryChoi (1 : QubitMatrix)) = zTargetDerivative := by
  rw [qubit_identity_choi_is_bell]
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [hamiltonianDirection, hamiltonianLift, pauliZ, zTargetDerivative,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, normalized_bell_input_entry] <;> ring

end PRA
