import PRA.DiamondSupremum

open Matrix
open scoped Matrix.L2OpNorm
namespace PRA

theorem euclidean_product_column_norm_sq {n k : Type*} [Fintype n] [Fintype k]
    (x : EuclideanSpace ℂ (n × k)) :
    ‖x‖ ^ 2 = ∑ a : k, ‖(EuclideanSpace.equiv n ℂ).symm (fun i => x (i, a))‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  exact Finset.sum_comm

noncomputable def hamiltonianLift {n k : Type*} [DecidableEq k]
    (H : Matrix n n ℂ) : Matrix (n × k) (n × k) ℂ :=
  fun i j => if i.2 = j.2 then H i.1 j.1 else 0

theorem hamiltonian_lift_action {n k : Type*}
    [Fintype n] [Fintype k] [DecidableEq k] (H : Matrix n n ℂ) (x : n × k → ℂ)
    (i : n) (a : k) :
    (hamiltonianLift H *ᵥ x) (i, a) = (H *ᵥ (fun j => x (j, a))) i := by
  simp [hamiltonianLift, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    ite_mul, Finset.sum_ite_eq', eq_comm]

theorem hamiltonian_lift_norm_le {n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] (H : Matrix n n ℂ) :
    ‖hamiltonianLift (k := k) H‖ ≤ ‖H‖ := by
  apply matrix_operator_norm_le_of_action _ ‖H‖ (norm_nonneg H)
  intro x
  let y : EuclideanSpace ℂ (n × k) :=
    (EuclideanSpace.equiv (n × k) ℂ).symm (hamiltonianLift H *ᵥ (fun i => x i))
  have hy : ‖y‖ ^ 2 = ∑ a : k,
      ‖(EuclideanSpace.equiv n ℂ).symm (H *ᵥ (fun j => x (j, a)))‖ ^ 2 := by
    rw [euclidean_product_column_norm_sq]
    congr 1
    funext a
    congr 2
    funext i
    exact hamiltonian_lift_action H (fun i => x i) i a
  have hsum : (∑ a : k,
      ‖(EuclideanSpace.equiv n ℂ).symm (H *ᵥ (fun j => x (j, a)))‖ ^ 2) ≤
      ∑ a : k, ‖H‖ ^ 2 * ‖(EuclideanSpace.equiv n ℂ).symm (fun j => x (j, a))‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro a _
    let z : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm (fun j => x (j, a))
    have hh := Matrix.l2_opNorm_mulVec H z
    have hh2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg H) (norm_nonneg z))).mpr hh
    simpa only [mul_pow] using hh2
  have hb : ‖y‖ ^ 2 ≤ (‖H‖ * ‖x‖) ^ 2 := by
    rw [hy]
    apply hsum.trans_eq
    rw [← Finset.mul_sum, ← euclidean_product_column_norm_sq, mul_pow]
  exact (sq_le_sq₀ (norm_nonneg y) (mul_nonneg (norm_nonneg H) (norm_nonneg x))).mp hb

theorem hamiltonian_direction_amplification {n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (H : Matrix n n ℂ) (X : Matrix (n × k) (n × k) ℂ) :
    matrixAmplification (hamiltonianDirection H) X = hamiltonianDirection (hamiltonianLift H) X := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [matrixAmplification, hamiltonianDirection, hamiltonianLift, Matrix.mul_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul, Finset.sum_ite_eq', eq_comm]

theorem hamiltonian_amplified_trace_norm_bound {n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (H : Matrix n n ℂ) (X : Matrix (n × k) (n × k) ℂ) :
    matrixTraceNorm (matrixAmplification (hamiltonianDirection H) X) ≤
      2 * ‖H‖ * matrixTraceNorm X := by
  rw [hamiltonian_direction_amplification]
  have hb := hamiltonian_direction_trace_norm_bound (hamiltonianLift (k := k) H) X
  apply hb.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hamiltonian_lift_norm_le (k := k) H) (by norm_num))
    (matrix_trace_norm_nonneg X)

theorem hamiltonian_amplified_operator_norm_bound {n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] (H : Matrix n n ℂ) :
    ‖traceImageOperator ((matrixAmplification (k := k) (hamiltonianDirection H)).restrictScalars ℝ)‖ ≤
      2 * ‖H‖ := by
  apply trace_image_operator_norm_le _ _ (mul_nonneg (by norm_num) (norm_nonneg H))
  intro X
  exact hamiltonian_amplified_trace_norm_bound H X

theorem hamiltonian_diamond_bounded {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) : DiamondBounded (hamiltonianDirection H) := by
  apply diamond_bounded_of_uniform _ (2 * ‖H‖)
  intro d
  exact hamiltonian_amplified_operator_norm_bound H

theorem hamiltonian_diamond_norm_bound {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) : allFiniteDiamondNorm (hamiltonianDirection H) ≤ 2 * ‖H‖ := by
  apply all_finite_diamond_norm_le _ (2 * ‖H‖)
  intro d
  exact hamiltonian_amplified_operator_norm_bound H

end PRA
