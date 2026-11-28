import PRA.MatrixTraceMultiplication

open Matrix
open scoped Matrix.L2OpNorm
namespace PRA

theorem euclidean_sum_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (v : EuclideanSpace ℂ (m ⊕ n)) :
    ‖v‖ ^ 2 =
      ‖(EuclideanSpace.equiv m ℂ).symm (fun i => v (Sum.inl i))‖ ^ 2 +
      ‖(EuclideanSpace.equiv n ℂ).symm (fun i => v (Sum.inr i))‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Equiv.symm_apply_apply]
  rfl

theorem euclidean_sum_elim_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (x : m → ℂ) (y : n → ℂ) :
    ‖(EuclideanSpace.equiv (m ⊕ n) ℂ).symm (Sum.elim x y)‖ ^ 2 =
      ‖(EuclideanSpace.equiv m ℂ).symm x‖ ^ 2 +
      ‖(EuclideanSpace.equiv n ℂ).symm y‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  rfl

theorem matrix_operator_norm_le_of_action {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ x : EuclideanSpace ℂ n,
      ‖(EuclideanSpace.equiv m ℂ).symm (A *ᵥ (fun i => x i))‖ ≤ r * ‖x‖) : ‖A‖ ≤ r := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  exact h x

theorem block_diagonal_operator_norm_le {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (D : Matrix n n ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hA : ‖A‖ ≤ r) (hD : ‖D‖ ≤ r) :
    ‖Matrix.fromBlocks A 0 0 D‖ ≤ r := by
  apply matrix_operator_norm_le_of_action _ r hr
  intro x
  let xl : EuclideanSpace ℂ m := (EuclideanSpace.equiv m ℂ).symm (fun i => x (Sum.inl i))
  let xr : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm (fun i => x (Sum.inr i))
  have hAl := (Matrix.l2_opNorm_mulVec A xl).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg xl))
  have hDr := (Matrix.l2_opNorm_mulVec D xr).trans
    (mul_le_mul_of_nonneg_right hD (norm_nonneg xr))
  have hsq := euclidean_sum_norm_sq x
  change ‖x‖ ^ 2 = ‖xl‖ ^ 2 + ‖xr‖ ^ 2 at hsq
  rw [Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, zero_add, add_zero]
  have hy := euclidean_sum_elim_norm_sq (A *ᵥ (fun i => x (Sum.inl i)))
    (D *ᵥ (fun i => x (Sum.inr i)))
  have hAl2 := sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg xl)) |>.mpr hAl
  have hDr2 := sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg xr)) |>.mpr hDr
  have hbound :
      ‖(EuclideanSpace.equiv (m ⊕ n) ℂ).symm
        (Sum.elim (A *ᵥ (fun i => x (Sum.inl i)))
          (D *ᵥ (fun i => x (Sum.inr i))))‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
    calc
      _ = _ := hy
      _ ≤ (r * ‖xl‖) ^ 2 + (r * ‖xr‖) ^ 2 := add_le_add hAl2 hDr2
      _ = (r * ‖x‖) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, ← mul_add, ← hsq]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg x))).mp hbound

end PRA
