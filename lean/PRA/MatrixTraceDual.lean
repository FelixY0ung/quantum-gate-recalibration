import Mathlib

open Matrix
open scoped Matrix.L2OpNorm
namespace PRA

section
variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def matrixTracePair (X : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] ℝ :=
  ({ toFun := fun M => (trace (X*M)).re
     map_add' := by intro A B; simp [Matrix.mul_add]
     map_smul' := by intro r M; simp [Matrix.mul_smul, Complex.real_smul] } :
       Matrix n n ℂ →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp] theorem matrix_trace_pair_apply (X M : Matrix n n ℂ) :
    matrixTracePair X M = (trace (X*M)).re := rfl

noncomputable def matrixTraceNorm (X : Matrix n n ℂ) : ℝ := ‖matrixTracePair X‖

theorem matrix_operator_entry_bound (M : Matrix n n ℂ) (i j : n) :
    ‖M i j‖ ≤ ‖M‖ := by
  let e : EuclideanSpace ℂ n := EuclideanSpace.single j 1
  have hh := (PiLp.norm_apply_le
    ((EuclideanSpace.equiv n ℂ).symm (M*ᵥ ⇑e)) i).trans (Matrix.l2_opNorm_mulVec M e)
  have he : M*ᵥ ⇑e = Mᵀ j := by
    change M*ᵥ Pi.single j 1 = Mᵀ j
    exact Matrix.mulVec_single_one M j
  rw [he] at hh
  change ‖M i j‖ ≤ ‖M‖*‖e‖ at hh
  simpa only [e, EuclideanSpace.norm_single, norm_one, mul_one] using hh

theorem unitary_conjugate_operator_norm (U : unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    ‖(star (U : Matrix n n ℂ))*M*(U : Matrix n n ℂ)‖ = ‖M‖ := by
  change ‖((star U : unitaryGroup n ℂ) : Matrix n n ℂ)*M*(U : Matrix n n ℂ)‖ = ‖M‖
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

theorem hermitian_trace_pair_spectral (X M : Matrix n n ℂ) (hX : X.IsHermitian) :
    (trace (X*M)).re = ∑ i, hX.eigenvalues i*
      (((star (hX.eigenvectorUnitary : Matrix n n ℂ))*M*
        (hX.eigenvectorUnitary : Matrix n n ℂ)) i i).re := by
  have ht : trace (X*M) = trace (diagonal (RCLike.ofReal ∘ hX.eigenvalues)*
      ((star (hX.eigenvectorUnitary : Matrix n n ℂ))*M*
        (hX.eigenvectorUnitary : Matrix n n ℂ))) := by
    conv_lhs => rw [hX.spectral_theorem]
    calc
      _ = trace ((hX.eigenvectorUnitary : Matrix n n ℂ)*
          (diagonal (RCLike.ofReal ∘ hX.eigenvalues)*
            ((star (hX.eigenvectorUnitary : Matrix n n ℂ))*M))) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
  rw [ht]
  simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.mul_re]

theorem hermitian_trace_pair_bound (X M : Matrix n n ℂ) (hX : X.IsHermitian) :
    |(trace (X*M)).re| ≤ (∑ i, |hX.eigenvalues i|)*‖M‖ := by
  rw [hermitian_trace_pair_spectral X M hX]
  calc
    _ ≤ ∑ i, |hX.eigenvalues i|
        *|(((star (hX.eigenvectorUnitary : Matrix n n ℂ))*M*
          (hX.eigenvectorUnitary : Matrix n n ℂ)) i i).re| := by
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
        (fun i => hX.eigenvalues i*
          (((star (hX.eigenvectorUnitary : Matrix n n ℂ))*M*
            (hX.eigenvectorUnitary : Matrix n n ℂ)) i i).re) Finset.univ
    _ ≤ ∑ i, |hX.eigenvalues i| * ‖M‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (Complex.abs_re_le_norm _).trans ((matrix_operator_entry_bound _ i i).trans_eq
        (unitary_conjugate_operator_norm hX.eigenvectorUnitary M))
    _ = _ := by rw [Finset.sum_mul]

end
end PRA
