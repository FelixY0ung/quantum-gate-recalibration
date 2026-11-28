import PRA.GaussianQuadraticRisk

open Matrix MeasureTheory
namespace PRA

theorem covariance_information_update {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (P : Matrix n n ℝ) (R : Matrix m m ℝ) (H : Matrix m n ℝ)
    (hP : IsUnit P) (hR : IsUnit R) (hI : IsUnit (R+H*P*Hᵀ)) :
    (P⁻¹+Hᵀ*R⁻¹*H)⁻¹ = P-P*Hᵀ*(R+H*P*Hᵀ)⁻¹*H*P := by
  letI := hP.invertible
  letI := hR.invertible
  have hh := Matrix.add_mul_mul_inv_eq_sub P⁻¹ Hᵀ R⁻¹ H
    (isUnit_nonsing_inv_iff.2 hP) (isUnit_nonsing_inv_iff.2 hR)
    (by simpa only [inv_inv_of_invertible] using hI)
  simpa only [inv_inv_of_invertible] using hh

theorem schur_marginal_covariance {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    [Invertible D] [Invertible (Matrix.fromBlocks A B C D)] :
    (Matrix.fromBlocks A B C D)⁻¹.submatrix Sum.inl Sum.inl =
      (A-B*D⁻¹*C)⁻¹ := by
  letI := Matrix.invertibleOfFromBlocks₂₂Invertible A B C D
  have hh := Matrix.invOf_fromBlocks₂₂_eq A B C D
  simp only [Matrix.invOf_eq_nonsing_inv] at hh
  rw [hh]
  rfl

def cumulativeInformation {E : Type*} [AddMonoid E] (initial : E) (batch : ℕ → E) : ℕ → E
  | 0 => initial
  | k+1 => cumulativeInformation initial batch k+batch k

theorem sequential_information_equals_batch {E : Type*} [AddCommMonoid E]
    (initial : E) (batch : ℕ → E) (k : ℕ) :
    cumulativeInformation initial batch k = initial+∑ j ∈ Finset.range k, batch j := by
  induction k with
  | zero => simp [cumulativeInformation]
  | succ k hk => simp [cumulativeInformation, hk, Finset.sum_range_succ, add_assoc]

theorem gaussian_gate_variance {Ω n m : Type*} [MeasurableSpace Ω]
    [Fintype n] [Fintype m] (mu : Measure Ω) [IsProbabilityMeasure mu]
    (X : Ω → n → ℝ) (mean : n → ℝ) (P : Matrix n n ℝ)
    (h : GaussianProjections mu X mean P) (B : Matrix m n ℝ) :
    (∫ w, finiteQuadratic (Bᵀ*B) (X w-mean) ∂mu) = Matrix.trace (B*P*Bᵀ) := by
  rw [gaussian_quadratic_risk mu X mean P h (Bᵀ*B) mean, sub_self]
  simp only [finiteQuadratic, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]

end PRA
