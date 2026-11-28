import PRA.GaussianRegressionAlgebra

open Matrix
namespace PRA

theorem regression_gain_information {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (H : Matrix κ ι ℝ)
    (hP : P.PosDef) (hR : R.PosDef) :
    regressionGain P R H = (P⁻¹+Hᵀ*R⁻¹*H)⁻¹*Hᵀ*R⁻¹ := by
  let K := regressionGain P R H
  have hKV := regression_gain_innovation P R H hP hR
  change K*(H*P*Hᵀ+R) = P*Hᵀ at hKV
  have hKR : K*R = P*Hᵀ-K*H*P*Hᵀ := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at hKV
    exact eq_sub_of_add_eq' hKV
  letI := hR.isUnit.invertible
  rw [← regression_covariance_information P R H hP hR]
  change K = (P-K*H*P)*Hᵀ*R⁻¹
  rw [Matrix.sub_mul, ← hKR]
  exact (Matrix.mul_inv_cancel_right_of_invertible R K).symm

end PRA
