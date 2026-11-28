import PRA.GaussianLinearImage

open MeasureTheory Matrix
namespace PRA

theorem positive_covariance_whitener {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (hR : R.PosDef) :
    ∃ W : Matrix ι ι ℝ, IsUnit W ∧ W*R*Wᵀ = 1 := by
  let S := hR.posSemidef.sqrt
  have hSS : S*S = R := hR.posSemidef.sqrt_mul_self
  have hSu : IsUnit S := (isUnit_pow_iff (by norm_num : (2 : ℕ) ≠ 0)).1
    (by rw [pow_two, hSS]; exact hR.isUnit)
  letI := hSu.invertible
  have ht : Sᵀ = S := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR.posSemidef.posSemidef_sqrt.isHermitian
  refine ⟨S⁻¹,isUnit_nonsing_inv_iff.2 hSu,?_⟩
  rw [Matrix.transpose_nonsing_inv, ht, ← hSS, ← Matrix.mul_assoc,
    Matrix.inv_mul_of_invertible, Matrix.one_mul, Matrix.mul_inv_of_invertible]

theorem gaussian_whitening_from_covariance {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι]
    (mu : Measure Ω) (X : Ω → ι → ℝ) (m : ι → ℝ) (R : Matrix ι ι ℝ)
    (hR : R.PosDef) (h : GaussianProjections mu X m R) :
    ∃ W : Matrix ι ι ℝ, IsUnit W ∧ W*R*Wᵀ = 1 ∧
      GaussianProjections mu (fun w => W*ᵥX w) (W*ᵥm) 1 := by
  obtain ⟨W,hWu,hWR⟩ := positive_covariance_whitener R hR
  exact ⟨W,hWu,hWR,by simpa only [hWR] using gaussian_linear_image mu X m R h W⟩

end PRA
