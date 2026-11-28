import PRA.AveragedGaussianRisk

open MeasureTheory ProbabilityTheory Matrix Set
namespace PRA

noncomputable def covarianceRootWhitening {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (hR : R.PosDef) : Matrix ι ι ℝ := hR.posSemidef.sqrt⁻¹

theorem covariance_root_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (hR : R.PosDef) : IsUnit hR.posSemidef.sqrt :=
  (isUnit_pow_iff (by norm_num : (2 : ℕ) ≠ 0)).1
    (by rw [pow_two,hR.posSemidef.sqrt_mul_self]; exact hR.isUnit)

theorem covariance_root_whitening_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (hR : R.PosDef) : IsUnit (covarianceRootWhitening R hR) :=
  isUnit_nonsing_inv_iff.2 (covariance_root_unit R hR)

theorem covariance_root_whitens {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (hR : R.PosDef) :
    covarianceRootWhitening R hR*R*(covarianceRootWhitening R hR)ᵀ = 1 := by
  let S := hR.posSemidef.sqrt
  haveI := (covariance_root_unit R hR).invertible
  have ht : Sᵀ = S := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR.posSemidef.posSemidef_sqrt.isHermitian
  change S⁻¹*R*(S⁻¹)ᵀ = 1
  rw [Matrix.transpose_nonsing_inv,ht,← hR.posSemidef.sqrt_mul_self,← Matrix.mul_assoc,
    Matrix.inv_mul_of_invertible,Matrix.one_mul,Matrix.mul_inv_of_invertible]

theorem canonical_finite_diagnostic_risk {E ι F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (A : E →L[ℝ] EuclideanSpace ℝ ι) (B : E →L[ℝ] F)
    (R : Matrix ι ι ℝ) (hR : R.PosDef) (rho t : ℝ) (N : ℕ)
    (hrho : 0 ≤ rho) (ht : 0 ≤ t) (hN : 1 ≤ N)
    (laws : E → Measure (ι → ℝ))
    (hprob : ∀ s, ‖s‖ ≤ rho → IsProbabilityMeasure (laws s))
    (hgauss : ∀ s, ‖s‖ ≤ rho →
      GaussianProjections (laws s) id (fun i => A s i) ((N : ℝ)⁻¹ • R))
    (K : Kernel (ι → ℝ) F) [IsMarkovKernel K] :
    ENNReal.ofReal ((sSup (finiteResponses A B
      (euclideanMatrixMap (covarianceRootWhitening R hR)) rho t (Real.sqrt (N : ℝ))))^2)*
      (2*gaussianReal 0 1 (Iic (-t))) ≤ worstKernelRisk laws K B rho := by
  apply averaged_gaussian_worst_risk_lower_bound A B R (covarianceRootWhitening R hR)
    (covariance_root_whitening_unit R hR) (covariance_root_whitens R hR)
    rho t N hrho ht _ laws hprob hgauss K
  exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 1) hN)

end PRA
