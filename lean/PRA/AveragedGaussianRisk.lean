import PRA.FiniteGaussianRisk

open MeasureTheory ProbabilityTheory Matrix Set
namespace PRA

theorem scaled_whitener_covariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R W : Matrix ι ι ℝ) (hWR : W*R*Wᵀ = 1) (N : ℝ) (hN : 0 < N) :
    (Real.sqrt N • W)*(N⁻¹ • R)*(Real.sqrt N • W)ᵀ = 1 := by
  have hs : Real.sqrt N*(N⁻¹*Real.sqrt N) = 1 := by
    have hsq := Real.sq_sqrt hN.le
    field_simp [hN.ne']
  simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hWR,hs,one_smul]

theorem scaled_whitener_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (hW : IsUnit W) (N : ℝ) (hN : 0 < N) :
    IsUnit (Real.sqrt N • W) := by
  have hc : IsUnit (Real.sqrt N : ℝ) := isUnit_iff_ne_zero.2
    (Real.sqrt_pos.2 hN).ne'
  apply (Matrix.isUnit_iff_isUnit_det _).2
  rw [Matrix.det_smul]
  exact (hc.pow _).mul ((Matrix.isUnit_iff_isUnit_det W).1 hW)

theorem euclidean_matrix_map_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    euclideanMatrixMap (c • W) x = c • euclideanMatrixMap W x := by
  change (WithLp.equiv 2 (ι → ℝ)).symm ((c • W)*ᵥ(WithLp.equiv 2 (ι → ℝ)) x) =
    c • (WithLp.equiv 2 (ι → ℝ)).symm (W*ᵥ(WithLp.equiv 2 (ι → ℝ)) x)
  rw [Matrix.smul_mulVec_assoc]
  rfl

theorem averaged_gaussian_worst_risk_lower_bound {E ι F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (A : E →L[ℝ] EuclideanSpace ℝ ι) (B : E →L[ℝ] F)
    (R W : Matrix ι ι ℝ) (hWu : IsUnit W) (hWR : W*R*Wᵀ = 1)
    (rho t N : ℝ) (hrho : 0 ≤ rho) (ht : 0 ≤ t) (hN : 0 < N)
    (laws : E → Measure (ι → ℝ))
    (hprob : ∀ s, ‖s‖ ≤ rho → IsProbabilityMeasure (laws s))
    (hgauss : ∀ s, ‖s‖ ≤ rho →
      GaussianProjections (laws s) id (fun i => A s i) (N⁻¹ • R))
    (K : Kernel (ι → ℝ) F) [IsMarkovKernel K] :
    ENNReal.ofReal ((sSup (finiteResponses A B (euclideanMatrixMap W) rho t (Real.sqrt N)))^2)*
      (2*gaussianReal 0 1 (Iic (-t))) ≤ worstKernelRisk laws K B rho := by
  have hh := finite_gaussian_worst_risk_lower_bound A B (N⁻¹ • R) (Real.sqrt N • W)
    (scaled_whitener_unit W hWu N hN) (scaled_whitener_covariance R W hWR N hN)
    rho t hrho ht laws hprob hgauss K
  have hs : finiteResponses A B (euclideanMatrixMap (Real.sqrt N • W)) rho t 1 =
      finiteResponses A B (euclideanMatrixMap W) rho t (Real.sqrt N) := by
    ext v
    simp only [finiteResponses,mem_setOf_eq,euclidean_matrix_map_smul,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg N),one_mul]
  rwa [hs] at hh

end PRA
