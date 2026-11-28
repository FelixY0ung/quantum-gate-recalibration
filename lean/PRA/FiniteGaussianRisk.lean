import PRA.GaussianCovarianceRisk
import PRA.FiniteAmbiguityMaximum

open MeasureTheory ProbabilityTheory Matrix Set
namespace PRA

noncomputable def euclideanMatrixMap {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := W.toEuclideanLin.toContinuousLinearMap

theorem matrix_whitened_euclidean_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    realVectorNorm (W*ᵥfun i => x i) = ‖euclideanMatrixMap W x‖ := by
  rw [real_vector_norm_euclidean]
  rfl

noncomputable def worstKernelRisk {E ι F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace (ι → ℝ)] [NormedAddCommGroup F] [MeasurableSpace F]
    (laws : E → Measure (ι → ℝ)) (K : Kernel (ι → ℝ) F) (B : E → F) (rho : ℝ) : ENNReal :=
  ⨆ s : Metric.closedBall (0 : E) rho, kernelSquareRisk (laws s) K (B s)

theorem finite_gaussian_worst_risk_lower_bound {E ι F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (A : E →L[ℝ] EuclideanSpace ℝ ι) (B : E →L[ℝ] F)
    (R W : Matrix ι ι ℝ) (hWu : IsUnit W) (hWR : W*R*Wᵀ = 1)
    (rho t : ℝ) (hrho : 0 ≤ rho) (ht : 0 ≤ t)
    (laws : E → Measure (ι → ℝ))
    (hprob : ∀ s, ‖s‖ ≤ rho → IsProbabilityMeasure (laws s))
    (hgauss : ∀ s, ‖s‖ ≤ rho → GaussianProjections (laws s) id (fun i => A s i) R)
    (K : Kernel (ι → ℝ) F) [IsMarkovKernel K] :
    ENNReal.ofReal ((sSup (finiteResponses A B (euclideanMatrixMap W) rho t 1))^2)*
      (2*gaussianReal 0 1 (Iic (-t))) ≤ worstKernelRisk laws K B rho := by
  obtain ⟨s,hs,hwhite,homega⟩ := finite_ambiguity_maximum_exists A B
    (euclideanMatrixMap W) rho t 1 hrho ht
  have hsn : ‖-s‖ ≤ rho := by simpa only [norm_neg] using hs
  haveI := hprob s hs
  haveI := hprob (-s) hsn
  have hp := hgauss s hs
  have hn : GaussianProjections (laws (-s)) id (-(fun i => A s i)) R := by
    simpa only [map_neg,Pi.neg_apply] using hgauss (-s) hsn
  have hh := gaussian_covariance_kernel_risk (laws s) (laws (-s)) (fun i => A s i)
    R W hWu hWR hp hn K (B s)
  have hsep : realVectorNorm (W*ᵥfun i => A s i) ≤ t := by
    rw [matrix_whitened_euclidean_norm]
    simpa only [one_mul] using hwhite
  have htail : gaussianReal 0 1 (Iic (-t)) ≤
      gaussianReal 0 1 (Iic (-realVectorNorm (W*ᵥfun i => A s i))) :=
    measure_mono (Iic_subset_Iic.mpr (neg_le_neg hsep))
  have hb : max (kernelSquareRisk (laws s) K (B s))
      (kernelSquareRisk (laws (-s)) K (-B s)) ≤ worstKernelRisk laws K B rho := by
    apply max_le
    · exact le_iSup_of_le ⟨s,by simpa using hs⟩ le_rfl
    · have hh' : kernelSquareRisk (laws (-s)) K (-B s) =
          kernelSquareRisk (laws (-s)) K (B (-s)) := by rw [map_neg]
      rw [hh']
      exact le_iSup_of_le ⟨-s,by simpa using hsn⟩ le_rfl
  rw [homega]
  exact (mul_le_mul_left' (mul_le_mul_left' htail 2) _).trans (hh.trans hb)

end PRA
