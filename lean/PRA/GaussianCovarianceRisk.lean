import PRA.GaussianMultivariateRisk
import PRA.GaussianWhitening

open MeasureTheory ProbabilityTheory Matrix Set
namespace PRA

theorem gaussian_covariance_kernel_risk {ι F : Type*}
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (mu nu : Measure (ι → ℝ)) [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (m : ι → ℝ) (R W : Matrix ι ι ℝ) (hWu : IsUnit W) (hWR : W*R*Wᵀ = 1)
    (hm : GaussianProjections mu id m R) (hn : GaussianProjections nu id (-m) R)
    (K : Kernel (ι → ℝ) F) [IsMarkovKernel K] (e : F) :
    ENNReal.ofReal (‖e‖^2)*(2*gaussianReal 0 1 (Iic (-realVectorNorm (W*ᵥm)))) ≤
      max (kernelSquareRisk mu K e) (kernelSquareRisk nu K (-e)) := by
  let f : (ι → ℝ) → (ι → ℝ) := fun x => W*ᵥx
  let g : (ι → ℝ) → (ι → ℝ) := fun x => W⁻¹*ᵥx
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hg : Measurable g := by dsimp [g]; fun_prop
  haveI : IsProbabilityMeasure (mu.map f) := isProbabilityMeasure_map hf.aemeasurable
  haveI : IsProbabilityMeasure (nu.map f) := isProbabilityMeasure_map hf.aemeasurable
  have hp : GaussianProjections (mu.map f) id (W*ᵥm) 1 := by
    simpa only [hWR] using gaussian_vector_map_law mu f hf (W*ᵥm) _
      (gaussian_linear_image mu id m R hm W)
  have hm' : GaussianProjections (nu.map f) id (-(W*ᵥm)) 1 := by
    simpa only [hWR, Matrix.mulVec_neg] using gaussian_vector_map_law nu f hf (W*ᵥ(-m)) _
      (gaussian_linear_image nu id (-m) R hn W)
  letI := hWu.invertible
  have hgf (x : ι → ℝ) : g (f x) = x := by
    dsimp only [g,f]
    rw [Matrix.mulVec_mulVec,Matrix.inv_mul_of_invertible,Matrix.one_mulVec]
  have hrisk (law : Measure (ι → ℝ)) (v : F) :
      kernelSquareRisk (law.map f) (K.comap g hg) v = kernelSquareRisk law K v := by
    rw [kernel_square_risk_map law (K.comap g hg) f hf v]
    unfold kernelSquareRisk
    simp only [Kernel.comap_apply,hgf]
  have hh := gaussian_identity_covariance_kernel_risk (mu.map f) (nu.map f) (W*ᵥm) hp hm'
    (K.comap g hg) e
  simpa only [hrisk] using hh

theorem real_vector_norm_euclidean {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    realVectorNorm x = ‖(EuclideanSpace.equiv ι ℝ).symm x‖ := by
  have hs : ‖(EuclideanSpace.equiv ι ℝ).symm x‖^2 = dotProduct x x := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  rw [realVectorNorm,← hs,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem real_vector_norm_smul {ι : Type*} [Fintype ι] (x : ι → ℝ) (c : ℝ) :
    realVectorNorm (c • x) = |c| * realVectorNorm x := by
  rw [real_vector_norm_euclidean,real_vector_norm_euclidean]
  have he : (EuclideanSpace.equiv ι ℝ).symm (c • x) =
      c • (EuclideanSpace.equiv ι ℝ).symm x := by ext i; rfl
  rw [he,norm_smul,Real.norm_eq_abs]

end PRA
