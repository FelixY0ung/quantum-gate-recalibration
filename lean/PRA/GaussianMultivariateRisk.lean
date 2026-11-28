import PRA.GaussianDirectionModel
import PRA.GaussianKernelRisk

open MeasureTheory ProbabilityTheory Matrix Set
namespace PRA

theorem kernel_square_risk_map {Ω Ξ F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    (mu : Measure Ω) (K : Kernel Ξ F) (f : Ω → Ξ) (hf : Measurable f) (e : F) :
    kernelSquareRisk (mu.map f) K e = kernelSquareRisk mu (K.comap f hf) e := by
  unfold kernelSquareRisk
  rw [lintegral_map (measurable_kernel_square_loss K e) hf]
  rfl

theorem gaussian_direction_kernel_risk {ι F : Type*}
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (mu nu : Measure (ι → ℝ)) [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (q : ι → ℝ) (a : ℝ) (hq : dotProduct q q = 1) (ha : 0 ≤ a)
    (hm : GaussianProjections mu id (a • q) 1)
    (hn : GaussianProjections nu id ((-a) • q) 1)
    (K : Kernel (ι → ℝ) F) [IsMarkovKernel K] (e : F) :
    ENNReal.ofReal (‖e‖^2)*(2*gaussianReal 0 1 (Iic (-a))) ≤
      max (kernelSquareRisk mu K e) (kernelSquareRisk nu K (-e)) := by
  let rLaw := mu.map (fun x => directionResidual q*ᵥx)
  have hM : Measurable (fun x : ι → ℝ => directionResidual q*ᵥx) := by fun_prop
  haveI : IsProbabilityMeasure rLaw := isProbabilityMeasure_map hM.aemeasurable
  have hr : Measurable (directionRebuild q) := by unfold directionRebuild; fun_prop
  have hc := gaussian_direction_residual_common mu nu q a (-a) hq hm hn
  have hmu := gaussian_direction_model mu q a hq hm
  have hnu := gaussian_direction_model nu q (-a) hq hn
  rw [← hc] at hnu
  have hh := gaussian_product_kernel_risk rLaw (K.comap (directionRebuild q) hr) a ha e
  have hp := kernel_square_risk_map ((gaussianReal a 1).prod rLaw) K (directionRebuild q) hr e
  have hn' := kernel_square_risk_map ((gaussianReal (-a) 1).prod rLaw) K (directionRebuild q) hr (-e)
  rw [← hp,← hn'] at hh
  simpa only [rLaw, ← hmu, ← hnu] using hh

theorem gaussian_zero_cdf : 2*gaussianReal 0 1 (Iic (0 : ℝ)) = 1 := by
  have hh := scalar_gaussian_overlap 0 le_rfl
  simp only [neg_zero,min_self] at hh
  rw [lintegral_gaussianPDF_eq_one 0 (v := 1) (by norm_num)] at hh
  exact hh.symm

theorem same_observation_kernel_risk {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (mu : Measure Ω) [IsProbabilityMeasure mu] (K : Kernel Ω F) [IsMarkovKernel K] (e : F) :
    ENNReal.ofReal (‖e‖^2) ≤ max (kernelSquareRisk mu K e) (kernelSquareRisk mu K (-e)) := by
  simpa only [one_mul, min_self, ENNReal.ofReal_one, lintegral_one, measure_univ, mul_one,
    kernelSquareRisk] using two_point_kernel_maximum_risk mu K (fun _ => 1) (fun _ => 1)
      measurable_const measurable_const (fun _ => zero_le_one) (fun _ => zero_le_one) e

noncomputable def realVectorNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  Real.sqrt (dotProduct x x)

theorem real_vector_norm_square {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    realVectorNorm x^2 = dotProduct x x :=
  Real.sq_sqrt (Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i)))

theorem real_vector_norm_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    realVectorNorm x = 0 ↔ x = 0 := by
  have hnn : 0 ≤ dotProduct x x := Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
  rw [realVectorNorm, Real.sqrt_eq_zero hnn, dotProduct_self_eq_zero]

theorem gaussian_identity_covariance_kernel_risk {ι F : Type*}
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (mu nu : Measure (ι → ℝ)) [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (m : ι → ℝ) (hm : GaussianProjections mu id m 1) (hn : GaussianProjections nu id (-m) 1)
    (K : Kernel (ι → ℝ) F) [IsMarkovKernel K] (e : F) :
    ENNReal.ofReal (‖e‖^2)*(2*gaussianReal 0 1 (Iic (-realVectorNorm m))) ≤
      max (kernelSquareRisk mu K e) (kernelSquareRisk nu K (-e)) := by
  by_cases hz : m = 0
  · have hsame : mu = nu := by
      apply finite_vector_measure_ext
      intro a
      have hp := hm.law a
      have hn' := hn.law a
      simp only [hz,neg_zero] at hp hn'
      exact hp.trans hn'.symm
    simpa only [hz, realVectorNorm, dotProduct_zero, Real.sqrt_zero, neg_zero,
      gaussian_zero_cdf, mul_one, hsame] using same_observation_kernel_risk mu K e
  · let a := realVectorNorm m
    have hane : a ≠ 0 := (real_vector_norm_zero_iff m).not.2 hz
    have ha : 0 < a := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hane)
    let q := a⁻¹ • m
    have hsq : a^2 = dotProduct m m := real_vector_norm_square m
    have hq : dotProduct q q = 1 := by
      simp only [q, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← hsq]
      field_simp
      ring
    have hmean : a • q = m := by simp [q, smul_smul, ha.ne']
    have hneg : (-a) • q = -m := by rw [neg_smul,hmean]
    exact gaussian_direction_kernel_risk mu nu q a hq ha.le
      (by simpa only [hmean] using hm) (by simpa only [hneg] using hn) K e

end PRA
