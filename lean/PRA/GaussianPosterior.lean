import PRA.GaussianRegressionLaw
import PRA.GaussianGainInformation

open MeasureTheory ProbabilityTheory Matrix
namespace PRA

theorem gaussian_posterior_information {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (X : Ω → ι → ℝ) (E : Ω → κ → ℝ)
    (hXm : Measurable X) (hEm : Measurable E)
    (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (H : Matrix κ ι ℝ)
    (hP : P.PosDef) (hR : R.PosDef)
    (hX : GaussianProjections mu X 0 P) (hE : GaussianProjections mu E 0 R)
    (hI : IndepFun X E mu) :
    ∀ᵐ y ∂mu.map (fun w => H*ᵥX w+E w),
      GaussianProjections (condDistrib X (fun w => H*ᵥX w+E w) mu y) id
        (((P⁻¹+Hᵀ*R⁻¹*H)⁻¹*Hᵀ*R⁻¹)*ᵥy) (P⁻¹+Hᵀ*R⁻¹*H)⁻¹ := by
  have hh := gaussian_posterior_regression mu X E hXm hEm P R H hP hR hX hE hI
  rw [regression_covariance_information P R H hP hR,
    regression_gain_information P R H hP hR] at hh
  exact hh

theorem gaussian_regression_general_joint {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (X : Ω → ι → ℝ) (E : Ω → κ → ℝ) (m : ι → ℝ)
    (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (H : Matrix κ ι ℝ)
    (hP : P.PosDef) (hR : R.PosDef)
    (hX : GaussianProjections mu X m P) (hE : GaussianProjections mu E 0 R)
    (hI : IndepFun X E mu) :
    GaussianProjections mu
      (fun w => Sum.elim (X w-regressionGain P R H*ᵥ(H*ᵥX w+E w)) (H*ᵥX w+E w))
      (Sum.elim (m-regressionGain P R H*ᵥ(H*ᵥm)) (H*ᵥm))
      (Matrix.fromBlocks (P-regressionGain P R H*H*P) 0 0 (innovationCovariance P R H)) := by
  have hc := independent_gaussian_concatenation mu X E m 0 P R hX hE hI
  have ho := gaussian_linear_image mu _ _ _ hc
    (Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 H (1 : Matrix κ κ ℝ))
  simp only [observation_vector_blocks, add_zero, observation_covariance_blocks] at ho
  have hPt : Pᵀ = P := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.isHermitian
  have hBt : (P*Hᵀ)ᵀ = H*P := by simp [Matrix.transpose_mul, hPt]
  have hVt : (innovationCovariance P R H)ᵀ = innovationCovariance P R H := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (innovation_covariance_posdef P R H hP hR).isHermitian
  have hXY : GaussianProjections mu (fun w => Sum.elim (X w) (H*ᵥX w+E w))
      (Sum.elim m (H*ᵥm))
      (Matrix.fromBlocks P (P*Hᵀ) (P*Hᵀ)ᵀ (innovationCovariance P R H)) := by
    simpa only [hBt, innovationCovariance] using ho
  have hl := gaussian_linear_image mu _ _ _ hXY
    (Matrix.fromBlocks (1 : Matrix ι ι ℝ) (-regressionGain P R H) 0 (1 : Matrix κ κ ℝ))
  rw [regression_decorrelation_blocks P (P*Hᵀ) (regressionGain P R H)
    (innovationCovariance P R H) hVt (regression_gain_innovation P R H hP hR)] at hl
  simpa only [residual_vector_blocks, hBt, Matrix.mul_assoc] using hl

theorem gaussian_posterior_general {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (X : Ω → ι → ℝ) (E : Ω → κ → ℝ)
    (hXm : Measurable X) (hEm : Measurable E) (m : ι → ℝ)
    (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (H : Matrix κ ι ℝ)
    (hP : P.PosDef) (hR : R.PosDef)
    (hX : GaussianProjections mu X m P) (hE : GaussianProjections mu E 0 R)
    (hI : IndepFun X E mu) :
    ∀ᵐ y ∂mu.map (fun w => H*ᵥX w+E w),
      GaussianProjections (condDistrib X (fun w => H*ᵥX w+E w) mu y) id
        (m+regressionGain P R H*ᵥ(y-H*ᵥm)) (P⁻¹+Hᵀ*R⁻¹*H)⁻¹ := by
  let Y := fun w => H*ᵥX w+E w
  let Z := fun w => X w-regressionGain P R H*ᵥY w
  have hYm : Measurable Y := by dsimp [Y]; fun_prop
  have hZm : Measurable Z := by dsimp [Z]; fun_prop
  have hj := gaussian_regression_general_joint mu X E m P R H hP hR hX hE hI
  have hz := (gaussian_diagonal_block_marginals mu Z Y
    (m-regressionGain P R H*ᵥ(H*ᵥm)) (H*ᵥm)
    (P-regressionGain P R H*H*P) (innovationCovariance P R H) (by simpa [Z, Y] using hj)).1
  have hi := gaussian_diagonal_blocks_independent mu Z Y hZm hYm
    (m-regressionGain P R H*ᵥ(H*ᵥm)) (H*ᵥm)
    (P-regressionGain P R H*H*P) (innovationCovariance P R H) (by simpa [Z, Y] using hj)
  have hc := conditional_shift_of_independence mu X Z Y (regressionGain P R H)
    hXm hZm hYm hi.symm (fun w => by dsimp [Z]; abel)
  haveI : IsProbabilityMeasure (mu.map Z) := isProbabilityMeasure_map hZm.aemeasurable
  filter_upwards [hc] with y hy
  rw [← hy, shifted_residual_kernel_apply]
  have ht := gaussian_translated_law (mu.map Z) (m-regressionGain P R H*ᵥ(H*ᵥm))
    (regressionGain P R H*ᵥy) (P-regressionGain P R H*H*P)
    (gaussian_vector_map_law mu Z hZm _ _ hz)
  have hm : m-regressionGain P R H*ᵥ(H*ᵥm)+regressionGain P R H*ᵥy =
      m+regressionGain P R H*ᵥ(y-H*ᵥm) := by rw [Matrix.mulVec_sub]; abel
  simpa only [hm, regression_covariance_information P R H hP hR] using ht

end PRA
