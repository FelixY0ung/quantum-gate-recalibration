import PRA.GaussianConcatenation
import PRA.GaussianDiagonalBlocks
import PRA.GaussianLinearImage
import PRA.GaussianRegressionAlgebra
import PRA.GaussianTranslation
import PRA.IndependentShiftConditioning

open MeasureTheory ProbabilityTheory Matrix
namespace PRA

theorem observation_vector_blocks {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H : Matrix κ ι ℝ) (x : ι → ℝ) (e : κ → ℝ) :
    (Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 H (1 : Matrix κ κ ℝ))*ᵥSum.elim x e =
      Sum.elim x (H*ᵥx+e) := by
  simp [Matrix.fromBlocks_mulVec, Function.comp_def]

theorem residual_vector_blocks {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (K : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    (Matrix.fromBlocks (1 : Matrix ι ι ℝ) (-K) 0 (1 : Matrix κ κ ℝ))*ᵥSum.elim x y =
      Sum.elim (x-K*ᵥy) y := by
  simp [Matrix.fromBlocks_mulVec, Function.comp_def, Matrix.neg_mulVec, sub_eq_add_neg]

theorem gaussian_observation_joint {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (X : Ω → ι → ℝ) (E : Ω → κ → ℝ)
    (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (H : Matrix κ ι ℝ)
    (hX : GaussianProjections mu X 0 P) (hE : GaussianProjections mu E 0 R)
    (hI : IndepFun X E mu) :
    GaussianProjections mu (fun w => Sum.elim (X w) (H*ᵥX w+E w)) 0
      (Matrix.fromBlocks P (P*Hᵀ) (H*P) (innovationCovariance P R H)) := by
  have hh := independent_gaussian_concatenation mu X E 0 0 P R hX hE hI
  have hz : Sum.elim (0 : ι → ℝ) (0 : κ → ℝ) = (0 : ι ⊕ κ → ℝ) := by
    ext i
    cases i <;> rfl
  rw [hz] at hh
  have hl := gaussian_linear_image mu _ 0 _ hh
    (Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 H (1 : Matrix κ κ ℝ))
  simpa only [observation_vector_blocks, Matrix.mulVec_zero, observation_covariance_blocks,
    innovationCovariance] using hl

theorem gaussian_regression_residual_joint {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (X : Ω → ι → ℝ) (E : Ω → κ → ℝ)
    (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (H : Matrix κ ι ℝ)
    (hP : P.PosDef) (hR : R.PosDef)
    (hX : GaussianProjections mu X 0 P) (hE : GaussianProjections mu E 0 R)
    (hI : IndepFun X E mu) :
    GaussianProjections mu
      (fun w => Sum.elim (X w-regressionGain P R H*ᵥ(H*ᵥX w+E w)) (H*ᵥX w+E w)) 0
      (Matrix.fromBlocks (P-regressionGain P R H*H*P) 0 0 (innovationCovariance P R H)) := by
  have hPt : Pᵀ = P := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.isHermitian
  have hBt : (P*Hᵀ)ᵀ = H*P := by simp [Matrix.transpose_mul, hPt]
  have hVt : (innovationCovariance P R H)ᵀ = innovationCovariance P R H := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (innovation_covariance_posdef P R H hP hR).isHermitian
  have hXY : GaussianProjections mu (fun w => Sum.elim (X w) (H*ᵥX w+E w)) 0
      (Matrix.fromBlocks P (P*Hᵀ) (P*Hᵀ)ᵀ (innovationCovariance P R H)) := by
    simpa only [hBt] using gaussian_observation_joint mu X E P R H hX hE hI
  have hl := gaussian_linear_image mu _ 0 _ hXY
    (Matrix.fromBlocks (1 : Matrix ι ι ℝ) (-regressionGain P R H) 0 (1 : Matrix κ κ ℝ))
  rw [regression_decorrelation_blocks P (P*Hᵀ) (regressionGain P R H)
    (innovationCovariance P R H) hVt (regression_gain_innovation P R H hP hR)] at hl
  simpa only [residual_vector_blocks, Matrix.mulVec_zero, hBt, Matrix.mul_assoc] using hl

theorem gaussian_posterior_regression {Ω ι κ : Type*} [MeasurableSpace Ω]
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
        (regressionGain P R H*ᵥy) (P-regressionGain P R H*H*P) := by
  let Y := fun w => H*ᵥX w+E w
  let Z := fun w => X w-regressionGain P R H*ᵥY w
  have hYm : Measurable Y := by dsimp [Y]; fun_prop
  have hZm : Measurable Z := by dsimp [Z]; fun_prop
  have hj := gaussian_regression_residual_joint mu X E P R H hP hR hX hE hI
  have hz := (gaussian_diagonal_block_marginals mu Z Y 0 0
    (P-regressionGain P R H*H*P) (innovationCovariance P R H) (by simpa [Z, Y] using hj)).1
  have hi := gaussian_diagonal_blocks_independent mu Z Y hZm hYm 0 0
    (P-regressionGain P R H*H*P) (innovationCovariance P R H) (by simpa [Z, Y] using hj)
  have hc := conditional_shift_of_independence mu X Z Y (regressionGain P R H)
    hXm hZm hYm hi.symm (fun w => by dsimp [Z]; abel)
  haveI : IsProbabilityMeasure (mu.map Z) := isProbabilityMeasure_map hZm.aemeasurable
  filter_upwards [hc] with y hy
  rw [← hy, shifted_residual_kernel_apply]
  simpa only [zero_add] using gaussian_translated_law (mu.map Z) 0
    (regressionGain P R H*ᵥy) (P-regressionGain P R H*H*P)
    (gaussian_vector_map_law mu Z hZm 0 _ hz)

end PRA
