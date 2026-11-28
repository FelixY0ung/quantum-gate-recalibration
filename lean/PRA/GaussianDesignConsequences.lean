import PRA.GaussianPosterior

open MeasureTheory ProbabilityTheory Matrix
namespace PRA

theorem posterior_gate_weighted_risk {Ω ι κ τ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (X : Ω → ι → ℝ) (E : Ω → κ → ℝ)
    (hXm : Measurable X) (hEm : Measurable E)
    (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (H : Matrix κ ι ℝ)
    (hP : P.PosDef) (hR : R.PosDef)
    (hX : GaussianProjections mu X 0 P) (hE : GaussianProjections mu E 0 R)
    (hI : IndepFun X E mu) (B : Matrix τ ι ℝ) :
    ∀ᵐ y ∂mu.map (fun w => H*ᵥX w+E w),
      (∫ x, finiteQuadratic (Bᵀ*B)
        (x-((P⁻¹+Hᵀ*R⁻¹*H)⁻¹*Hᵀ*R⁻¹)*ᵥy)
        ∂condDistrib X (fun w => H*ᵥX w+E w) mu y) =
        Matrix.trace (B*(P⁻¹+Hᵀ*R⁻¹*H)⁻¹*Bᵀ) := by
  filter_upwards [gaussian_posterior_information mu X E hXm hEm P R H hP hR hX hE hI]
    with y hy
  exact gaussian_gate_variance _ id _ _ hy B

theorem posterior_corrected_risk_from_observations {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (X : Ω → ι → ℝ) (E : Ω → κ → ℝ)
    (hXm : Measurable X) (hEm : Measurable E)
    (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (H : Matrix κ ι ℝ)
    (hP : P.PosDef) (hR : R.PosDef)
    (hX : GaussianProjections mu X 0 P) (hE : GaussianProjections mu E 0 R)
    (hI : IndepFun X E mu) (W : Matrix ι ι ℝ) (c : (κ → ℝ) → ι → ℝ) :
    ∀ᵐ y ∂mu.map (fun w => H*ᵥX w+E w),
      (∫ x, finiteQuadratic W (x-c y) ∂condDistrib X (fun w => H*ᵥX w+E w) mu y) =
        finiteQuadratic W (((P⁻¹+Hᵀ*R⁻¹*H)⁻¹*Hᵀ*R⁻¹)*ᵥy-c y)+
          Matrix.trace (W*(P⁻¹+Hᵀ*R⁻¹*H)⁻¹) := by
  filter_upwards [gaussian_posterior_information mu X E hXm hEm P R H hP hR hX hE hI]
    with y hy
  exact gaussian_quadratic_risk _ id _ _ hy W (c y)

def scalarObservationMatrix {ι : Type*} (h : ι → ℝ) : Matrix Unit ι ℝ := fun _ i => h i

theorem scalar_measurement_covariance_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (R : Matrix Unit Unit ℝ) (h : ι → ℝ)
    (hP : P.PosDef) (hR : R.PosDef) (w : ι → ℝ) :
    (P-regressionGain P R (scalarObservationMatrix h)*
      (scalarObservationMatrix h)*P)*ᵥw =
      P*ᵥw-(dotProduct h (P*ᵥw)/(R () ()+dotProduct h (P*ᵥh))) • (P*ᵥh) := by
  let H := scalarObservationMatrix h
  let K := regressionGain P R H
  let den := R () ()+dotProduct h (P*ᵥh)
  have hv : innovationCovariance P R H () () = den := by
    simp only [innovationCovariance, Matrix.add_apply, Matrix.mul_apply, H,
      Matrix.transpose_apply, scalarObservationMatrix, den, dotProduct, Matrix.mulVec, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    rw [add_comm, Finset.sum_comm]
  have hden : 0 < den := by
    have hh := (innovation_covariance_posdef P R H hP hR).2 (Pi.single () 1)
      (by simp)
    simpa only [← Pi.single_star, star_one, Matrix.mulVec_single_one,
      single_dotProduct, one_mul, Matrix.transpose_apply, hv] using hh
  have hK (i : ι) : K i () = (P*ᵥh) i/den := by
    have hh := congrArg (fun M : Matrix ι Unit ℝ => M i ())
      (regression_gain_innovation P R H hP hR)
    have hh' : K i ()*den = (P*ᵥh) i := by
      simpa only [Matrix.mul_apply, Fintype.sum_unique, hv, H, scalarObservationMatrix, Matrix.transpose_apply,
        Matrix.mulVec, dotProduct] using hh
    exact (eq_div_iff hden.ne').2 hh'
  change (P-K*H*P)*ᵥw = _
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  ext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, H, scalarObservationMatrix, Pi.smul_apply, smul_eq_mul, hK]
  dsimp only [den, dotProduct, Matrix.mulVec]
  ring

theorem scalar_measurement_loss_variance_decrease {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (R : Matrix Unit Unit ℝ) (h w : ι → ℝ)
    (hP : P.PosDef) (hR : R.PosDef) :
    4*dotProduct w (P*ᵥw)-
      4*dotProduct w ((P-regressionGain P R (scalarObservationMatrix h)*
        (scalarObservationMatrix h)*P)*ᵥw) =
      4*(dotProduct h (P*ᵥw))^2/(R () ()+dotProduct h (P*ᵥh)) := by
  have hsym : dotProduct w (P*ᵥh) = dotProduct h (P*ᵥw) := by
    have ht : Pᵀ = P := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hP.isHermitian
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, ht, dotProduct_comm]
  rw [scalar_measurement_covariance_action P R h hP hR w,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hsym]
  ring

end PRA
