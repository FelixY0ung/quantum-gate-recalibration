import PRA.GaussianDesignConsequences

open MeasureTheory ProbabilityTheory Matrix
namespace PRA

theorem candidate_measurement_posterior_and_value {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (X : Ω → ι → ℝ) (E : Ω → Unit → ℝ)
    (hXm : Measurable X) (hEm : Measurable E) (m : ι → ℝ)
    (P : Matrix ι ι ℝ) (R : Matrix Unit Unit ℝ) (h w : ι → ℝ)
    (hP : P.PosDef) (hR : R.PosDef)
    (hX : GaussianProjections mu X m P) (hE : GaussianProjections mu E 0 R)
    (hI : IndepFun X E mu) :
    ∀ᵐ y ∂mu.map (fun z => scalarObservationMatrix h*ᵥX z+E z),
      GaussianProjections (condDistrib X (fun z => scalarObservationMatrix h*ᵥX z+E z) mu y)
        id (m+regressionGain P R (scalarObservationMatrix h)*ᵥ(y-scalarObservationMatrix h*ᵥm))
        (P-regressionGain P R (scalarObservationMatrix h)*scalarObservationMatrix h*P) ∧
      4*dotProduct w (P*ᵥw)-4*dotProduct w
        ((P-regressionGain P R (scalarObservationMatrix h)*scalarObservationMatrix h*P)*ᵥw) =
        4*(dotProduct h (P*ᵥw))^2/(R () ()+dotProduct h (P*ᵥh)) := by
  have hp := gaussian_posterior_general mu X E hXm hEm m P R
    (scalarObservationMatrix h) hP hR hX hE hI
  rw [← regression_covariance_information P R (scalarObservationMatrix h) hP hR] at hp
  filter_upwards [hp] with y hy
  exact ⟨hy,scalar_measurement_loss_variance_decrease P R h w hP hR⟩

end PRA
