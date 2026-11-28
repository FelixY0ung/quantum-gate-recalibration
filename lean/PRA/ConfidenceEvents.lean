import PRA.ObservationBound

open MeasureTheory Set
namespace PRA

theorem simultaneous_coverage_failure_bound
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (good : ι → Set Ω) (delta : ι → ENNReal)
    (h : ∀ i, μ (good i)ᶜ ≤ delta i) :
    μ (⋂ i, good i)ᶜ ≤ ∑ i, delta i := by
  rw [compl_iInter]
  have hu := measure_iUnion_le (μ := μ) (fun i => (good i)ᶜ)
  exact hu.trans (by simpa only [tsum_fintype] using ENNReal.tsum_le_tsum h)

theorem joint_risk_from_simultaneous_intervals
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (good : ι → Set Ω) (deploy : Set Ω)
    (loss upper : Ω → ℝ) (delta : ι → ENNReal) (budget : ENNReal)
    (h : ∀ i, μ (good i)ᶜ ≤ delta i) (hbudget : ∑ i, delta i ≤ budget)
    (hvalid : ∀ ω ∈ ⋂ i, good i, loss ω ≤ upper ω)
    (hdeploy : ∀ ω ∈ deploy, upper ω < 0) :
    μ {ω | ω ∈ deploy ∧ 0 ≤ loss ω} ≤ budget := by
  exact joint_risk_bound μ (⋂ i, good i) deploy loss upper budget
    ((simultaneous_coverage_failure_bound μ good delta h).trans hbudget) hvalid hdeploy

end PRA
