import Mathlib

open Set MeasureTheory Filter
open scoped Topology
namespace PRA
section
variable {X A : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {mu : Measure ℝ} [NoAtoms mu]

theorem continuousAt_cutoff_integral (G : X → ℝ → A) (upper : X → ℝ) (x0 : X)
    (bound : ℝ → ℝ)
    (hmeas : ∀ x, AEStronglyMeasurable (G x) mu)
    (hbound : ∀ x, ∀ᵐ s ∂mu, ‖G x s‖ ≤ bound s)
    (hint : Integrable bound mu)
    (hcont : ∀ s, ContinuousAt (fun x => G x s) x0)
    (hupper : ContinuousAt upper x0) :
    ContinuousAt (fun x => ∫ s in Iic (upper x), G x s ∂mu) x0 := by
  have hmeas' : ∀ x, AEStronglyMeasurable ((Iic (upper x)).indicator (G x)) mu :=
    fun x => (hmeas x).indicator measurableSet_Iic
  have hb' : ∀ x, ∀ᵐ s ∂mu, ‖(Iic (upper x)).indicator (G x) s‖ ≤ bound s := by
    intro x
    filter_upwards [hbound x] with s hs
    exact (norm_indicator_le_norm_self _ _).trans hs
  have hne : ∀ᵐ s ∂mu, s ≠ upper x0 := by simp [ae_iff]
  have hlim : ∀ᵐ s ∂mu, Tendsto (fun x => (Iic (upper x)).indicator (G x) s)
      (𝓝 x0) (𝓝 ((Iic (upper x0)).indicator (G x0) s)) := by
    filter_upwards [hne] with s hs
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · have he : (fun x => G x s) =ᶠ[𝓝 x0] (fun x => (Iic (upper x)).indicator (G x) s) := by
        filter_upwards [hupper.eventually (isOpen_Ioi.mem_nhds hlt)] with x hx
        simp only [Set.indicator_of_mem (show s ∈ Iic (upper x) from hx.le)]
      simpa only [Set.indicator_of_mem (show s ∈ Iic (upper x0) from hlt.le)] using
        (hcont s).tendsto.congr' he
    · have he : (fun _ : X => (0 : A)) =ᶠ[𝓝 x0]
          (fun x => (Iic (upper x)).indicator (G x) s) := by
        filter_upwards [hupper.eventually (isOpen_Iio.mem_nhds hgt)] with x hx
        simp only [Set.indicator_of_not_mem (show s ∉ Iic (upper x) from not_le.mpr hx)]
      simpa only [Set.indicator_of_not_mem (show s ∉ Iic (upper x0) from not_le.mpr hgt)] using
        (tendsto_const_nhds : Tendsto (fun _ : X => (0 : A)) (𝓝 x0) (𝓝 0)).congr' he
  have hi := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hmeas') (Eventually.of_forall hb') hint hlim
  simpa only [integral_indicator measurableSet_Iic] using hi

theorem continuous_cutoff_integral (G : X → ℝ → A) (upper : X → ℝ) (bound : ℝ → ℝ)
    (hmeas : ∀ x, AEStronglyMeasurable (G x) mu)
    (hbound : ∀ x, ∀ᵐ s ∂mu, ‖G x s‖ ≤ bound s)
    (hint : Integrable bound mu)
    (hcont : ∀ s, Continuous (fun x => G x s)) (hupper : Continuous upper) :
    Continuous (fun x => ∫ s in Iic (upper x), G x s ∂mu) := by
  exact continuous_iff_continuousAt.mpr (fun x0 => continuousAt_cutoff_integral G upper x0 bound
    hmeas hbound hint (fun s => (hcont s).continuousAt) hupper.continuousAt)

end
end PRA
