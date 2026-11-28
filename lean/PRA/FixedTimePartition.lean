import PRA.PiecewiseCoefficientIntegrability
import PRA.VolterraKernel

open Set MeasureTheory Filter
open scoped Topology
namespace PRA

structure FixedTimePartition where
  duration : ℝ
  nonneg : 0 ≤ duration
  steps : ℕ
  cut : ℕ → ℝ
  monotone : Monotone cut
  first : cut 0 = 0
  last : cut steps = duration

def PiecewiseOnPartition {F : Type*} [TopologicalSpace F]
    (p : FixedTimePartition) (f : ℝ → F) : Prop :=
  ∀ j < p.steps, ∃ g : ℝ → F,
    ContinuousOn g (Icc (p.cut j) (p.cut (j + 1))) ∧ EqOn f g (Ioo (p.cut j) (p.cut (j + 1)))

theorem piecewise_on_partition_integrable {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : FixedTimePartition) (f : ℝ → F) (hf : PiecewiseOnPartition p f) :
    Integrable f (evolutionTimeMeasure p.duration) := by
  change IntegrableOn f (Ioc (0 : ℝ) p.duration) volume
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le p.nonneg]
  have hi := finite_piecewise_coefficient_integrable f p.cut p.steps
    (fun j _ => p.monotone (Nat.le_succ j)) hf
  simpa only [p.first, p.last] using hi

theorem piecewise_on_partition_continuousAt {F : Type*} [TopologicalSpace F]
    (p : FixedTimePartition) (f : ℝ → F) (hf : PiecewiseOnPartition p f)
    (j : ℕ) (hj : j < p.steps) (s : ℝ) (hs : s ∈ Ioo (p.cut j) (p.cut (j + 1))) :
    ContinuousAt f s := by
  obtain ⟨g, hg, he⟩ := hf j hj
  apply (hg.continuousAt (Icc_mem_nhds hs.1 hs.2)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
  exact he hr

end PRA
