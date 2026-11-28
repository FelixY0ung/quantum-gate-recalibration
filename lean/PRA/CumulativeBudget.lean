import PRA.PiecewiseBudgetProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set MeasureTheory
open scoped Topology
namespace PRA

noncomputable def cumulativeBudget (k : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, k s

theorem cumulative_budget_zero (k : ℝ → ℝ) : cumulativeBudget k 0 = 0 := by
  simp [cumulativeBudget]

theorem cumulative_budget_continuousOn (k : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hk : IntervalIntegrable k volume 0 T) :
    ContinuousOn (cumulativeBudget k) (Icc (0 : ℝ) T) := by
  simpa only [uIcc_of_le hT, cumulativeBudget] using
    (intervalIntegral.continuousOn_primitive_interval' hk left_mem_uIcc)

theorem cumulative_budget_nonneg (k : ℝ → ℝ) (T : ℝ)
    (hk : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ k s) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    0 ≤ cumulativeBudget k t :=
  intervalIntegral.integral_nonneg ht.1 (fun s hs => hk s ⟨hs.1, hs.2.trans ht.2⟩)

theorem cumulative_budget_hasDerivAt (k : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hk : IntervalIntegrable k volume 0 T)
    (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) (hc : ContinuousAt k s) :
    HasDerivAt (cumulativeBudget k) (k s) s := by
  have hi : IntervalIntegrable k volume 0 s := hk.mono_set (by
    rw [uIcc_of_le hs.1.le, uIcc_of_le hT]
    intro r hr
    exact ⟨hr.1, hr.2.trans hs.2.le⟩)
  have hm : StronglyMeasurableAtFilter k (𝓝 s) volume :=
    ⟨Ioc 0 T, Ioc_mem_nhds hs.1 hs.2, hk.1.aestronglyMeasurable⟩
  exact intervalIntegral.integral_hasDerivAt_right hi hm hc

theorem cumulative_budget_smul (k : ℝ → ℝ) (c t : ℝ) :
    cumulativeBudget (fun s => c * k s) t = c * cumulativeBudget k t := by
  exact intervalIntegral.integral_const_mul c k

end PRA
