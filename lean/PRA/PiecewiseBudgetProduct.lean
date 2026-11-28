import PRA.MixedBudgetProduct

open Set MeasureTheory
open scoped BigOperators
namespace PRA

theorem product_budget_integrand_integrable {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (K k : ι → ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hK : ∀ i ∈ S, ContinuousOn (K i) (Icc (0 : ℝ) T))
    (hk : ∀ i ∈ S, IntervalIntegrable (k i) volume 0 T)
    (i : ι) (hi : i ∈ S) :
    IntervalIntegrable (fun s => k i s * ∏ j ∈ S.erase i, K j s) volume 0 T := by
  apply (hk i hi).mul_continuousOn
  rw [uIcc_of_le hT]
  exact continuousOn_finset_prod _ (fun j hj => hK j (Finset.mem_of_mem_erase hj))

theorem piecewise_product_budget_identity {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty) (K k : ι → ℝ → ℝ)
    (T : ℝ) (hT : 0 ≤ T)
    (hK : ∀ i ∈ S, ContinuousOn (K i) (Icc (0 : ℝ) T))
    (hk : ∀ i ∈ S, IntervalIntegrable (k i) volume 0 T)
    (hzero : ∀ i ∈ S, K i 0 = 0)
    (t : ℝ) (grid : ℕ → ℝ) (N : ℕ)
    (hfirst : grid 0 = 0) (hlast : grid N = t)
    (hgrid : ∀ j < N, grid j ≤ grid (j + 1))
    (hinside : ∀ j < N, 0 ≤ grid j ∧ grid (j + 1) ≤ T)
    (hdK : ∀ i ∈ S, ∀ j < N, ∀ s ∈ Ioo (grid j) (grid (j + 1)),
      HasDerivAt (K i) (k i s) s) :
    (∫ s in (0 : ℝ)..t, ∑ i ∈ S, k i s * ∏ j ∈ S.erase i, K j s) =
      ∏ i ∈ S, K i t := by
  have hI : IntervalIntegrable (fun s => ∑ i ∈ S, k i s * ∏ j ∈ S.erase i, K j s)
      volume 0 T := by
    have he : (fun s => ∑ i ∈ S, k i s * ∏ j ∈ S.erase i, K j s) =
        ∑ i ∈ S, (fun s => k i s * ∏ j ∈ S.erase i, K j s) := by
      ext s
      simp only [Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum S
      (fun i hi => product_budget_integrand_integrable S K k T hT hK hk i hi)
  have hsub (j : ℕ) (hj : j < N) : Icc (grid j) (grid (j + 1)) ⊆ Icc (0 : ℝ) T := by
    intro s hs
    exact ⟨(hinside j hj).1.trans hs.1, hs.2.trans (hinside j hj).2⟩
  have he := piecewise_mixed_budget_product_integral S K k grid N hgrid
    (fun j hj i hi => (hK i hi).mono (hsub j hj))
    (fun j hj i hi s hs => hdK i hi j hj s hs)
    (fun j hj => hI.mono_set (by rw [uIcc_of_le (hgrid j hj), uIcc_of_le hT]; exact hsub j hj))
  rw [hfirst, hlast] at he
  obtain ⟨i, hi⟩ := hS
  have hz : (∏ j ∈ S, K j 0) = 0 := Finset.prod_eq_zero hi (hzero i hi)
  simpa only [hz, sub_zero] using he

end PRA
