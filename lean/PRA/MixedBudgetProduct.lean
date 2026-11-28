import PRA.DuhamelIdentity

open Set MeasureTheory
namespace PRA

theorem mixed_budget_product_derivative {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (K k : ι → ℝ → ℝ) (t : ℝ)
    (hK : ∀ i ∈ S, HasDerivAt (K i) (k i t) t) :
    HasDerivAt (fun r => ∏ i ∈ S, K i r)
      (∑ i ∈ S, k i t*(∏ j ∈ S.erase i, K j t)) t := by
  simpa only [smul_eq_mul, mul_comm] using HasDerivAt.finset_prod hK

theorem mixed_budget_product_integral {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (K k : ι → ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hK : ∀ i ∈ S, ContinuousOn (K i) (Icc a b))
    (hdK : ∀ i ∈ S, ∀ t ∈ Ioo a b, HasDerivAt (K i) (k i t) t)
    (hI : IntervalIntegrable (fun t => ∑ i ∈ S, k i t*(∏ j ∈ S.erase i, K j t)) volume a b) :
    (∫ t in a..b, ∑ i ∈ S, k i t*(∏ j ∈ S.erase i, K j t)) =
      (∏ i ∈ S, K i b)-(∏ i ∈ S, K i a) := by
  have hc : ContinuousOn (fun r => ∏ i ∈ S, K i r) (Icc a b) :=
    continuousOn_finset_prod S (fun i hi => hK i hi)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
    (fun t ht => mixed_budget_product_derivative S K k t (fun i hi => hdK i hi t ht)) hI

theorem mixed_budget_no_factorial {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty) (K k : ι → ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hzero : ∀ i ∈ S, K i 0 = 0)
    (hK : ∀ i ∈ S, ContinuousOn (K i) (Icc (0 : ℝ) T))
    (hdK : ∀ i ∈ S, ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt (K i) (k i t) t)
    (hI : IntervalIntegrable (fun t => ∑ i ∈ S, k i t*(∏ j ∈ S.erase i, K j t)) volume 0 T) :
    (∫ t in (0 : ℝ)..T, ∑ i ∈ S, k i t*(∏ j ∈ S.erase i, K j t)) = ∏ i ∈ S, K i T := by
  have hh := mixed_budget_product_integral S K k 0 T hT hK hdK hI
  obtain ⟨i, hi⟩ := hS
  have hz : (∏ j ∈ S, K j 0) = 0 := Finset.prod_eq_zero hi (hzero i hi)
  simpa only [hz, sub_zero] using hh

theorem piecewise_mixed_budget_product_integral {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (K k : ι → ℝ → ℝ) (t : ℕ → ℝ) (N : ℕ)
    (ht : ∀ j < N, t j ≤ t (j+1))
    (hK : ∀ j < N, ∀ i ∈ S, ContinuousOn (K i) (Icc (t j) (t (j+1))))
    (hdK : ∀ j < N, ∀ i ∈ S, ∀ r ∈ Ioo (t j) (t (j+1)), HasDerivAt (K i) (k i r) r)
    (hI : ∀ j < N, IntervalIntegrable
      (fun r => ∑ i ∈ S, k i r*(∏ l ∈ S.erase i, K l r)) volume (t j) (t (j+1))) :
    (∫ r in (t 0)..(t N), ∑ i ∈ S, k i r*(∏ j ∈ S.erase i, K j r)) =
      (∏ i ∈ S, K i (t N))-(∏ i ∈ S, K i (t 0)) := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals hI]
  have he (j : ℕ) (hj : j < N) := mixed_budget_product_integral S K k (t j) (t (j+1))
    (ht j hj) (hK j hj) (fun i hi r hr => hdK j hj i hi r hr) (hI j hj)
  rw [Finset.sum_congr rfl (fun j hj => he j (Finset.mem_range.1 hj))]
  have htel : ∀ n : ℕ, ∑ j ∈ Finset.range n,
      ((∏ i ∈ S, K i (t (j+1)))-(∏ i ∈ S, K i (t j))) =
      (∏ i ∈ S, K i (t n))-(∏ i ∈ S, K i (t 0)) := by
    intro n
    induction n with
    | zero => simp
    | succ n hn => rw [Finset.sum_range_succ, hn]; abel
  exact htel N

end PRA
