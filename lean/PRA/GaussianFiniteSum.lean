import PRA.GaussianIndependentSum

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace PRA

theorem independent_gaussian_finite_sum {Ω J : Type*} [MeasurableSpace Ω] [DecidableEq J]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (Z : J → Ω → ℝ) (hZm : ∀ j, Measurable (Z j)) (hI : iIndepFun Z mu)
    (m : J → ℝ) (v : J → ℝ≥0) (hZ : ∀ j, mu.map (Z j) = gaussianReal (m j) (v j))
    (S : Finset J) :
    mu.map (fun w => ∑ j ∈ S, Z j w) = gaussianReal (∑ j ∈ S, m j) (∑ j ∈ S, v j) := by
  induction S using Finset.induction_on with
  | empty => simp [Measure.map_const]
  | @insert j S hj hS =>
    have hi := hI.indepFun_finset_sum_of_not_mem hZm hj
    have he : (∑ k ∈ S, Z k) = (fun w => ∑ k ∈ S, Z k w) := by
      funext w
      rw [Finset.sum_apply]
    rw [he] at hi
    have hh := gaussian_independent_sum mu (Z j) (fun w => ∑ k ∈ S, Z k w)
      (m j) (∑ k ∈ S, m k) (v j) (∑ k ∈ S, v k) (hZ j) hS
      hi.symm
    simpa only [Finset.sum_insert hj] using hh

end PRA
