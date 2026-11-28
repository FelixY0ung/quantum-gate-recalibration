import PRA.RankOneDerivative
import PRA.UnitaryChoiMetric

open Matrix
namespace PRA

theorem normalized_unitary_curve_metric {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (U X : Matrix n n ℂ) (hU : Uᴴ*U = 1) (hXtrace : Matrix.trace X = 0)
    (f : ℝ → EuclideanSpace ℂ (n × n))
    (hf0 : f 0 = ((1/Real.sqrt (Fintype.card n : ℝ) : ℝ) : ℂ) • matrixHilbertEquiv n n U)
    (hf : HasDerivAt f
      (((1/Real.sqrt (Fintype.card n : ℝ) : ℝ) : ℂ) • matrixHilbertEquiv n n (U*X)) 0) :
    ∃ dJ : EuclideanSpace ℂ ((n × n) × (n × n)),
      HasDerivAt (fun t => matrixHilbertEquiv (n × n) (n × n) (matrixRankOne (f t) (f t))) dJ 0 ∧
      ‖dJ‖^2 = (2/(Fintype.card n : ℝ))*matrixFrobeniusNorm X^2 := by
  let r : ℝ := 1/Real.sqrt (Fintype.card n : ℝ)
  let u := (r : ℂ) • matrixHilbertEquiv n n U
  let v := (r : ℂ) • matrixHilbertEquiv n n (U*X)
  refine ⟨matrixHilbertEquiv (n × n) (n × n) (matrixRankOne v u+matrixRankOne u v), ?_, ?_⟩
  · have hh := rank_one_curve_derivative f v 0 hf
    simpa only [hf0] using hh
  · exact unitary_choi_direction_metric U X hU hXtrace

end PRA
