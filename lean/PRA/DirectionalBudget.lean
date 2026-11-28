import PRA.AmplifiedTraceMap
import PRA.CumulativeBudget

open Set MeasureTheory
open scoped Matrix.L2OpNorm
namespace PRA

noncomputable def quantumDirectionalBudget {n E : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ℝ → E →L[ℝ] QuantumOperator n) (a : E) (T : ℝ) : ℝ :=
  cumulativeBudget (fun s => allFiniteDiamondNorm (B s a).toLinearMap) T

theorem quantum_directional_budget_smul {n E : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ℝ → E →L[ℝ] QuantumOperator n) (a : E)
    (hB : ∀ s, DiamondBounded (B s a).toLinearMap) (c T : ℝ) :
    quantumDirectionalBudget B (c • a) T = |c| * quantumDirectionalBudget B a T := by
  unfold quantumDirectionalBudget
  have he : (fun s => allFiniteDiamondNorm (B s (c • a)).toLinearMap) =
      fun s => |c| * allFiniteDiamondNorm (B s a).toLinearMap := by
    funext s
    rw [(B s).map_smul]
    exact diamond_smul_norm (B s a).toLinearMap (hB s) c
  rw [he, cumulative_budget_smul]

theorem quantum_directional_budget_nonnegative_scale {n E : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ℝ → E →L[ℝ] QuantumOperator n) (a : E)
    (hB : ∀ s, DiamondBounded (B s a).toLinearMap) (c T : ℝ) (hc : 0 ≤ c) :
    quantumDirectionalBudget B (c • a) T = c * quantumDirectionalBudget B a T := by
  rw [quantum_directional_budget_smul B a hB c T, abs_of_nonneg hc]

theorem quantum_directional_budget_nonneg {n E : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ℝ → E →L[ℝ] QuantumOperator n) (a : E) (T : ℝ) (hT : 0 ≤ T)
    (hB : ∀ s, DiamondBounded (B s a).toLinearMap) :
    0 ≤ quantumDirectionalBudget B a T :=
  intervalIntegral.integral_nonneg hT (fun s _ => all_finite_diamond_norm_nonneg _ (hB s))

end PRA
