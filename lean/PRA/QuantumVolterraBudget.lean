import PRA.AmplifiedTraceMap
import PRA.DirectionalBudget
import PRA.VolterraNaturality
import PRA.VolterraSharpBudget

open Set MeasureTheory Filter Matrix
open scoped Topology BigOperators Matrix.L2OpNorm
namespace PRA
section
variable {n E : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (T : ℝ) (hT : 0 ≤ T)

theorem quantum_symmetric_volterra_budget
    (U : C(EvolutionTime T × EvolutionTime T, QuantumOperator n))
    (B : ℝ → E →L[ℝ] QuantumOperator n) (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, QuantumOperator n))
    (hbounded : ∀ h s, DiamondBounded (B s h).toLinearMap)
    (hk : ∀ h, IntervalIntegrable (fun s => allFiniteDiamondNorm (B s h).toLinearMap) volume 0 T)
    (N : EvolutionTime T → ℕ) (grid : EvolutionTime T → ℕ → ℝ)
    (hfirst : ∀ t, grid t 0 = 0) (hlast : ∀ t, grid t (N t) = (t : ℝ))
    (hgrid : ∀ t, ∀ j < N t, grid t j ≤ grid t (j + 1))
    (hinside : ∀ t, ∀ j < N t, 0 ≤ grid t j ∧ grid t (j + 1) ≤ T)
    (hc : ∀ h t, ∀ j < N t, ∀ s ∈ Ioo (grid t j) (grid t (j + 1)),
      ContinuousAt (fun r => allFiniteDiamondNorm (B r h).toLinearMap) s)
    (hUcp : ∀ t s : EvolutionTime T, (s : ℝ) ≤ t → channelCompletelyPositive (U (t, s)).toLinearMap)
    (hUtp : ∀ t s : EvolutionTime T, (s : ℝ) ≤ t → ∀ X, trace (U (t, s) X) = trace X)
    (hycp : ∀ t : EvolutionTime T, channelCompletelyPositive (y0 t).toLinearMap)
    (hytp : ∀ t : EvolutionTime T, ∀ X, trace (y0 t X) = trace X)
    (q : ℕ) (v : Fin q → E) (t : EvolutionTime T) :
    DiamondBounded (symmetricVolterraPath T hT U B hB y0 v t).toLinearMap ∧
      allFiniteDiamondNorm (symmetricVolterraPath T hT U B hB y0 v t).toLinearMap ≤
        ∏ i, quantumDirectionalBudget B (v i) t := by
  let k : E → ℝ → ℝ := fun h s => allFiniteDiamondNorm (B s h).toLinearMap
  let K : E → ℝ → ℝ := fun h s => cumulativeBudget (k h) s
  have hu (d : ℕ) :
      amplifiedTraceNorm (symmetricVolterraPath T hT U B hB y0 v t).toLinearMap d ≤
        ∏ i, quantumDirectionalBudget B (v i) t := by
    change ‖amplifiedTraceMap d (symmetricVolterraPath T hT U B hB y0 v t)‖ ≤ ∏ i, K (v i) t
    rw [symmetric_volterra_naturality (A := QuantumOperator n) (D := AmplifiedTraceOperator n d)
      T hT (amplifiedTraceMap (n := n) d) (fun F E => amplified_trace_map_mul d F E) U B hB y0 v t]
    apply symmetric_volterra_sharp_budget T hT _ _ _ _ k K hk
      (fun h => cumulative_budget_continuousOn (k h) T hT (hk h))
      (fun h => cumulative_budget_zero (k h)) N grid hfirst hlast hgrid hinside
    · intro h r j hj s hs
      apply cumulative_budget_hasDerivAt (k h) T hT (hk h) s
        ⟨(hinside r j hj).1.trans_lt hs.1, hs.2.trans_le (hinside r j hj).2⟩
      exact hc h r j hj s hs
    · intro r s hrs
      exact amplified_trace_map_channel_bound d (U (r, s)) (hUcp r s hrs) (hUtp r s hrs)
    · intro h s _
      exact amplified_trace_norm_le_diamond (B s h).toLinearMap (hbounded h s) d
    · intro s
      exact amplified_trace_map_channel_bound d (y0 s) (hycp s) (hytp s)
  exact ⟨diamond_bounded_of_uniform _ _ hu, all_finite_diamond_norm_le _ _ hu⟩

end
end PRA
