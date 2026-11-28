import PRA.QuantumVolterraBudget
import PRA.VolterraShiftedDerivative

open Set MeasureTheory Filter Matrix
open scoped Topology BigOperators Matrix.L2OpNorm
namespace PRA
section
variable {n E : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (T : ℝ) (hT : 0 ≤ T)

theorem quantum_volterra_iterated_derivative_budget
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
    (y : E → C(EvolutionTime T, QuantumOperator n)) (x : E)
    (hvar : ∀ᶠ h in 𝓝 (0 : E), ∀ t : EvolutionTime T,
      y (x + h) t - y0 t = ∫ s in (0 : ℝ)..(t : ℝ),
        volterraKernel T hT U (fun s => B s h) (y (x + h)) t s)
    (q : ℕ) (v : Fin q → E) (t : EvolutionTime T) :
    AnalyticAt ℝ (fun h => y h t) x ∧
      DiamondBounded (iteratedFDeriv ℝ q (fun h => y h t) x v).toLinearMap ∧
      allFiniteDiamondNorm (iteratedFDeriv ℝ q (fun h => y h t) x v).toLinearMap ≤
        ∏ i, quantumDirectionalBudget B (v i) t := by
  have hs := volterra_endpoint_shifted_hasFPowerSeriesAt T hT U B hB y0 y x hvar t
  refine ⟨hs.analyticAt, ?_⟩
  have hd := volterra_endpoint_shifted_iteratedFDeriv T hT U B hB y0 y x hvar t q v
  have he : iteratedFDeriv ℝ q (fun h => y h t) x v =
      symmetricVolterraPath T hT U B hB y0 v t := by
    simpa only [symmetricVolterraPath, ContinuousMap.sum_apply] using hd
  rw [he]
  exact quantum_symmetric_volterra_budget T hT U B hB y0 hbounded hk N grid
    hfirst hlast hgrid hinside hc hUcp hUtp hycp hytp q v t

end
end PRA
