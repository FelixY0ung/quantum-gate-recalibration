import PRA.QuantumDerivativeBudget
import PRA.HamiltonianQuantumMap
import PRA.VolterraPiecewiseModel

open Set MeasureTheory Filter Matrix
open scoped Topology BigOperators Matrix.L2OpNorm
namespace PRA

theorem piecewise_hamiltonian_quantum_derivative_budget
    {n E : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T : ℝ) (hT : 0 ≤ T)
    (U : C(EvolutionTime T × EvolutionTime T, QuantumOperator n)) (L : ℝ → QuantumOperator n)
    (H : ℝ → E →L[ℝ] Matrix n n ℂ) (hH : Integrable H (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, QuantumOperator n)) (y : E → C(EvolutionTime T, QuantumOperator n))
    (x : E) (N : EvolutionTime T → ℕ) (grid : EvolutionTime T → ℕ → ℝ)
    (hfirst : ∀ t, grid t 0 = 0) (hlast : ∀ t, grid t (N t) = (t : ℝ))
    (hgrid : ∀ t, ∀ j < N t, grid t j ≤ grid t (j + 1))
    (hinside : ∀ t, ∀ j < N t, 0 ≤ grid t j ∧ grid t (j + 1) ≤ T)
    (hUlast : ∀ t, U (t, t) = 1)
    (hUref : ∀ t, U (t, Set.projIcc 0 T hT 0) = y0 t)
    (hyfirst : ∀ᶠ h in 𝓝 (0 : E), y (x + h) (Set.projIcc 0 T hT 0) = 1)
    (hdU : ∀ t, ∀ j < N t, ∀ s ∈ Ioo (grid t j) (grid t (j + 1)),
      HasDerivAt (fun r => U (t, Set.projIcc 0 T hT r))
        (-U (t, Set.projIcc 0 T hT s) * L s) s)
    (hdy : ∀ᶠ h in 𝓝 (0 : E), ∀ t, ∀ j < N t,
      ∀ s ∈ Ioo (grid t j) (grid t (j + 1)),
      HasDerivAt (fun r => y (x + h) (Set.projIcc 0 T hT r))
        ((L s + hamiltonianFamilyGenerator H s h) * y (x + h) (Set.projIcc 0 T hT s)) s)
    (hHcont : ∀ h t, ∀ j < N t, ∀ s ∈ Ioo (grid t j) (grid t (j + 1)),
      ContinuousAt (fun r => H r h) s)
    (hUcp : ∀ t s : EvolutionTime T, (s : ℝ) ≤ t → channelCompletelyPositive (U (t, s)).toLinearMap)
    (hUtp : ∀ t s : EvolutionTime T, (s : ℝ) ≤ t → ∀ X, trace (U (t, s) X) = trace X)
    (hycp : ∀ t : EvolutionTime T, channelCompletelyPositive (y0 t).toLinearMap)
    (hytp : ∀ t : EvolutionTime T, ∀ X, trace (y0 t X) = trace X)
    (q : ℕ) (v : Fin q → E) (t : EvolutionTime T) :
    AnalyticAt ℝ (fun h => y h t) x ∧
      DiamondBounded (iteratedFDeriv ℝ q (fun h => y h t) x v).toLinearMap ∧
      allFiniteDiamondNorm (iteratedFDeriv ℝ q (fun h => y h t) x v).toLinearMap ≤
        ∏ i, quantumDirectionalBudget (hamiltonianFamilyGenerator H) (v i) t := by
  have hB := hamiltonian_family_generator_integrable T H hH
  have hvar : ∀ᶠ h in 𝓝 (0 : E), ∀ t : EvolutionTime T,
      y (x + h) t - y0 t = ∫ s in (0 : ℝ)..(t : ℝ),
        volterraKernel T hT U (fun s => hamiltonianFamilyGenerator H s h) (y (x + h)) t s := by
    filter_upwards [hyfirst, hdy] with h hh hd
    exact piecewise_model_volterra_equation T hT U L (hamiltonianFamilyGenerator H) hB y0
      (fun h => y (x + h)) h N grid hfirst hlast hgrid hinside hUlast hUref hh hdU hd
  exact quantum_volterra_iterated_derivative_budget T hT U (hamiltonianFamilyGenerator H) hB y0
    (hamiltonian_family_generator_bounded H) (hamiltonian_family_budget_integrable T hT H hH)
    N grid hfirst hlast hgrid hinside
    (fun h r j hj s hs => hamiltonian_family_budget_continuousAt H h s (hHcont h r j hj s hs))
    hUcp hUtp hycp hytp y x hvar q v t

end PRA
