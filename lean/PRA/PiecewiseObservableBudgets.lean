import PRA.PiecewiseChoiBudget
import PRA.BornDerivativeBridge
import PRA.LossDerivativeBridge

open Set MeasureTheory Filter Matrix
open scoped Topology BigOperators Matrix.L2OpNorm ComplexOrder
namespace PRA

theorem piecewise_hamiltonian_target_loss_budget
    {d : ℕ} [NeZero d] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T : ℝ) (hT : 0 ≤ T)
    (U : C(EvolutionTime T × EvolutionTime T, QuantumOperator (Fin d))) (L : ℝ → QuantumOperator (Fin d))
    (H : ℝ → E →L[ℝ] Matrix (Fin d) (Fin d) ℂ) (hH : Integrable H (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, QuantumOperator (Fin d))) (y : E → C(EvolutionTime T, QuantumOperator (Fin d)))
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
    (q : ℕ) (v : Fin (q + 1) → E) (t : EvolutionTime T)
    (hphys : ∀ᶠ h in 𝓝 x, channelCompletelyPositive (y h t).toLinearMap ∧
      ∀ X, trace (y h t X) = trace X)
    (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hM : M.PosSemidef) (hI : (1 - M).PosSemidef) :
    |iteratedFDeriv ℝ (q + 1) (fun h => 1 - (trace (M * normalizedChoi (y h t))).re) x v| ≤
      (∏ i, quantumDirectionalBudget (hamiltonianFamilyGenerator H) (v i) t) / 2 := by
  have hb := piecewise_hamiltonian_quantum_derivative_budget T hT U L H hH y0 y x N grid
    hfirst hlast hgrid hinside hUlast hUref hyfirst hdU hdy hHcont hUcp hUtp hycp hytp (q + 1) v t
  have he := channel_target_loss_iterated_derivative_half (fun h => y h t) x q v
    hb.1.contDiffAt hphys hb.2.1 M hM hI
  exact he.trans (div_le_div_of_nonneg_right hb.2.2 (by norm_num))


theorem piecewise_hamiltonian_born_budget
    {d : ℕ} [NeZero d] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T : ℝ) (hT : 0 ≤ T)
    (U : C(EvolutionTime T × EvolutionTime T, QuantumOperator (Fin d))) (L : ℝ → QuantumOperator (Fin d))
    (H : ℝ → E →L[ℝ] Matrix (Fin d) (Fin d) ℂ) (hH : Integrable H (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, QuantumOperator (Fin d))) (y : E → C(EvolutionTime T, QuantumOperator (Fin d)))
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
    (q : ℕ) (v : Fin (q + 1) → E) (t : EvolutionTime T)
    (hphys : ∀ᶠ h in 𝓝 x, channelCompletelyPositive (y h t).toLinearMap ∧
      ∀ X, trace (y h t X) = trace X)
    (rho M : Matrix (Fin d) (Fin d) ℂ) (hR : rho.PosSemidef) (hRT : trace rho = 1)
    (hM : M.PosSemidef) (hI : (1 - M).PosSemidef) :
    |iteratedFDeriv ℝ (q + 1) (fun h => (trace (M * y h t rho)).re) x v| ≤
      (∏ i, quantumDirectionalBudget (hamiltonianFamilyGenerator H) (v i) t) / 2 := by
  have hb := piecewise_hamiltonian_quantum_derivative_budget T hT U L H hH y0 y x N grid
    hfirst hlast hgrid hinside hUlast hUref hyfirst hdU hdy hHcont hUcp hUtp hycp hytp (q + 1) v t
  have he := channel_born_iterated_derivative_half (fun h => y h t) x q v
    hb.1.contDiffAt hphys hb.2.1 rho M hR hRT hM hI
  exact he.trans (div_le_div_of_nonneg_right hb.2.2 (by norm_num))


end PRA
