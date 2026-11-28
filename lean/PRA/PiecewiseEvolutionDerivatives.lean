import PRA.VolterraPiecewiseModel
import PRA.VolterraHigherDerivatives

open Set MeasureTheory Filter
open scoped Topology
namespace PRA

theorem piecewise_evolution_iteratedFDeriv
    {A E : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T : ℝ) (hT : 0 ≤ T)
    (U : C(EvolutionTime T × EvolutionTime T, A)) (L : ℝ → A) (B : ℝ → E →L[ℝ] A)
    (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A)) (y : E → C(EvolutionTime T, A))
    (N : EvolutionTime T → ℕ) (grid : EvolutionTime T → ℕ → ℝ)
    (hfirst : ∀ t, grid t 0 = 0) (hlast : ∀ t, grid t (N t) = (t : ℝ))
    (hgrid : ∀ t, ∀ j < N t, grid t j ≤ grid t (j + 1))
    (hinside : ∀ t, ∀ j < N t, 0 ≤ grid t j ∧ grid t (j + 1) ≤ T)
    (hUlast : ∀ t, U (t, t) = 1)
    (hUref : ∀ t, U (t, Set.projIcc 0 T hT 0) = y0 t)
    (hyfirst : ∀ᶠ h in 𝓝 (0 : E), y h (Set.projIcc 0 T hT 0) = 1)
    (hdU : ∀ t, ∀ j < N t, ∀ s ∈ Ioo (grid t j) (grid t (j + 1)),
      HasDerivAt (fun r => U (t, Set.projIcc 0 T hT r))
        (-U (t, Set.projIcc 0 T hT s) * L s) s)
    (hdy : ∀ᶠ h in 𝓝 (0 : E), ∀ t, ∀ j < N t,
      ∀ s ∈ Ioo (grid t j) (grid t (j + 1)),
      HasDerivAt (fun r => y h (Set.projIcc 0 T hT r))
        ((L s + B s h) * y h (Set.projIcc 0 T hT s)) s)
    (t : EvolutionTime T) (n : ℕ) (v : Fin n → E) :
    iteratedFDeriv ℝ n (fun h => y h t) 0 v =
      ∑ sigma : Equiv.Perm (Fin n),
        orderedVolterraPath T hT U B hB y0 (List.ofFn (fun i => v (sigma i))) t := by
  apply volterra_endpoint_iteratedFDeriv T hT U B hB y0 y
  filter_upwards [hyfirst, hdy] with h hh hd
  exact piecewise_model_volterra_equation T hT U L B hB y0 y h N grid
    hfirst hlast hgrid hinside hUlast hUref hh hdU hd

end PRA
