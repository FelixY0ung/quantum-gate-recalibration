import PRA.VolterraHigherDerivatives

open Set MeasureTheory Filter
open scoped Topology
namespace PRA
section
variable {A E : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (T : ℝ) (hT : 0 ≤ T)

theorem volterra_endpoint_shifted_hasFPowerSeriesAt
    (U : C(EvolutionTime T × EvolutionTime T, A)) (B : ℝ → E →L[ℝ] A)
    (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A)) (y : E → C(EvolutionTime T, A)) (x : E)
    (hvar : ∀ᶠ h in 𝓝 (0 : E), ∀ t : EvolutionTime T,
      y (x + h) t - y0 t = ∫ s in (0 : ℝ)..(t : ℝ),
        volterraKernel T hT U (fun s => B s h) (y (x + h)) t s)
    (t : EvolutionTime T) :
    HasFPowerSeriesAt (fun h => y h t)
      ((ContinuousMap.evalCLM ℝ t).compFormalMultilinearSeries
        (affineEvolutionSeries (volterraParameterMap T hT U B hB) y0)) x := by
  obtain ⟨r, hr⟩ := volterra_path_hasFPowerSeriesAt T hT U B hB y0 (fun h => y (x + h)) hvar
  have he := (ContinuousMap.evalCLM ℝ t).comp_hasFPowerSeriesOnBall hr
  have hs := he.comp_sub x
  refine ⟨r, ?_⟩
  have hf : (fun z => (ContinuousMap.evalCLM ℝ t) (y (x + (z - x)))) = (fun z => y z t) := by
    funext z
    change y (x + (z - x)) t = y z t
    rw [show x + (z - x) = z by abel]
  simpa only [Function.comp_apply, zero_add, hf] using hs

theorem volterra_endpoint_shifted_iteratedFDeriv
    (U : C(EvolutionTime T × EvolutionTime T, A)) (B : ℝ → E →L[ℝ] A)
    (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A)) (y : E → C(EvolutionTime T, A)) (x : E)
    (hvar : ∀ᶠ h in 𝓝 (0 : E), ∀ t : EvolutionTime T,
      y (x + h) t - y0 t = ∫ s in (0 : ℝ)..(t : ℝ),
        volterraKernel T hT U (fun s => B s h) (y (x + h)) t s)
    (t : EvolutionTime T) (q : ℕ) (v : Fin q → E) :
    iteratedFDeriv ℝ q (fun h => y h t) x v =
      ∑ sigma : Equiv.Perm (Fin q),
        orderedVolterraPath T hT U B hB y0 (List.ofFn (fun i => v (sigma i))) t := by
  obtain ⟨r, hr⟩ := volterra_endpoint_shifted_hasFPowerSeriesAt T hT U B hB y0 y x hvar t
  have hd := hr.iteratedFDeriv_eq_sum_of_completeSpace v
  change iteratedFDeriv ℝ q (fun h => y h t) x v =
    ∑ sigma : Equiv.Perm (Fin q),
      affineEvolutionSeries (volterraParameterMap T hT U B hB) y0 q (fun i => v (sigma i)) t at hd
  simpa only [affine_evolution_series_apply, ordered_volterra_path_eq_prod, List.map_ofFn,
    Function.comp_def] using hd

end
end PRA
