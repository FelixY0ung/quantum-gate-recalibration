import PRA.VolterraEvolutionAnalytic
import PRA.AffineEvolutionDerivatives

open Set MeasureTheory Filter
open scoped Topology
namespace PRA
section
variable {A E : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (T : ℝ) (hT : 0 ≤ T)

noncomputable def orderedVolterraPath (U : C(EvolutionTime T × EvolutionTime T, A))
    (B : ℝ → E →L[ℝ] A) (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A)) : List E → C(EvolutionTime T, A)
  | [] => y0
  | h :: rest => volterraOperator T hT U (fun s => B s h) (hB.apply_continuousLinearMap h)
      (orderedVolterraPath U B hB y0 rest)

theorem ordered_volterra_path_cons (U : C(EvolutionTime T × EvolutionTime T, A))
    (B : ℝ → E →L[ℝ] A) (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A)) (h : E) (rest : List E) (t : EvolutionTime T) :
    orderedVolterraPath T hT U B hB y0 (h :: rest) t =
      ∫ s in (0 : ℝ)..(t : ℝ), U (t, Set.projIcc 0 T hT s) * B s h *
        orderedVolterraPath T hT U B hB y0 rest (Set.projIcc 0 T hT s) := by
  exact volterra_raw_interval T hT U (fun s => B s h) (orderedVolterraPath T hT U B hB y0 rest) t

theorem ordered_volterra_path_eq_prod [FiniteDimensional ℝ E]
    (U : C(EvolutionTime T × EvolutionTime T, A))
    (B : ℝ → E →L[ℝ] A) (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A)) (directions : List E) :
    orderedVolterraPath T hT U B hB y0 directions =
      (directions.map (fun h => volterraParameterMap T hT U B hB h)).prod y0 := by
  induction directions with
  | nil => rfl
  | cons h rest hi =>
    change volterraOperator T hT U (fun s => B s h) (hB.apply_continuousLinearMap h)
      (orderedVolterraPath T hT U B hB y0 rest) = _
    rw [hi]
    rfl

theorem volterra_path_fixed_point [FiniteDimensional ℝ E]
    (U : C(EvolutionTime T × EvolutionTime T, A)) (B : ℝ → E →L[ℝ] A)
    (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A)) (y : E → C(EvolutionTime T, A))
    (hvar : ∀ᶠ h in 𝓝 (0 : E), ∀ t : EvolutionTime T,
      y h t - y0 t = ∫ s in (0 : ℝ)..(t : ℝ),
        volterraKernel T hT U (fun s => B s h) (y h) t s) :
    ∀ᶠ h in 𝓝 (0 : E), y h = y0 + volterraParameterMap T hT U B hB h (y h) := by
  filter_upwards [hvar] with h hh
  ext t
  change y h t = y0 t + volterraRaw T hT U (fun s => B s h) (y h) t
  rw [volterra_raw_interval]
  simpa only [add_comm] using sub_eq_iff_eq_add.mp (hh t)

theorem volterra_path_hasFPowerSeriesAt [CompleteSpace A] [FiniteDimensional ℝ E]
    (U : C(EvolutionTime T × EvolutionTime T, A)) (B : ℝ → E →L[ℝ] A)
    (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A)) (y : E → C(EvolutionTime T, A))
    (hvar : ∀ᶠ h in 𝓝 (0 : E), ∀ t : EvolutionTime T,
      y h t - y0 t = ∫ s in (0 : ℝ)..(t : ℝ),
        volterraKernel T hT U (fun s => B s h) (y h) t s) :
    HasFPowerSeriesAt y (affineEvolutionSeries (volterraParameterMap T hT U B hB) y0) 0 := by
  exact affine_fixed_point_hasFPowerSeriesAt _ y0 y (volterra_path_fixed_point T hT U B hB y0 y hvar)

theorem volterra_endpoint_iteratedFDeriv [CompleteSpace A] [FiniteDimensional ℝ E]
    (U : C(EvolutionTime T × EvolutionTime T, A)) (B : ℝ → E →L[ℝ] A)
    (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A)) (y : E → C(EvolutionTime T, A))
    (hvar : ∀ᶠ h in 𝓝 (0 : E), ∀ t : EvolutionTime T,
      y h t - y0 t = ∫ s in (0 : ℝ)..(t : ℝ),
        volterraKernel T hT U (fun s => B s h) (y h) t s)
    (t : EvolutionTime T) (n : ℕ) (v : Fin n → E) :
    iteratedFDeriv ℝ n (fun h => y h t) 0 v =
      ∑ sigma : Equiv.Perm (Fin n),
        orderedVolterraPath T hT U B hB y0 (List.ofFn (fun i => v (sigma i))) t := by
  obtain ⟨r, hr⟩ := volterra_path_hasFPowerSeriesAt T hT U B hB y0 y hvar
  have he := (ContinuousMap.evalCLM ℝ t).comp_hasFPowerSeriesOnBall hr
  have hd := he.iteratedFDeriv_eq_sum_of_completeSpace v
  change iteratedFDeriv ℝ n (fun h => y h t) 0 v =
    ∑ sigma : Equiv.Perm (Fin n),
      affineEvolutionSeries (volterraParameterMap T hT U B hB) y0 n (fun i => v (sigma i)) t at hd
  simpa only [affine_evolution_series_apply, ordered_volterra_path_eq_prod, List.map_ofFn,
    Function.comp_def] using hd

end
end PRA
