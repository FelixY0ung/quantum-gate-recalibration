import PRA.VolterraParameterMap
import PRA.AffineFixedPointAnalytic

open Set MeasureTheory Filter
open scoped Topology
namespace PRA

theorem evolution_time_cutoff_measure (T : ℝ) (t : EvolutionTime T) :
    (evolutionTimeMeasure T).restrict (Iic (t : ℝ)) = volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
  unfold evolutionTimeMeasure
  rw [Measure.restrict_restrict measurableSet_Iic]
  congr 1
  ext s
  simp only [mem_inter_iff, mem_Iic, mem_Ioc]
  constructor
  · rintro ⟨hst, hs0, _⟩
    exact ⟨hs0, hst⟩
  · rintro ⟨hs0, hst⟩
    exact ⟨hst, hs0, hst.trans t.property.2⟩

section
variable {A E : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (T : ℝ) (hT : 0 ≤ T)

theorem volterra_raw_interval (U : C(EvolutionTime T × EvolutionTime T, A)) (b : ℝ → A)
    (f : C(EvolutionTime T, A)) (t : EvolutionTime T) :
    volterraRaw T hT U b f t =
      ∫ s in (0 : ℝ)..(t : ℝ), volterraKernel T hT U b f t s := by
  unfold volterraRaw
  rw [evolution_time_cutoff_measure, intervalIntegral.integral_of_le t.property.1]

omit [NormedAlgebra ℝ A] in
theorem volterra_kernel_inside_interval (U : C(EvolutionTime T × EvolutionTime T, A)) (b : ℝ → A)
    (f : C(EvolutionTime T, A)) (t : EvolutionTime T) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (t : ℝ)) :
    volterraKernel T hT U b f t s =
      U (t, ⟨s, hs.1, hs.2.trans t.property.2⟩) * b s * f ⟨s, hs.1, hs.2.trans t.property.2⟩ := by
  unfold volterraKernel
  rw [Set.projIcc_of_mem hT ⟨hs.1, hs.2.trans t.property.2⟩]

theorem volterra_evolution_analyticAt [CompleteSpace A] [FiniteDimensional ℝ E]
    (U : C(EvolutionTime T × EvolutionTime T, A)) (B : ℝ → E →L[ℝ] A)
    (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A)) (y : E → C(EvolutionTime T, A))
    (hvar : ∀ᶠ h in 𝓝 (0 : E), ∀ t : EvolutionTime T,
      y h t - y0 t = ∫ s in (0 : ℝ)..(t : ℝ),
        volterraKernel T hT U (fun s => B s h) (y h) t s) : AnalyticAt ℝ y 0 := by
  apply affine_fixed_point_analyticAt (volterraParameterMap T hT U B hB) y0 y
  filter_upwards [hvar] with h hh
  ext t
  change y h t = y0 t + volterraRaw T hT U (fun s => B s h) (y h) t
  rw [volterra_raw_interval]
  have he := sub_eq_iff_eq_add.mp (hh t)
  simpa only [add_comm] using he

theorem volterra_endpoint_analyticAt [CompleteSpace A] [FiniteDimensional ℝ E]
    (U : C(EvolutionTime T × EvolutionTime T, A)) (B : ℝ → E →L[ℝ] A)
    (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A)) (y : E → C(EvolutionTime T, A))
    (hvar : ∀ᶠ h in 𝓝 (0 : E), ∀ t : EvolutionTime T,
      y h t - y0 t = ∫ s in (0 : ℝ)..(t : ℝ),
        volterraKernel T hT U (fun s => B s h) (y h) t s) (t : EvolutionTime T) :
    AnalyticAt ℝ (fun h => y h t) 0 := by
  exact ((ContinuousMap.evalCLM ℝ t).analyticAt _).comp
    (volterra_evolution_analyticAt T hT U B hB y0 y hvar)

end
end PRA
