import PRA.VolterraOperator

open Set MeasureTheory
namespace PRA
section
variable {A E : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (T : ℝ) (hT : 0 ≤ T)

theorem volterra_raw_generator_add (U : C(EvolutionTime T × EvolutionTime T, A)) (b c : ℝ → A)
    (hb : Integrable b (evolutionTimeMeasure T)) (hc : Integrable c (evolutionTimeMeasure T))
    (f : C(EvolutionTime T, A)) (t : EvolutionTime T) :
    volterraRaw T hT U (b + c) f t = volterraRaw T hT U b f t + volterraRaw T hT U c f t := by
  have hb' := (volterra_kernel_integrable T hT U b hb f t).restrict (s := Iic (t : ℝ))
  have hc' := (volterra_kernel_integrable T hT U c hc f t).restrict (s := Iic (t : ℝ))
  simpa only [volterraRaw, volterraKernel, Pi.add_apply, mul_add, add_mul] using integral_add hb' hc'

theorem volterra_raw_generator_smul (U : C(EvolutionTime T × EvolutionTime T, A)) (b : ℝ → A)
    (f : C(EvolutionTime T, A)) (c : ℝ) (t : EvolutionTime T) :
    volterraRaw T hT U (c • b) f t = c • volterraRaw T hT U b f t := by
  simp only [volterraRaw, volterraKernel, Pi.smul_apply, mul_smul_comm, smul_mul_assoc, integral_smul]

noncomputable def volterraParameterLinearMap (U : C(EvolutionTime T × EvolutionTime T, A))
    (B : ℝ → E →L[ℝ] A) (hB : Integrable B (evolutionTimeMeasure T)) :
    E →ₗ[ℝ] (C(EvolutionTime T, A) →L[ℝ] C(EvolutionTime T, A)) where
  toFun h := volterraOperator T hT U (fun s => B s h) (hB.apply_continuousLinearMap h)
  map_add' h k := by
    ext f t
    change volterraRaw T hT U (fun s => B s (h + k)) f t =
      volterraRaw T hT U (fun s => B s h) f t + volterraRaw T hT U (fun s => B s k) f t
    have he : (fun s => B s (h + k)) = (fun s => B s h) + (fun s => B s k) := by
      funext s
      exact (B s).map_add h k
    rw [he]
    exact volterra_raw_generator_add T hT U _ _
      (hB.apply_continuousLinearMap h) (hB.apply_continuousLinearMap k) f t
  map_smul' c h := by
    ext f t
    change volterraRaw T hT U (fun s => B s (c • h)) f t =
      c • volterraRaw T hT U (fun s => B s h) f t
    have he : (fun s => B s (c • h)) = c • (fun s => B s h) := by
      funext s
      exact (B s).map_smul c h
    rw [he]
    exact volterra_raw_generator_smul T hT U _ f c t

noncomputable def volterraParameterMap [FiniteDimensional ℝ E]
    (U : C(EvolutionTime T × EvolutionTime T, A))
    (B : ℝ → E →L[ℝ] A) (hB : Integrable B (evolutionTimeMeasure T)) :
    E →L[ℝ] (C(EvolutionTime T, A) →L[ℝ] C(EvolutionTime T, A)) :=
  { toLinearMap := volterraParameterLinearMap T hT U B hB
    cont := by
      exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := E)
        (F' := C(EvolutionTime T, A) →L[ℝ] C(EvolutionTime T, A))
        (volterraParameterLinearMap T hT U B hB) }

theorem volterra_parameter_map_apply [FiniteDimensional ℝ E]
    (U : C(EvolutionTime T × EvolutionTime T, A))
    (B : ℝ → E →L[ℝ] A) (hB : Integrable B (evolutionTimeMeasure T))
    (h : E) (f : C(EvolutionTime T, A)) (t : EvolutionTime T) :
    volterraParameterMap T hT U B hB h f t = volterraRaw T hT U (fun s => B s h) f t := rfl

end
end PRA
