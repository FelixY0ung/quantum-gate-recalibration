import PRA.VolterraKernel

open Set MeasureTheory
namespace PRA
section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  (T : ℝ) (hT : 0 ≤ T)

noncomputable def volterraPath (U : C(EvolutionTime T × EvolutionTime T, A)) (b : ℝ → A)
    (hb : Integrable b (evolutionTimeMeasure T)) (f : C(EvolutionTime T, A)) : C(EvolutionTime T, A) :=
  ⟨volterraRaw T hT U b f, volterra_raw_continuous T hT U b hb f⟩

theorem volterra_raw_add (U : C(EvolutionTime T × EvolutionTime T, A)) (b : ℝ → A)
    (hb : Integrable b (evolutionTimeMeasure T)) (f g : C(EvolutionTime T, A)) (t : EvolutionTime T) :
    volterraRaw T hT U b (f + g) t = volterraRaw T hT U b f t + volterraRaw T hT U b g t := by
  have hf := (volterra_kernel_integrable T hT U b hb f t).restrict (s := Iic (t : ℝ))
  have hg := (volterra_kernel_integrable T hT U b hb g t).restrict (s := Iic (t : ℝ))
  simpa only [volterraRaw, volterraKernel, ContinuousMap.add_apply, mul_add] using integral_add hf hg

theorem volterra_raw_smul (U : C(EvolutionTime T × EvolutionTime T, A)) (b : ℝ → A)
    (f : C(EvolutionTime T, A)) (c : ℝ) (t : EvolutionTime T) :
    volterraRaw T hT U b (c • f) t = c • volterraRaw T hT U b f t := by
  simp only [volterraRaw, volterraKernel, ContinuousMap.smul_apply, mul_smul_comm, integral_smul]

noncomputable def volterraOperator (U : C(EvolutionTime T × EvolutionTime T, A)) (b : ℝ → A)
    (hb : Integrable b (evolutionTimeMeasure T)) :
    C(EvolutionTime T, A) →L[ℝ] C(EvolutionTime T, A) :=
  ({ toFun := volterraPath T hT U b hb
     map_add' := by intro f g; ext t; exact volterra_raw_add T hT U b hb f g t
     map_smul' := by intro c f; ext t; exact volterra_raw_smul T hT U b f c t } :
    C(EvolutionTime T, A) →ₗ[ℝ] C(EvolutionTime T, A)).mkContinuous
      (‖U‖ * (∫ s, ‖b s‖ ∂evolutionTimeMeasure T)) (by
        intro f
        have hc : 0 ≤ ‖U‖ * (∫ s, ‖b s‖ ∂evolutionTimeMeasure T) :=
          mul_nonneg (norm_nonneg U) (integral_nonneg (fun s => norm_nonneg (b s)))
        apply ((volterraPath T hT U b hb f).norm_le (mul_nonneg hc (norm_nonneg f))).mpr
        intro t
        exact volterra_raw_bound T hT U b hb f t)

theorem volterra_operator_apply (U : C(EvolutionTime T × EvolutionTime T, A)) (b : ℝ → A)
    (hb : Integrable b (evolutionTimeMeasure T)) (f : C(EvolutionTime T, A)) (t : EvolutionTime T) :
    volterraOperator T hT U b hb f t = volterraRaw T hT U b f t := rfl

theorem volterra_operator_norm_bound (U : C(EvolutionTime T × EvolutionTime T, A)) (b : ℝ → A)
    (hb : Integrable b (evolutionTimeMeasure T)) :
    ‖volterraOperator T hT U b hb‖ ≤ ‖U‖ * (∫ s, ‖b s‖ ∂evolutionTimeMeasure T) := by
  apply ContinuousLinearMap.opNorm_le_bound (volterraOperator T hT U b hb)
    (mul_nonneg (norm_nonneg U) (integral_nonneg (fun s => norm_nonneg (b s))))
  intro f
  apply ((volterraOperator T hT U b hb f).norm_le
    (mul_nonneg (mul_nonneg (norm_nonneg U) (integral_nonneg (fun s => norm_nonneg (b s))))
      (norm_nonneg f))).mpr
  intro t
  exact volterra_raw_bound T hT U b hb f t

end
end PRA
