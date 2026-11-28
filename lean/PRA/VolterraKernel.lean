import PRA.CutoffIntegralContinuity

open Set MeasureTheory Filter
open scoped Topology
namespace PRA

abbrev EvolutionTime (T : ℝ) := Set.Icc (0 : ℝ) T

noncomputable def evolutionTimeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)

instance evolution_time_noAtoms (T : ℝ) : NoAtoms (evolutionTimeMeasure T) := by
  unfold evolutionTimeMeasure
  infer_instance

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (T : ℝ) (hT : 0 ≤ T)

noncomputable def volterraKernel (U : C(EvolutionTime T × EvolutionTime T, A)) (b : ℝ → A)
    (f : C(EvolutionTime T, A)) (t : EvolutionTime T) (s : ℝ) : A :=
  U (t, Set.projIcc 0 T hT s) * b s * f (Set.projIcc 0 T hT s)

noncomputable def volterraRaw (U : C(EvolutionTime T × EvolutionTime T, A)) (b : ℝ → A)
    (f : C(EvolutionTime T, A)) (t : EvolutionTime T) : A :=
  ∫ s in Iic (t : ℝ), volterraKernel T hT U b f t s ∂evolutionTimeMeasure T

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
theorem volterra_kernel_bound (U : C(EvolutionTime T × EvolutionTime T, A)) (b : ℝ → A)
    (f : C(EvolutionTime T, A)) (t : EvolutionTime T) (s : ℝ) :
    ‖volterraKernel T hT U b f t s‖ ≤ ‖U‖ * ‖b s‖ * ‖f‖ := by
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_right (U.norm_coe_le_norm _) (norm_nonneg (b s)))
    (f.norm_coe_le_norm _) (norm_nonneg _) (mul_nonneg (norm_nonneg U) (norm_nonneg (b s)))

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
theorem volterra_kernel_measurable (U : C(EvolutionTime T × EvolutionTime T, A)) (b : ℝ → A)
    (hb : AEStronglyMeasurable b (evolutionTimeMeasure T))
    (f : C(EvolutionTime T, A)) (t : EvolutionTime T) :
    AEStronglyMeasurable (volterraKernel T hT U b f t) (evolutionTimeMeasure T) := by
  have hU : Continuous (fun s : ℝ => U (t, Set.projIcc 0 T hT s)) :=
    U.continuous.comp (continuous_const.prodMk continuous_projIcc)
  have hf : Continuous (fun s : ℝ => f (Set.projIcc 0 T hT s)) :=
    f.continuous.comp continuous_projIcc
  exact (hU.aestronglyMeasurable.mul hb).mul hf.aestronglyMeasurable

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
theorem volterra_kernel_integrable (U : C(EvolutionTime T × EvolutionTime T, A)) (b : ℝ → A)
    (hb : Integrable b (evolutionTimeMeasure T)) (f : C(EvolutionTime T, A)) (t : EvolutionTime T) :
    Integrable (volterraKernel T hT U b f t) (evolutionTimeMeasure T) := by
  have hg : Integrable (fun s => ‖U‖ * ‖b s‖ * ‖f‖) (evolutionTimeMeasure T) :=
    (hb.norm.const_mul ‖U‖).mul_const ‖f‖
  exact hg.mono' (volterra_kernel_measurable T hT U b hb.aestronglyMeasurable f t)
    (Eventually.of_forall (volterra_kernel_bound T hT U b f t))

omit [CompleteSpace A] in
theorem volterra_raw_continuous (U : C(EvolutionTime T × EvolutionTime T, A)) (b : ℝ → A)
    (hb : Integrable b (evolutionTimeMeasure T)) (f : C(EvolutionTime T, A)) :
    Continuous (volterraRaw T hT U b f) := by
  apply continuous_cutoff_integral (volterraKernel T hT U b f) Subtype.val
    (fun s => ‖U‖ * ‖b s‖ * ‖f‖)
  · intro t
    exact volterra_kernel_measurable T hT U b hb.aestronglyMeasurable f t
  · intro t
    exact Eventually.of_forall (volterra_kernel_bound T hT U b f t)
  · exact (hb.norm.const_mul ‖U‖).mul_const ‖f‖
  · intro s
    unfold volterraKernel
    fun_prop
  · exact continuous_subtype_val

omit [CompleteSpace A] in
theorem volterra_raw_bound (U : C(EvolutionTime T × EvolutionTime T, A)) (b : ℝ → A)
    (hb : Integrable b (evolutionTimeMeasure T)) (f : C(EvolutionTime T, A)) (t : EvolutionTime T) :
    ‖volterraRaw T hT U b f t‖ ≤
      (‖U‖ * (∫ s, ‖b s‖ ∂evolutionTimeMeasure T)) * ‖f‖ := by
  have hg : Integrable (fun s => ‖U‖ * ‖b s‖ * ‖f‖) (evolutionTimeMeasure T) :=
    (hb.norm.const_mul ‖U‖).mul_const ‖f‖
  have hbound : ∀ᵐ s ∂evolutionTimeMeasure T,
      ‖(Iic (t : ℝ)).indicator (volterraKernel T hT U b f t) s‖ ≤ ‖U‖ * ‖b s‖ * ‖f‖ :=
    Eventually.of_forall (fun s =>
      (norm_indicator_le_norm_self _ s).trans (volterra_kernel_bound T hT U b f t s))
  have hh := norm_integral_le_of_norm_le hg hbound
  rw [integral_indicator measurableSet_Iic, integral_mul_const, integral_const_mul] at hh
  exact hh

end
end PRA
