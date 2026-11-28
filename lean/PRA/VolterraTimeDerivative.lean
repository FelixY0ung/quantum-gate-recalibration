import PRA.VolterraEvolutionConstruction

open Set MeasureTheory Filter
open scoped Topology
namespace PRA
section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (T : ℝ) (hT : 0 ≤ T)

omit [CompleteSpace A] in
theorem volterra_evolution_integrand_integrable
    (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) :
    Integrable (fun s => b s * volterraEvolutionPath T hT b hb (Set.projIcc 0 T hT s))
      (evolutionTimeMeasure T) := by
  have hi := volterra_kernel_integrable T hT (identityVolterraKernel T) b hb
    (volterraEvolutionPath T hT b hb) (Set.projIcc 0 T hT 0)
  change Integrable (fun s => (1 : A) * b s *
    volterraEvolutionPath T hT b hb (Set.projIcc 0 T hT s)) (evolutionTimeMeasure T) at hi
  simpa only [volterraKernel, identityVolterraKernel, ContinuousMap.const_apply, one_mul] using hi

theorem volterra_evolution_time_derivative
    (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) (hone : ‖(1 : A)‖ ≤ 1)
    (grid : ℕ → ℝ) (N : ℕ) (hgrid : Monotone grid) (hfirst : grid 0 = 0) (hlast : grid N = T)
    (hc : ∀ j < N, ∀ s ∈ Ioo (grid j) (grid (j + 1)), ContinuousAt b s)
    (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) (hbs : ContinuousAt b s) :
    HasDerivAt (fun r => volterraEvolutionPath T hT b hb (Set.projIcc 0 T hT r))
      (b s * volterraEvolutionPath T hT b hb (Set.projIcc 0 T hT s)) s := by
  let f := volterraEvolutionPath T hT b hb
  let g : ℝ → A := fun r => b r * f (Set.projIcc 0 T hT r)
  have hg : Integrable g (evolutionTimeMeasure T) :=
    volterra_evolution_integrand_integrable T hT b hb
  have hi : IntervalIntegrable g volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le]
    have hgon : IntegrableOn g (Ioc (0 : ℝ) T) volume := hg
    exact hgon.mono_set (fun r hr => ⟨hr.1, hr.2.trans hs.2.le⟩)
  have hm : StronglyMeasurableAtFilter g (𝓝 s) volume :=
    ⟨Ioc 0 T, Ioc_mem_nhds hs.1 hs.2, hg.aestronglyMeasurable⟩
  have hgcont : ContinuousAt g s :=
    hbs.mul ((f.continuous.comp continuous_projIcc).continuousAt)
  have hd := (intervalIntegral.integral_hasDerivAt_right hi hm hgcont).const_add (1 : A)
  simp only [zero_add] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
  have he := volterra_evolution_integral_equation T hT b hb hone grid N hgrid hfirst hlast hc
    (⟨r, hr.1.le, hr.2.le⟩ : EvolutionTime T)
  simpa only [Set.projIcc_of_mem hT ⟨hr.1.le, hr.2.le⟩] using he

theorem volterra_evolution_piecewise_time_derivative
    (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) (hone : ‖(1 : A)‖ ≤ 1)
    (grid : ℕ → ℝ) (N : ℕ) (hgrid : Monotone grid) (hfirst : grid 0 = 0) (hlast : grid N = T)
    (hc : ∀ j < N, ∀ s ∈ Ioo (grid j) (grid (j + 1)), ContinuousAt b s)
    (j : ℕ) (hj : j < N) (s : ℝ) (hs : s ∈ Ioo (grid j) (grid (j + 1))) :
    HasDerivAt (fun r => volterraEvolutionPath T hT b hb (Set.projIcc 0 T hT r))
      (b s * volterraEvolutionPath T hT b hb (Set.projIcc 0 T hT s)) s := by
  have hleft : 0 ≤ grid j := by simpa only [hfirst] using hgrid (Nat.zero_le j)
  have hright : grid (j + 1) ≤ T := by
    simpa only [hlast] using hgrid (Nat.succ_le_of_lt hj)
  exact volterra_evolution_time_derivative T hT b hb hone grid N hgrid hfirst hlast hc s
    ⟨hleft.trans_lt hs.1, hs.2.trans_le hright⟩ (hc j hj s hs)

end
end PRA
