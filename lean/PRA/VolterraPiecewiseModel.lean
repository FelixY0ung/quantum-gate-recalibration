import PRA.VolterraEvolutionAnalytic
import PRA.DuhamelParameterDerivative

open Set MeasureTheory Filter
open scoped Topology
namespace PRA
section
variable {A E : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (T : ℝ) (hT : 0 ≤ T)

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
theorem volterra_kernel_interval_integrable
    (U : C(EvolutionTime T × EvolutionTime T, A)) (b : ℝ → A)
    (hb : Integrable b (evolutionTimeMeasure T)) (f : C(EvolutionTime T, A)) (t : EvolutionTime T)
    (a c : ℝ) (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ T) :
    IntervalIntegrable (volterraKernel T hT U b f t) volume a c := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hac]
  have hi : IntegrableOn (volterraKernel T hT U b f t) (Ioc (0 : ℝ) T) volume :=
    volterra_kernel_integrable T hT U b hb f t
  exact hi.mono_set (by intro s hs; exact ⟨ha.trans_lt hs.1, hs.2.trans hc⟩)

theorem piecewise_model_volterra_equation
    (U : C(EvolutionTime T × EvolutionTime T, A)) (L : ℝ → A) (B : ℝ → E →L[ℝ] A)
    (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A)) (y : E → C(EvolutionTime T, A)) (h : E)
    (N : EvolutionTime T → ℕ) (grid : EvolutionTime T → ℕ → ℝ)
    (hfirst : ∀ t, grid t 0 = 0) (hlast : ∀ t, grid t (N t) = (t : ℝ))
    (hgrid : ∀ t, ∀ j < N t, grid t j ≤ grid t (j + 1))
    (hinside : ∀ t, ∀ j < N t, 0 ≤ grid t j ∧ grid t (j + 1) ≤ T)
    (hUlast : ∀ t, U (t, t) = 1)
    (hUref : ∀ t, U (t, Set.projIcc 0 T hT 0) = y0 t)
    (hyfirst : y h (Set.projIcc 0 T hT 0) = 1)
    (hdU : ∀ t, ∀ j < N t, ∀ s ∈ Ioo (grid t j) (grid t (j + 1)),
      HasDerivAt (fun r => U (t, Set.projIcc 0 T hT r))
        (-U (t, Set.projIcc 0 T hT s) * L s) s)
    (hdy : ∀ t, ∀ j < N t, ∀ s ∈ Ioo (grid t j) (grid t (j + 1)),
      HasDerivAt (fun r => y h (Set.projIcc 0 T hT r))
        ((L s + B s h) * y h (Set.projIcc 0 T hT s)) s) :
    ∀ t : EvolutionTime T, y h t - y0 t = ∫ s in (0 : ℝ)..(t : ℝ),
      volterraKernel T hT U (fun s => B s h) (y h) t s := by
  intro t
  have hUc : Continuous (fun r : ℝ => U (t, Set.projIcc 0 T hT r)) :=
    U.continuous.comp (continuous_const.prodMk continuous_projIcc)
  have hyc : Continuous (fun r : ℝ => y h (Set.projIcc 0 T hT r)) :=
    (y h).continuous.comp continuous_projIcc
  have hv := piecewise_affine_variation
    (fun r => U (t, Set.projIcc 0 T hT r)) (fun r => y h (Set.projIcc 0 T hT r))
    L (fun s => B s h) (grid t) (N t) (t : ℝ) (hfirst t) (hlast t) (hgrid t)
    (by simpa only [Set.projIcc_val] using hUlast t) hyfirst
    (fun _ _ => hUc.continuousOn) (fun _ _ => hyc.continuousOn) (hdU t) (hdy t)
    (fun j hj => volterra_kernel_interval_integrable T hT U _ (hB.apply_continuousLinearMap h)
      (y h) t _ _ (hinside t j hj).1 (hgrid t j hj) (hinside t j hj).2)
  simpa only [Set.projIcc_val, hUref t, volterraKernel] using hv

end
end PRA
