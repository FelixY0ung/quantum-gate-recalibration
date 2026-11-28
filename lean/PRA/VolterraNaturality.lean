import PRA.VolterraSymmetry
import PRA.VolterraPiecewiseModel

open Set MeasureTheory
open scoped BigOperators
namespace PRA
section
variable {A D E : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def mappedContinuousPath {X : Type*} [TopologicalSpace X]
    (L : A →L[ℝ] D) (f : C(X, A)) : C(X, D) :=
  ⟨fun x => L (f x), L.continuous.comp f.continuous⟩

noncomputable def mappedVolterraGenerator (L : A →L[ℝ] D)
    (B : ℝ → E →L[ℝ] A) : ℝ → E →L[ℝ] D := fun s => L.comp (B s)

omit [CompleteSpace A] [CompleteSpace D] in
theorem mapped_volterra_generator_integrable (T : ℝ)
    (L : A →L[ℝ] D) (B : ℝ → E →L[ℝ] A) (hB : Integrable B (evolutionTimeMeasure T)) :
    Integrable (mappedVolterraGenerator L B) (evolutionTimeMeasure T) :=
  (ContinuousLinearMap.compL ℝ E A D L).integrable_comp hB

theorem ordered_volterra_naturality (T : ℝ) (hT : 0 ≤ T)
    (L : A →L[ℝ] D) (hMul : ∀ a b, L (a * b) = L a * L b)
    (U : C(EvolutionTime T × EvolutionTime T, A))
    (B : ℝ → E →L[ℝ] A) (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A)) (directions : List E) (t : EvolutionTime T) :
    L (orderedVolterraPath T hT U B hB y0 directions t) =
      orderedVolterraPath T hT (mappedContinuousPath L U) (mappedVolterraGenerator L B)
        (mapped_volterra_generator_integrable T L B hB) (mappedContinuousPath L y0) directions t := by
  induction directions generalizing t with
  | nil => rfl
  | cons h rest hi =>
    rw [ordered_volterra_path_cons, ordered_volterra_path_cons]
    have hI := volterra_kernel_interval_integrable T hT U (fun s => B s h)
      (hB.apply_continuousLinearMap h) (orderedVolterraPath T hT U B hB y0 rest) t
      0 t (le_refl _) t.property.1 t.property.2
    change IntervalIntegrable (fun s => U (t, Set.projIcc 0 T hT s) * B s h *
      orderedVolterraPath T hT U B hB y0 rest (Set.projIcc 0 T hT s)) volume 0 t at hI
    rw [← L.intervalIntegral_comp_comm hI]
    congr 1
    funext s
    rw [hMul, hMul, hi]
    rfl

theorem symmetric_volterra_naturality (T : ℝ) (hT : 0 ≤ T)
    (L : A →L[ℝ] D) (hMul : ∀ a b, L (a * b) = L a * L b)
    (U : C(EvolutionTime T × EvolutionTime T, A))
    (B : ℝ → E →L[ℝ] A) (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A)) {n : ℕ} (v : Fin n → E) (t : EvolutionTime T) :
    L (symmetricVolterraPath T hT U B hB y0 v t) =
      symmetricVolterraPath T hT (mappedContinuousPath L U) (mappedVolterraGenerator L B)
        (mapped_volterra_generator_integrable T L B hB) (mappedContinuousPath L y0) v t := by
  unfold symmetricVolterraPath
  rw [ContinuousMap.sum_apply, ContinuousMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl (fun sigma _ => ordered_volterra_naturality T hT L hMul U B hB y0 _ t)

end
end PRA
