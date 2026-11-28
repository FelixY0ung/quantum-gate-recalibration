import PRA.VolterraKernel

open MeasureTheory
namespace PRA
section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

noncomputable def scalarVolterraGenerator (b : ℝ → A) (s : ℝ) : ℝ →L[ℝ] A :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (b s)

theorem scalar_volterra_generator_apply (b : ℝ → A) (s h : ℝ) :
    scalarVolterraGenerator b s h = h • b s := rfl

theorem scalar_volterra_generator_integrable (T : ℝ) (b : ℝ → A)
    (hb : Integrable b (evolutionTimeMeasure T)) :
    Integrable (scalarVolterraGenerator b) (evolutionTimeMeasure T) :=
  (ContinuousLinearMap.smulRightL ℝ ℝ A (ContinuousLinearMap.id ℝ ℝ)).integrable_comp hb

theorem scalar_volterra_generator_norm (b : ℝ → A) (s h : ℝ) :
    ‖scalarVolterraGenerator b s h‖ = |h| * ‖b s‖ := by
  rw [scalar_volterra_generator_apply, norm_smul, Real.norm_eq_abs]

end
end PRA
