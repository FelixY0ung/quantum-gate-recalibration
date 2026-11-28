import Mathlib

open Filter Set
open scoped Topology
namespace PRA
section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem affine_fixed_point_resolvent (K : E →L[ℝ] (F →L[ℝ] F)) (y0 : F) (y : E → F)
    (x : E) (hnorm : ‖K x‖ < 1) (hfix : y x = y0 + K x (y x)) :
    y x = Ring.inverse (1 - K x) y0 := by
  have hunit : IsUnit (1 - K x) := (Units.oneSub (K x) hnorm).isUnit
  have he : (1 - K x) (y x) = y0 := by
    change y x - K x (y x) = y0
    exact sub_eq_iff_eq_add.mpr hfix
  have hi : Ring.inverse (1 - K x) ((1 - K x) (y x)) = y x := by
    change (Ring.inverse (1 - K x) * (1 - K x)) (y x) = y x
    rw [Ring.inverse_mul_cancel _ hunit]
    rfl
  rw [he] at hi
  exact hi.symm

theorem affine_fixed_point_analyticAt (K : E →L[ℝ] (F →L[ℝ] F)) (y0 : F) (y : E → F)
    (hfix : ∀ᶠ x in 𝓝 (0 : E), y x = y0 + K x (y x)) : AnalyticAt ℝ y 0 := by
  have houter : AnalyticAt ℝ (fun z : F →L[ℝ] F => Ring.inverse (1 - z)) (K 0) := by
    simpa only [map_zero] using analyticAt_inverse_one_sub ℝ (F →L[ℝ] F)
  have hres := ((ContinuousLinearMap.apply ℝ F y0).analyticAt _).comp
    (houter.comp (K.analyticAt 0))
  have hc : ContinuousAt (fun x : E => ‖K x‖) 0 := by fun_prop
  have hevent : ∀ᶠ x in 𝓝 (0 : E), ‖K x‖ < 1 :=
    hc.eventually (isOpen_Iio.mem_nhds (by simp))
  apply hres.congr
  filter_upwards [hevent, hfix] with x hn hx
  exact (affine_fixed_point_resolvent K y0 y x hn hx).symm

end
end PRA
