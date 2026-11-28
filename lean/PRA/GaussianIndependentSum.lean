import PRA.GaussianMoments

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace PRA

theorem independent_complex_mgf_add {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu] (X Y : Ω → ℝ)
    (hX : AEMeasurable X mu) (hY : AEMeasurable Y mu) (hI : IndepFun X Y mu) (z : ℂ) :
    complexMGF (fun w => X w+Y w) mu z = complexMGF X mu z*complexMGF Y mu z := by
  have hp := (indepFun_iff_map_prod_eq_prod_map_map hX hY).1 hI
  calc
    _ = ∫ p : ℝ × ℝ, Complex.exp (z*p.1)*Complex.exp (z*p.2)
        ∂mu.map (fun w => (X w,Y w)) := by
      rw [integral_map (hX.prodMk hY)
        ((show Measurable (fun p : ℝ × ℝ => Complex.exp (z*p.1)*Complex.exp (z*p.2)) by
          fun_prop).aestronglyMeasurable)]
      simp only [complexMGF, Complex.ofReal_add, mul_add, Complex.exp_add]
    _ = _ := by
      rw [hp, integral_prod_mul (fun x : ℝ => Complex.exp (z*x)) (fun y : ℝ => Complex.exp (z*y))]
      change complexMGF id (mu.map X) z*complexMGF id (mu.map Y) z = _
      rw [complexMGF_id_map hX, complexMGF_id_map hY]

theorem gaussian_independent_sum {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu] (X Y : Ω → ℝ)
    (mx my : ℝ) (vx vy : ℝ≥0)
    (hX : mu.map X = gaussianReal mx vx) (hY : mu.map Y = gaussianReal my vy)
    (hI : IndepFun X Y mu) :
    mu.map (fun w => X w+Y w) = gaussianReal (mx+my) (vx+vy) := by
  have hXm : AEMeasurable X mu := aemeasurable_of_map_neZero (by rw [hX]; infer_instance)
  have hYm : AEMeasurable Y mu := aemeasurable_of_map_neZero (by rw [hY]; infer_instance)
  apply Measure.ext_of_complexMGF_id_eq
  rw [complexMGF_id_map (hXm.add hYm)]
  funext z
  rw [independent_complex_mgf_add mu X Y hXm hYm hI z,
    complexMGF_gaussianReal hX z, complexMGF_gaussianReal hY z,
    complexMGF_id_gaussianReal, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end PRA
