import Mathlib

open MeasureTheory ProbabilityTheory Set
namespace PRA

theorem gaussian_left_density_order (a x : ℝ) (ha : 0 ≤ a) (hx : x ≤ 0) :
    gaussianPDFReal a 1 x ≤ gaussianPDFReal (-a) 1 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hx ha]

theorem gaussian_right_density_order (a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    gaussianPDFReal (-a) 1 x ≤ gaussianPDFReal a 1 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hx ha]

theorem gaussian_left_tail_shift (a : ℝ) :
    gaussianReal a 1 (Iic 0) = gaussianReal 0 1 (Iic (-a)) := by
  have h := congrArg (fun μ : Measure ℝ => μ (Iic 0))
    (gaussianReal_map_add_const (μ := 0) (v := 1) a)
  dsimp only at h
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic] at h
  have hpre : (fun x : ℝ => x+a) ⁻¹' Iic 0 = Iic (-a) := by
    ext x
    simp only [mem_preimage, mem_Iic]
    constructor <;> intro hx <;> linarith
  simpa only [zero_add, hpre] using h.symm

theorem gaussian_reflected_tail (a : ℝ) :
    gaussianReal (-a) 1 (Ioi 0) = gaussianReal a 1 (Iic 0) := by
  have hmap : (gaussianReal a 1).map (fun x : ℝ => -x) = gaussianReal (-a) 1 := by
    simpa using gaussianReal_map_const_mul (μ := a) (v := 1) (-1)
  have h := congrArg (fun μ : Measure ℝ => μ (Ioi 0)) hmap
  dsimp only at h
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi] at h
  have hpre : (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 := by
    ext x
    simp
  have hz : gaussianReal a 1 ({0} : Set ℝ) = 0 :=
    (gaussianReal_absolutelyContinuous a (by norm_num)) (measure_singleton 0)
  have htail : gaussianReal a 1 (Iio 0) = gaussianReal a 1 (Iic 0) :=
    measure_congr (Iio_ae_eq_Iic' hz)
  rw [hpre, htail] at h
  exact h.symm

/- Exact one-dimensional Gaussian overlap. The normal CDF at -a is the
   Gaussian measure of Iic(-a); no numerical CDF approximation is used. -/
theorem scalar_gaussian_overlap (a : ℝ) (ha : 0 ≤ a) :
    (∫⁻ x : ℝ, min (gaussianPDF a 1 x) (gaussianPDF (-a) 1 x)) =
      2*gaussianReal 0 1 (Iic (-a)) := by
  have heq : (fun x : ℝ => min (gaussianPDF a 1 x) (gaussianPDF (-a) 1 x)) =
      (Iic (0 : ℝ)).indicator (gaussianPDF a 1)+
      (Ioi (0 : ℝ)).indicator (gaussianPDF (-a) 1) := by
    funext x
    change min (gaussianPDF a 1 x) (gaussianPDF (-a) 1 x) =
      (if x ≤ 0 then gaussianPDF a 1 x else 0)+(if 0 < x then gaussianPDF (-a) 1 x else 0)
    by_cases hx : x ≤ 0
    · have hno : x ∉ Ioi (0 : ℝ) := not_lt.mpr hx
      simp only [if_pos hx, if_neg (not_lt.mpr hx), add_zero]
      apply min_eq_left
      exact ENNReal.ofReal_le_ofReal (gaussian_left_density_order a x ha hx)
    · have hpos : 0 < x := lt_of_not_ge hx
      simp only [if_neg hx, if_pos hpos, zero_add]
      apply min_eq_right
      exact ENNReal.ofReal_le_ofReal (gaussian_right_density_order a x ha hpos.le)
  rw [heq]
  change (∫⁻ x : ℝ, (Iic 0).indicator (gaussianPDF a 1) x+
    (Ioi 0).indicator (gaussianPDF (-a) 1) x) = _
  rw [lintegral_add_left ((measurable_gaussianPDF a 1).indicator measurableSet_Iic)]
  rw [lintegral_indicator measurableSet_Iic, lintegral_indicator measurableSet_Ioi]
  rw [← gaussianReal_apply a (by norm_num) (Iic 0),
      ← gaussianReal_apply (-a) (by norm_num) (Ioi 0),
      gaussian_reflected_tail, gaussian_left_tail_shift]
  rw [two_mul]

end PRA
