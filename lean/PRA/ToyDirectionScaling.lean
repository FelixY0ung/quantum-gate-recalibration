import PRA.ToyCoefficients

namespace PRA

theorem fourth_direction_correction_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → ℝ) (c h x : E) (s : ℝ) :
    fourthDirection L (s • c) h x = s * fourthDirection L c h x := by
  exact (iteratedFDeriv ℝ 4 L x).toMultilinearMap.cons_smul (fun _ => h) s c

theorem z_correction_scale (s : ℝ) : zCorrection s = s • zCorrection 1 := by
  ext i
  fin_cases i <;> simp [zCorrection]

theorem three_coordinate_l1_ball (h : Fin 3 → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hball : (h 0)^2 + (h 1)^2 + (h 2)^2 ≤ R^2) :
    |h 0| + |h 1| + |h 2| ≤ Real.sqrt 3 * R := by
  have hs : (|h 0| + |h 1| + |h 2|)^2 ≤ 3 * R^2 := by
    nlinarith [sq_abs (h 0), sq_abs (h 1), sq_abs (h 2),
      sq_nonneg (|h 0| - |h 1|), sq_nonneg (|h 0| - |h 2|), sq_nonneg (|h 1| - |h 2|)]
  have hr : (Real.sqrt 3 * R)^2 = 3 * R^2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [Real.sqrt_nonneg (3 : ℝ), mul_nonneg (Real.sqrt_nonneg (3 : ℝ)) hR,
    add_nonneg (add_nonneg (abs_nonneg (h 0)) (abs_nonneg (h 1))) (abs_nonneg (h 2))]

end PRA
