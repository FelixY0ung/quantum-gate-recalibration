import PRA.TrigonometricWitness

namespace PRA

/- Exact Rayleigh-quotient calculation for the 3-by-3 Hessian block.
   It is independent of a numerical eigensolver. -/
theorem three_block_quadratic_upper (a b x y z : ℝ) (hb : 0 ≤ b) (hba : a ≤ b) :
    a*(x^2+y^2)+2*b*x*y+2*a*z^2 ≤ (a+b)*(x^2+y^2+z^2) := by
  have h1 := mul_nonneg hb (sq_nonneg (x-y))
  have h2 := mul_nonneg (sub_nonneg.mpr hba) (sq_nonneg z)
  nlinarith

theorem three_block_ball_upper (a b R x y z : ℝ) (hb : 0 ≤ b) (hba : a ≤ b)
    (hab : 0 ≤ a+b) (hball : x^2+y^2+z^2 ≤ R^2) :
    (a*(x^2+y^2)+2*b*x*y+2*a*z^2)/2 ≤ R^2*(a+b)/2 := by
  have h1 := three_block_quadratic_upper a b x y z hb hba
  have h2 := mul_le_mul_of_nonneg_left hball hab
  nlinarith

theorem three_block_ball_attains (a b R : ℝ) :
    (R/Real.sqrt 2)^2+(R/Real.sqrt 2)^2+(0 : ℝ)^2 = R^2 ∧
    (a*((R/Real.sqrt 2)^2+(R/Real.sqrt 2)^2)+
      2*b*(R/Real.sqrt 2)*(R/Real.sqrt 2)+2*a*(0 : ℝ)^2)/2 = R^2*(a+b)/2 := by
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (R/Real.sqrt 2)^2 = R^2/2 := by rw [div_pow, hs]
  constructor
  · rw [hsq]
    ring
  · linear_combination (a+b)*hsq

theorem toy_curvature_signs (eta s : ℝ) (heta : 0 < eta) (hs : 0 < s) (hpi : s < Real.pi/2) :
    0 < eta*(Real.sin s)/4 ∧
    eta*(Real.cos s-1)/4 ≤ eta*(Real.sin s)/4 ∧
    0 < eta*(Real.cos s-1)/4+eta*(Real.sin s)/4 := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hs (by linarith [Real.pi_pos])
  have hcos := Real.cos_pos_of_mem_Ioo (x := s) ⟨by linarith [Real.pi_pos], hpi⟩
  have hcos1 := Real.cos_le_one s
  have hp := mul_pos hsin hcos
  have hsum : 1 < Real.sin s+Real.cos s := by nlinarith [Real.sin_sq_add_cos_sq s]
  have he := mul_pos heta (show 0 < Real.sin s+Real.cos s-1 by linarith)
  refine ⟨by positivity, ?_, ?_⟩ <;> nlinarith

end PRA
