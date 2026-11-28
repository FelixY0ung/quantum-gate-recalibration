import PRA.TrigonometricWitness
import PRA.FiniteStep

namespace PRA

/- This certifies the sign needed for the repair decision. It deliberately
   does not claim the manuscript's much narrower decimal interval. -/
theorem finite_count_bound_strictly_negative :
    stepBound (1881/4000) (517/20000-19/(15000*Real.sqrt 2))
      (19*Real.sqrt 3/10000) (1/25) < -(49/100000 : ℝ) := by
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2lo : (14142/10000 : ℝ) ≤ Real.sqrt 2 := by nlinarith
  have hs3hi : Real.sqrt 3 ≤ (17321/10000 : ℝ) := by nlinarith [Real.sqrt_nonneg 3]
  have hrho : 19/(15000*Real.sqrt 2) ≤ (19/(15000*(14142/10000)) : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hb : (517/20000-19/(15000*(14142/10000)) : ℝ) ≤
      517/20000-19/(15000*Real.sqrt 2) := by linarith
  have hbn : 0 ≤ (517/20000-19/(15000*Real.sqrt 2) : ℝ) := by
    nlinarith
  have hsin : (1/25 : ℝ)-(1/25 : ℝ)^3/6 ≤ Real.sin (1/25) := by
    have h := sine_cubic_remainder (1/25)
    have hh := (abs_le.mp h).1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1/25)] at hh
    linarith
  have hcos : 1-Real.cos (1/25) ≤ (1/25 : ℝ)^2/2 := by
    exact (le_abs_self _).trans (cosine_quadratic_remainder (1/25))
  have hq : (19*Real.sqrt 3/10000 : ℝ) ≤ 19*(17321/10000)/10000 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hcos (by norm_num : (0 : ℝ) ≤ 1881/4000)
  have h2 := mul_le_mul hb hsin (by norm_num) hbn
  have h3 := mul_le_mul_of_nonneg_right hq (by norm_num : (0 : ℝ) ≤ 1/25)
  unfold stepBound
  linarith

/- The chosen conservative half-width 0.014 at N=10000 has a Hoeffding
   failure bound below 0.05. This is an exact exponential inequality, separate
   from the still-to-be-formalized Bernoulli Hoeffding probability theorem. -/
theorem finite_count_tail_constant :
    2*Real.exp (-2*(10000 : ℝ)*(7/500)^2) < 1/20 := by
  have he := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 49/100 by norm_num)
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1+49/100+(49/100)^2/2) he 8
  have h40 : (40 : ℝ) < Real.exp (98/25) := by
    have harg : (98/25 : ℝ) = (8 : ℕ)*(49/100) := by norm_num
    rw [harg, Real.exp_nat_mul]
    exact lt_of_lt_of_le (by norm_num) hp
  have harg : -2*(10000 : ℝ)*(7/500)^2 = -(98/25 : ℝ) := by norm_num
  rw [harg, Real.exp_neg]
  have hepos := Real.exp_pos (98/25 : ℝ)
  have hinv : (Real.exp (98/25))⁻¹ < 1/40 := by
    rw [← one_div]
    apply (div_lt_div_iff₀ hepos (by norm_num : (0 : ℝ) < 40)).2
    linarith
  linarith

end PRA
