import PRA.TrigonometricTaylor
import PRA.TrigonometricWitness

namespace PRA

theorem finite_count_tail_decimal_upper :
    2*Real.exp (-(98/25 : ℝ)) < (39683/1000000 : ℝ) := by
  have he := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 49/100 by norm_num) 7
  have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤
    ∑ i ∈ Finset.range 7, (49/100 : ℝ)^i/i.factorial) he 8
  have hexp : (2000000/39683 : ℝ) < Real.exp (98/25) := by
    have harg : (98/25 : ℝ) = (8 : ℕ)*(49/100) := by norm_num
    rw [harg, Real.exp_nat_mul]
    exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial]) hp
  rw [Real.exp_neg]
  change 2/Real.exp (98/25) < (39683/1000000 : ℝ)
  apply (div_lt_iff₀ (Real.exp_pos (98/25 : ℝ))).2
  linarith only [hexp]

theorem logarithm_forty_upper : Real.log 40 < (3689/1000 : ℝ) := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 40)).2
  have he := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3689/8000 by norm_num) 7
  have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤
    ∑ i ∈ Finset.range 7, (3689/8000 : ℝ)^i/i.factorial) he 8
  have harg : (3689/1000 : ℝ) = (8 : ℕ)*(3689/8000) := by norm_num
  rw [harg, Real.exp_nat_mul]
  exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial]) hp

theorem finite_count_axis_gap :
    (384842/10000000 : ℝ) < (19/40)*Real.sin (1/10)-
      ((19/20)*(1/5)^3/(6*Real.sqrt 2)+(19/20)*(1/5)^2/8+
        (19/20)*Real.sqrt 3*(1/5)^3/4) := by
  have hs := (abs_le.mp (sine_cubic_remainder (1/10))).1
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 1/10)] at hs
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h2lo : (141421/100000 : ℝ) ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have h3hi : Real.sqrt 3 ≤ (173206/100000 : ℝ) := by nlinarith [Real.sqrt_nonneg 3]
  have hi : ((19/20)*(1/5)^3/(6*Real.sqrt 2) : ℝ) ≤
      (19/20)*(1/5)^3/(6*(141421/100000)) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  nlinarith

theorem finite_count_sufficient_budget_4982 :
    2*Real.log 40 /
      ((19/40)*Real.sin (1/10)-
        ((19/20)*(1/5)^3/(6*Real.sqrt 2)+(19/20)*(1/5)^2/8+
          (19/20)*Real.sqrt 3*(1/5)^3/4))^2 < (4982 : ℝ) := by
  have hg := finite_count_axis_gap
  have hl := logarithm_forty_upper
  have hsq : (384842/10000000 : ℝ)^2 <
      ((19/40)*Real.sin (1/10)-
        ((19/20)*(1/5)^3/(6*Real.sqrt 2)+(19/20)*(1/5)^2/8+
          (19/20)*Real.sqrt 3*(1/5)^3/4))^2 := by nlinarith
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) <
    ((19/40)*Real.sin (1/10)-
      ((19/20)*(1/5)^3/(6*Real.sqrt 2)+(19/20)*(1/5)^2/8+
        (19/20)*Real.sqrt 3*(1/5)^3/4))^2)).2
  nlinarith

theorem finite_count_axis_actual_gain_interval :
    (15182779615/10000000000000 : ℝ) <
      (19/40)*(Real.cos (3/50)-Real.cos (1/10)) ∧
    (19/40)*(Real.cos (3/50)-Real.cos (1/10)) <
      (15182779625/10000000000000 : ℝ) := by
  have h1 := abs_le.mp (cosine_taylor_eight (3/50) (by norm_num))
  have h2 := abs_le.mp (cosine_taylor_eight (1/10) (by norm_num))
  constructor <;> norm_num at * <;> linarith

theorem finite_count_zero_damage_interval :
    (37994933/100000000000 : ℝ) < (19/40)*(1-Real.cos (1/25)) ∧
    (19/40)*(1-Real.cos (1/25)) < (37994934/100000000000 : ℝ) := by
  have h := abs_le.mp (cosine_taylor_eight (1/25) (by norm_num))
  constructor <;> norm_num at * <;> linarith

end PRA
