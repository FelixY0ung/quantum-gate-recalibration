import PRA.FiniteCountBudgetWitness
import PRA.ToyDerivatives

namespace PRA

theorem rotation_axis_loss_difference (eta z s : ℝ) :
    rotationLoss eta 0 0 z-rotationLoss eta 0 0 (z-s) =
      eta/2*(Real.cos (z-s)-Real.cos z) := by
  have hz : Real.cos z = 2*Real.cos (z/2)^2-1 := by
    simpa only [show 2*(z/2)=z by ring] using Real.cos_two_mul (z/2)
  have hzs : Real.cos (z-s) = 2*Real.cos ((z-s)/2)^2-1 := by
    simpa only [show 2*((z-s)/2)=z-s by ring] using Real.cos_two_mul ((z-s)/2)
  simp only [rotationLoss, rotationTrace, zero_div, Real.cos_zero, Real.sin_zero,
    one_mul, zero_mul, add_zero, hz, hzs]
  ring

theorem finite_count_axis_model_gain :
    (15182779615/10000000000000 : ℝ) <
      rotationLoss (19/20) 0 0 (1/10)-rotationLoss (19/20) 0 0 (1/10-1/25) ∧
    rotationLoss (19/20) 0 0 (1/10)-rotationLoss (19/20) 0 0 (1/10-1/25) <
      (15182779625/10000000000000 : ℝ) := by
  rw [rotation_axis_loss_difference]
  norm_num only [show (1/10-1/25 : ℝ)=3/50 by norm_num,
    show ((19/20 : ℝ)/2)=19/40 by norm_num]
  convert finite_count_axis_actual_gain_interval using 1 <;> norm_num

theorem finite_count_zero_model_damage :
    (37994933/100000000000 : ℝ) <
      rotationLoss (19/20) 0 0 (-1/25)-rotationLoss (19/20) 0 0 0 ∧
    rotationLoss (19/20) 0 0 (-1/25)-rotationLoss (19/20) 0 0 0 <
      (37994934/100000000000 : ℝ) := by
  have h := rotation_axis_loss_difference (19/20) 0 (1/25)
  have he : rotationLoss (19/20) 0 0 (-1/25)-rotationLoss (19/20) 0 0 0 =
      (19/40)*(1-Real.cos (1/25)) := by
    simp only [zero_sub, Real.cos_zero, Real.cos_neg] at h
    linarith
  rw [he]
  exact finite_count_zero_damage_interval

end PRA
