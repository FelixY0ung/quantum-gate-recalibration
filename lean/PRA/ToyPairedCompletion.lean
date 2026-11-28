import PRA.ToyFourthBudget
import PRA.ToyDirectionScaling
import PRA.ThreePulseBudget
import PRA.ToyAssembly

namespace PRA

theorem toy_actual_fourth_budget (eta s R : ℝ) (theta h : Fin 3 → ℝ)
    (heta : 0 ≤ eta) (hs : 0 ≤ s) (hR : 0 ≤ R)
    (hball : (h 0)^2 + (h 1)^2 + (h 2)^2 ≤ R^2) :
    |fourthDirection (rotationLossFunction eta) (zCorrection s) h theta| ≤
      (eta * s) * (Real.sqrt 3 * R)^3 / 2 := by
  have he : fourthDirection (rotationLossFunction eta) (zCorrection s) h theta =
      eta * fourthDirection (rotationLossFunction 1) (zCorrection s) h theta :=
    rotation_loss_iterated_derivative_depolarizing_factor eta theta 3 _
  rw [he, z_correction_scale s, fourth_direction_correction_smul, abs_mul,
    abs_mul, abs_of_nonneg heta, abs_of_nonneg hs]
  have hb := toy_unit_z_fourth_bound theta h
  have hl := three_coordinate_l1_ball h R hR hball
  have hn : 0 ≤ |h 0| + |h 1| + |h 2| := by positivity
  have hp := pow_le_pow_left₀ hn hl 3
  calc
    eta * (s * |fourthDirection (rotationLossFunction 1) (zCorrection 1) h theta|) ≤
        eta * (s * ((Real.sqrt 3 * R)^3 / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb.trans (by linarith)) hs) heta
    _ = (eta * s) * (Real.sqrt 3 * R)^3 / 2 := by ring

theorem toy_actual_paired_remainder (eta R s x y z : ℝ)
    (heta : 0 ≤ eta) (hR : 0 ≤ R) (hs : 0 ≤ s)
    (hball : x^2 + y^2 + z^2 ≤ R^2) :
    |(rotationLoss eta x y (z-s) - rotationLoss eta x y z) -
      toyPairedPolynomial eta s x y z| ≤ eta * Real.sqrt 3 * R^3 / 4 * s := by
  let h : Fin 3 → ℝ := ![x,y,z]
  have hball' : (h 0)^2 + (h 1)^2 + (h 2)^2 ≤ R^2 := hball
  have hr := paired_analytic_remainder (rotationLossFunction eta) 0 (zCorrection s) h
    (eta * s) (Real.sqrt 3 * R)
    (fun _ _ _ _ => (rotation_loss_smooth_all eta 4).contDiffAt)
    (fun _ _ _ _ => toy_actual_fourth_budget eta s R _ h heta hs hR hball')
  have hc := (rotation_paired_loss_jet eta s x y z).value
  have hpoly := rotation_paired_coefficients eta s h
  have hshift : rotationLossFunction eta (0 + h - zCorrection s) = rotationLoss eta x y (z-s) := by
    change rotationLoss eta (0+x-0) (0+y-0) (0+z-s) = _
    simp only [zero_add, sub_zero]
  have hplain : rotationLossFunction eta (0 + h) = rotationLoss eta x y z := by
    change rotationLoss eta (0+x) (0+y) (0+z) = _
    simp only [zero_add]
  have hzero : rotationLossFunction eta (0 - zCorrection s) - rotationLossFunction eta 0 =
      eta * (1 - Real.cos s) / 2 := by
    change rotationLoss eta (0-0) (0-0) (0-s) - rotationLoss eta 0 0 0 = _
    simpa only [mul_zero, zero_sub, sub_zero] using hc
  rw [hshift, hplain, hzero, hpoly] at hr
  have hroot : (Real.sqrt 3)^3 = 3 * Real.sqrt 3 := by
    rw [pow_succ, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hconst : (eta * s) * (Real.sqrt 3 * R)^3 / 12 = eta * Real.sqrt 3 * R^3 / 4 * s := by
    rw [mul_pow, hroot]
    ring
  rw [hconst] at hr
  convert hr using 1
  congr 1
  dsimp only [toyPairedPolynomial, h]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp only [show (![x,y,z] : Fin 3 → ℝ) 2 = z from rfl]
  ring

theorem toy_closed_bound_from_actual_model (eta R s x y z phat eps : ℝ)
    (heta : 0 < eta) (hR : 0 ≤ R) (hs : 0 ≤ s) (hpi : s < Real.pi/2)
    (hball : x^2+y^2+z^2 ≤ R^2)
    (hobs : phat-eps ≤ rotationProbability eta y z) :
    rotationLoss eta x y (z-s)-rotationLoss eta x y z ≤
      stepBound (eta/2-eta*R^2/8)
        (phat-1/2-eps-eta*R^3/(6*Real.sqrt 2)-eta*R^2/8)
        (eta*Real.sqrt 3*R^3/4) s :=
  toy_closed_bound_from_paired_remainder eta R s x y z phat eps heta hR hs hpi hball hobs
    (toy_actual_paired_remainder eta R s x y z heta.le hR hs hball)

end PRA
