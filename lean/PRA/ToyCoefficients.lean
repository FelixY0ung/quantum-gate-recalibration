import PRA.ToyDerivatives
import PRA.DirectionalJetLink

namespace PRA

noncomputable def rotationLossFunction (eta : ℝ) (theta : Fin 3 → ℝ) : ℝ :=
  rotationLoss eta (theta 0) (theta 1) (theta 2)

noncomputable def rotationProbabilityFunction (eta : ℝ) (theta : Fin 3 → ℝ) : ℝ :=
  rotationProbability eta (theta 1) (theta 2)

def zCorrection (s : ℝ) : Fin 3 → ℝ := ![0,0,s]

theorem rotation_loss_contDiff (eta : ℝ) : ContDiff ℝ 2 (rotationLossFunction eta) := by
  have h0 : ContDiff ℝ 2 (fun theta : Fin 3 → ℝ => theta 0/2) :=
    (contDiff_apply ℝ ℝ 0).div_const 2
  have h1 : ContDiff ℝ 2 (fun theta : Fin 3 → ℝ => theta 1/2) :=
    (contDiff_apply ℝ ℝ 1).div_const 2
  have h2 : ContDiff ℝ 2 (fun theta : Fin 3 → ℝ => theta 2/2) :=
    (contDiff_apply ℝ ℝ 2).div_const 2
  have hf := (h0.cos.mul h1.cos |>.mul h2.cos).add (h0.sin.mul h1.sin |>.mul h2.sin)
  exact (contDiff_const.mul (contDiff_const.sub (hf.pow 2))).add contDiff_const

theorem rotation_probability_contDiff (eta : ℝ) : ContDiff ℝ 2 (rotationProbabilityFunction eta) := by
  exact (contDiff_const.add
    ((contDiff_const.mul (contDiff_apply ℝ ℝ 2).sin).mul
      (contDiff_apply ℝ ℝ 1).cos)).div_const 2

theorem rotation_paired_coefficients (eta s : ℝ) (h : Fin 3 → ℝ) :
    quadraticEval h (pairedLossCoefficients (rotationLossFunction eta) 0 (zCorrection s)) =
      -eta*Real.sin s*h 2/2+
        (eta*(Real.cos s-1)/4*((h 0)^2+(h 1)^2)+eta*Real.sin s*h 0*h 1/2+
          eta*(Real.cos s-1)*(h 2)^2/2)/2 := by
  have heq : pairedCurve (rotationLossFunction eta) (0-zCorrection s) 0 h =
      fun t => rotationLoss eta (h 0*t) (h 1*t) (h 2*t-s)-
        rotationLoss eta (h 0*t) (h 1*t) (h 2*t) := by
    funext t
    simp [pairedCurve, rotationLossFunction, zCorrection, mul_comm, sub_eq_add_neg, add_comm]
  have hd := paired_curve_first_second (rotationLossFunction eta)
    (rotation_loss_contDiff eta) (0-zCorrection s) 0 h 0
  rw [heq] at hd
  rw [paired_derivative_coefficients_eval, ← hd.1, ← hd.2,
    (rotation_paired_loss_derivatives eta s (h 0) (h 1) (h 2)).1,
    (rotation_paired_loss_derivatives eta s (h 0) (h 1) (h 2)).2]

theorem rotation_probability_derivative_coefficients (eta : ℝ) (h : Fin 3 → ℝ) :
    fderiv ℝ (rotationProbabilityFunction eta) 0 h = eta*h 2/2 ∧
    fderiv ℝ (fderiv ℝ (rotationProbabilityFunction eta)) 0 h h = 0 := by
  have heq : (fun t : ℝ => rotationProbabilityFunction eta (0+t • h)) =
      fun t => rotationProbability eta (h 1*t) (h 2*t) := by
    funext t
    simp [rotationProbabilityFunction, mul_comm]
  have hd1 := (line_first_derivative (rotationProbabilityFunction eta)
    (rotation_probability_contDiff eta) 0 h 0).deriv
  have hd2 := (line_second_derivative (rotationProbabilityFunction eta)
    (rotation_probability_contDiff eta) 0 h 0).deriv
  rw [heq, (rotation_probability_jet eta (h 1) (h 2)).first.deriv] at hd1
  rw [heq, (rotation_probability_jet eta (h 1) (h 2)).second.deriv] at hd2
  constructor
  · simpa [directionalJet] using hd1.symm
  · simpa [directionalJet, iteratedFDeriv_two_apply] using hd2.symm

end PRA
