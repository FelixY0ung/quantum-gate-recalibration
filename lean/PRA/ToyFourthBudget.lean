import PRA.PauliCurveBudget
import PRA.ToyZPartialIdentity
import PRA.MixedDerivativeLineLink
import PRA.LinearFunctionalDerivative

namespace PRA

noncomputable def amplifiedThreeRotationCurve (theta h : Fin 3 → ℝ) :
    ℝ → AmplifiedTraceOperator (Fin 2) 2 :=
  fun r => amplifiedPauliCurve 2 2 (theta 2) (h 2) r *
    amplifiedPauliCurve 2 1 (theta 1) (h 1) r * amplifiedPauliCurve 2 0 (theta 0) (h 0) r

theorem amplified_three_curve_channel (theta h : Fin 3 → ℝ) (t : ℝ) :
    amplifiedThreeRotationCurve theta h t = amplifiedTraceMap 2 (threeRotationChannel (theta + t • h)) := by
  simp only [amplifiedThreeRotationCurve, amplifiedPauliCurve, threeRotationChannel,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, amplified_trace_map_mul]

set_option maxHeartbeats 400000 in
theorem amplified_three_curve_contDiff (theta h : Fin 3 → ℝ) (q : ℕ) :
    ContDiff ℝ q (amplifiedThreeRotationCurve theta h) :=
  ((amplified_pauli_curve_contDiff 2 2 (theta 2) (h 2) q).mul
    (amplified_pauli_curve_contDiff 2 1 (theta 1) (h 1) q)).mul
    (amplified_pauli_curve_contDiff 2 0 (theta 0) (h 0) q)

theorem toy_z_partial_third_bound (theta h : Fin 3 → ℝ) :
    |iteratedDeriv 3 (fun t : ℝ => fderiv ℝ (rotationLossFunction 1) (theta + t • h) (zCorrection 1)) 0| ≤
      (|h 0| + |h 1| + |h 2|)^3 / 2 := by
  have he : (fun t : ℝ => fderiv ℝ (rotationLossFunction 1) (theta + t • h) (zCorrection 1)) =
      fun t => qubitBellEffect zTargetDerivative (amplifiedThreeRotationCurve theta h t) := by
    funext t
    rw [rotation_loss_z_partial_identity, amplified_three_curve_channel]
  rw [he]
  have hb := iterated_deriv_linear_functional_bound (amplifiedThreeRotationCurve theta h)
    (qubitBellEffect zTargetDerivative) 3 (amplified_three_curve_contDiff theta h 3) 0
    (1 / 2) ((|h 0| + |h 1| + |h 2|)^3) qubit_bell_z_effect_norm
    (amplified_three_rotation_curve_budget 2 theta h 3 0)
  linarith

theorem toy_unit_z_fourth_bound (theta h : Fin 3 → ℝ) :
    |fourthDirection (rotationLossFunction 1) (zCorrection 1) h theta| ≤
      (|h 0| + |h 1| + |h 2|)^3 / 2 := by
  rw [fourth_direction_partial_curve _ _ _ _ (rotation_loss_smooth_all 1 ⊤)]
  exact toy_z_partial_third_bound theta h

end PRA
