import PRA.ToyCoefficients

namespace PRA

theorem rotation_loss_smooth_all (eta : ℝ) (r : WithTop ℕ∞) :
    ContDiff ℝ r (rotationLossFunction eta) := by
  have h0 : ContDiff ℝ r (fun theta : Fin 3 → ℝ => theta 0 / 2) :=
    (contDiff_apply ℝ ℝ 0).div_const 2
  have h1 : ContDiff ℝ r (fun theta : Fin 3 → ℝ => theta 1 / 2) :=
    (contDiff_apply ℝ ℝ 1).div_const 2
  have h2 : ContDiff ℝ r (fun theta : Fin 3 → ℝ => theta 2 / 2) :=
    (contDiff_apply ℝ ℝ 2).div_const 2
  have hf := (h0.cos.mul h1.cos |>.mul h2.cos).add (h0.sin.mul h1.sin |>.mul h2.sin)
  exact (contDiff_const.mul (contDiff_const.sub (hf.pow 2))).add contDiff_const

theorem rotation_probability_smooth_all (eta : ℝ) (r : WithTop ℕ∞) :
    ContDiff ℝ r (rotationProbabilityFunction eta) := by
  exact (contDiff_const.add
    ((contDiff_const.mul (contDiff_apply ℝ ℝ 2).sin).mul
      (contDiff_apply ℝ ℝ 1).cos)).div_const 2

theorem rotation_loss_iterated_derivative_depolarizing_factor
    (eta : ℝ) (theta : Fin 3 → ℝ) (q : ℕ) (v : Fin (q + 1) → (Fin 3 → ℝ)) :
    iteratedFDeriv ℝ (q + 1) (rotationLossFunction eta) theta v =
      eta * iteratedFDeriv ℝ (q + 1) (rotationLossFunction 1) theta v := by
  have he : rotationLossFunction eta = eta • rotationLossFunction 1 + (fun _ => 3 * (1 - eta) / 4) := by
    funext z
    simp only [rotationLossFunction, rotationLoss, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hf1 : ContDiffAt ℝ (q + 1) (rotationLossFunction 1) theta :=
    (rotation_loss_smooth_all 1 (q + 1)).contDiffAt
  have ha := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := q + 1) (x := theta)
    (f := eta • rotationLossFunction 1) (g := fun _ => 3 * (1 - eta) / 4)
    (hf1.const_smul eta) contDiffAt_const
  have hs := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := q + 1) (x := theta) (a := eta) hf1
  rw [he, ha, hs, iteratedFDeriv_succ_const]
  simp

end PRA
