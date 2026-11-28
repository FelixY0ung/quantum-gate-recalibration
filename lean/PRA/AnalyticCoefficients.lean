import PRA.PairedTaylor
import PRA.QuadraticCertificate

namespace PRA
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- These are the actual first and second derivative differences; arbitrary
   surrogate coefficient arrays are not substituted for them. -/
noncomputable def pairedLossCoefficients (L : E → ℝ) (xe c : E) : QuadraticCoefficients E :=
  ⟨fderiv ℝ L (xe-c)-fderiv ℝ L xe,
    fderiv ℝ (fderiv ℝ L) (xe-c)-fderiv ℝ (fderiv ℝ L) xe⟩

theorem paired_derivative_coefficients_eval (L : E → ℝ) (xe c h : E) :
    quadraticEval h (pairedLossCoefficients L xe c) =
      pairedJet 1 L (xe-c) xe h 0+pairedJet 2 L (xe-c) xe h 0/2 := by
  simp [quadraticEval, pairedLossCoefficients, pairedJet, directionalJet,
    iteratedFDeriv_two_apply]

theorem paired_analytic_remainder (L : E → ℝ) (xe c h : E) (Kc kappa : ℝ)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 4 L (xe+t • h-v • c))
    (hbudget : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |fourthDirection L c h (xe+t • h-v • c)| ≤ Kc*kappa^3/2) :
    |(L (xe+h-c)-L (xe+h))-(L (xe-c)-L xe)-
      quadraticEval h (pairedLossCoefficients L xe c)| ≤ Kc*kappa^3/12 := by
  have hr := paired_loss_taylor_from_fourth_budget L xe c h Kc kappa hs hbudget
  rw [paired_derivative_coefficients_eval]
  have heq : xe+h-c = xe-c+h := by abel
  convert hr using 1
  congr 1
  simp only [pairedCurve, one_smul, zero_smul, add_zero, heq]
  ring

end
end PRA
