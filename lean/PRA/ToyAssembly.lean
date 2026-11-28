import PRA.ToyDerivatives
import PRA.MainPropositions

namespace PRA

noncomputable def toyPairedPolynomial (eta s x y z : ℝ) : ℝ :=
  eta*(1-Real.cos s)/2-eta*Real.sin s*z/2+
    (eta*(Real.cos s-1)/4*(x^2+y^2)+eta*Real.sin s*x*y/2+
      eta*(Real.cos s-1)*z^2/2)/2

/- All inputs here refer to the explicit three-rotation model. The paired
   remainder input is left explicit, rather than assumed to follow from a
   GKSL theorem that has not yet been formalized. The Born remainder, linear
   elimination, curvature support, and coefficient assembly are proved. -/
theorem toy_closed_bound_from_paired_remainder
    (eta R s x y z phat eps : ℝ)
    (heta : 0 < eta) (hR : 0 ≤ R) (hs : 0 ≤ s) (hpi : s < Real.pi/2)
    (hball : x^2+y^2+z^2 ≤ R^2)
    (hobs : phat-eps ≤ rotationProbability eta y z)
    (hrem : |(rotationLoss eta x y (z-s)-rotationLoss eta x y z)-
      toyPairedPolynomial eta s x y z| ≤ eta*Real.sqrt 3*R^3/4*s) :
    rotationLoss eta x y (z-s)-rotationLoss eta x y z ≤
      stepBound (eta/2-eta*R^2/8)
        (phat-1/2-eps-eta*R^3/(6*Real.sqrt 2)-eta*R^2/8)
        (eta*Real.sqrt 3*R^3/4) s := by
  have hsin : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs
    (by linarith [Real.pi_pos])
  have hcos : Real.cos s ≤ 1 := Real.cos_le_one s
  have hba : eta*(Real.cos s-1)/4 ≤ eta*Real.sin s/4 := by
    nlinarith [mul_nonneg heta.le hsin,
      mul_nonpos_of_nonneg_of_nonpos heta.le (sub_nonpos.mpr hcos)]
  have hab : 0 ≤ eta*(Real.cos s-1)/4+eta*Real.sin s/4 := by
    rcases hs.eq_or_lt with hz | hp
    · simp [← hz]
    · exact (toy_curvature_signs eta s heta hp hpi).2.2.le
  have hcurv := three_block_ball_upper
    (eta*(Real.cos s-1)/4) (eta*Real.sin s/4) R x y z
    (by positivity) hba hab hball
  have hprob := born_ball_remainder eta R y z heta.le hR
    (by nlinarith [sq_nonneg x])
  change |rotationProbability eta y z-1/2-eta*z/2| ≤ _ at hprob
  have hzlower : phat-1/2-eps-eta*R^3/(6*Real.sqrt 2) ≤ eta*z/2 := by
    have hp := (abs_le.mp hprob).2
    linarith
  have hlinear := mul_le_mul_of_nonneg_left hzlower hsin
  have hr := (le_abs_self _).trans hrem
  dsimp only [toyPairedPolynomial] at hr
  unfold stepBound
  nlinarith

theorem toy_nonzero_repair_condition (eta R phat eps sbar : ℝ)
    (heta : 0 < eta) (hR : 0 < R) (hR2 : R < 2)
    (hbar : 0 < sbar) (hpi : sbar < Real.pi/2) :
    (∃ s ∈ Set.Ioc (0 : ℝ) sbar,
      stepBound (eta/2-eta*R^2/8)
        (phat-1/2-eps-eta*R^3/(6*Real.sqrt 2)-eta*R^2/8)
        (eta*Real.sqrt 3*R^3/4) s < 0) ↔
      eps+eta*R^3/(6*Real.sqrt 2)+eta*R^2/8+eta*Real.sqrt 3*R^3/4 < phat-1/2 := by
  have hc := toy_constants_valid eta R heta hR hR2
  rw [stepBound_negative_exists_iff _ _ _ _ hc.1 hc.2 hbar hpi]
  constructor <;> intro h <;> linarith

end PRA
