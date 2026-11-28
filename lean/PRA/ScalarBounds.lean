import Mathlib

namespace PRA

/- Scalar last step of the restricted-subspace bound (eq. fidelity-bound).
   The actual diagnostic norm inequality is separately checked in Geometry. -/
theorem restricted_scalar_bound
    (z y ε L r σ : ℝ) (hz : 0 ≤ z) (hL : 0 ≤ L)
    (hzr : z ≤ r) (hgap : 0 < σ - L*r/2)
    (hdiag : σ*z ≤ y + ε + L*z^2/2) :
    z ≤ (y + ε)/(σ - L*r/2) := by
  apply (le_div_iff₀ hgap).2
  have hzr' : L*z*z ≤ L*r*z := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hzr hL) hz
  nlinarith

/- Choi squared-distance/purity algebra: the matrix identities supplying
   target purity and the trace inner product are not asserted by this lemma. -/
theorem purity_loss_identity (overlap purity distance : ℝ)
    (h : distance = purity + 1 - 2*overlap) :
    1-overlap = distance/2 + (1-purity)/2 := by linarith

theorem quadratic_loss_change (x c w : ℝ) :
    w*(x-c)^2 - w*x^2 = w*c^2 - 2*w*x*c := by ring

theorem c_opt_scalar_decrease (v h σ c w : ℝ)
    (hd : 0 < σ^2+h^2*v) :
    4*c^2*w^2*v - 4*c^2*w^2*(v-v^2*h^2/(σ^2+h^2*v)) =
      4*(h*v*w*c)^2/(σ^2+h^2*v) := by
  field_simp
  ring

theorem c_opt_scalar_nonnegative (v h σ c w : ℝ)
    (hd : 0 < σ^2+h^2*v) :
    0 ≤ 4*(h*v*w*c)^2/(σ^2+h^2*v) := by positivity

/- The exact sharp polynomial optimization underlying the Born remainder. -/
theorem cubic_ball_bound (z y R : ℝ) (hz : 0 ≤ z) (hR : 0 ≤ R)
    (hball : z^2+y^2 ≤ R^2) :
    z^3/6 + z*y^2/2 ≤ R^3/(3*Real.sqrt 2) := by
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  let A := R/Real.sqrt 2
  have hA : 0 ≤ A := div_nonneg hR hspos.le
  have hA2 : 2*A^2 = R^2 := by
    dsimp [A]
    rw [div_pow, hs]
    ring
  have hA3 : 2*A^3 = R^3/Real.sqrt 2 := by
    calc
      2*A^3 = (2*A^2)*A := by ring
      _ = R^2*(R/Real.sqrt 2) := by rw [hA2]
      _ = R^3/Real.sqrt 2 := by ring
  have hprod : 0 ≤ (z-A)^2*(2*z+4*A) := by positivity
  have hzy : z*y^2 ≤ z*(2*A^2-z^2) := by
    rw [hA2]
    apply mul_le_mul_of_nonneg_left _ hz
    linarith
  have htarget : R^3/(3*Real.sqrt 2) = 2*A^3/3 := by rw [hA3]; ring
  rw [htarget]
  nlinarith

end PRA
