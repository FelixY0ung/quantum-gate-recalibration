import PRA.ScalarBounds

namespace PRA

theorem cosine_quadratic_remainder (x : ℝ) : |1-Real.cos x| ≤ x^2/2 := by
  have hs := Real.sin_sq_le_sq (x := x/2)
  have hi := Real.sin_sq_eq_half_sub (x/2)
  rw [show 2*(x/2) = x by ring] at hi
  have hc := Real.cos_le_one x
  rw [abs_of_nonneg (by linarith)]
  nlinarith

theorem sine_cubic_remainder (x : ℝ) : |Real.sin x-x| ≤ |x|^3/6 := by
  have helper : ∀ z : ℝ, 0 ≤ z → |Real.sin z-z| ≤ z^3/6 := by
    intro z hz
    let f := fun t : ℝ => Real.sin t-t+t^3/6
    have hd : ∀ t, HasDerivAt f (Real.cos t-1+t^2/2) t := by
      intro t
      convert ((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).add
        (((hasDerivAt_id t).pow 3).div_const 6) using 1
      dsimp [f]
      ring
    have hm : Monotone f := monotone_of_deriv_nonneg
      (fun t => (hd t).differentiableAt) (fun t => by
        rw [(hd t).deriv]
        have hc := cosine_quadratic_remainder t
        have := le_trans (le_abs_self (1-Real.cos t)) hc
        linarith)
    have hg := hm hz
    have hsin := Real.sin_le hz
    rw [abs_of_nonpos (by linarith)]
    dsimp [f] at hg
    simp only [Real.sin_zero, sub_self, zero_pow (by norm_num : (3 : ℕ) ≠ 0), zero_div, add_zero] at hg
    linarith
  by_cases hx : 0 ≤ x
  · simpa [abs_of_nonneg hx] using helper x hx
  · have hn : 0 ≤ -x := by linarith
    have h := helper (-x) hn
    have heq : Real.sin (-x)-(-x) = -(Real.sin x-x) := by rw [Real.sin_neg]; ring
    rw [heq, abs_neg] at h
    simpa [abs_of_neg (lt_of_not_ge hx)] using h

theorem born_trigonometric_remainder (y z : ℝ) :
    |Real.sin z*Real.cos y-z| ≤ |z|^3/6+|z| * y^2/2 := by
  have heq : Real.sin z*Real.cos y-z = (Real.sin z-z)+Real.sin z*(Real.cos y-1) := by ring
  rw [heq]
  have hcos : |Real.cos y-1| ≤ y^2/2 := by
    simpa [abs_sub_comm] using cosine_quadratic_remainder y
  have hprod : |Real.sin z*(Real.cos y-1)| ≤ |z| * y^2/2 := by
    rw [abs_mul]
    calc
      |Real.sin z| * |Real.cos y-1| ≤ |z| * (y^2/2) :=
        mul_le_mul (Real.abs_sin_le_abs) hcos (abs_nonneg _) (abs_nonneg _)
      _ = |z| * y^2/2 := by ring
  exact (abs_add_le _ _).trans (add_le_add (sine_cubic_remainder z) hprod)

theorem born_ball_remainder (η R y z : ℝ) (hη : 0 ≤ η) (hR : 0 ≤ R)
    (hball : z^2+y^2 ≤ R^2) :
    |(1+η*Real.sin z*Real.cos y)/2-1/2-η*z/2| ≤ η*R^3/(6*Real.sqrt 2) := by
  have heq : (1+η*Real.sin z*Real.cos y)/2-1/2-η*z/2 =
      (η/2)*(Real.sin z*Real.cos y-z) := by ring
  rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ η/2)]
  have hb := cubic_ball_bound |z| y R (abs_nonneg _) hR (by simpa only [sq_abs] using hball)
  calc
    (η/2)*|Real.sin z*Real.cos y-z| ≤ (η/2)*(|z|^3/6+|z| * y^2/2) :=
      mul_le_mul_of_nonneg_left (born_trigonometric_remainder y z) (by positivity)
    _ ≤ (η/2)*(R^3/(3*Real.sqrt 2)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = η*R^3/(6*Real.sqrt 2) := by ring

noncomputable def dephasingLoss (lam θ : ℝ) : ℝ := (1-lam*Real.cos (2*θ))/2

theorem dephasing_excess_loss (lam θ : ℝ) :
    dephasingLoss lam θ-dephasingLoss lam 0 = lam*(Real.sin θ)^2 := by
  unfold dephasingLoss
  rw [mul_zero, Real.cos_zero, Real.cos_two_mul]
  rw [show Real.cos θ^2 = 1-Real.sin θ^2 by nlinarith [Real.sin_sq_add_cos_sq θ]]
  ring

theorem opposite_drift_harmed (lam t : ℝ) (hl : 0 < lam)
    (ht : 0 < t) (hp : t < Real.pi/4) :
    0 < dephasingLoss lam (-t-t)-dephasingLoss lam (-t) := by
  have hc : Real.cos (4*t) < Real.cos (2*t) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hcos4 : Real.cos (2*(-t-t)) = Real.cos (4*t) := by
    have he : 2*(-t-t) = -(4*t) := by ring
    rw [he, Real.cos_neg]
  have hcos2 : Real.cos (2*(-t)) = Real.cos (2*t) := by
    rw [mul_neg, Real.cos_neg]
  unfold dephasingLoss
  rw [hcos4, hcos2]
  nlinarith

theorem supplemental_probability_derivative (lam : ℝ) :
    HasDerivAt (fun θ : ℝ => (1+lam*Real.sin (2*θ))/2) lam 0 := by
  have hsin := (Real.hasDerivAt_sin (2*(0 : ℝ))).comp 0 ((hasDerivAt_id 0).const_mul 2)
  convert ((hsin.const_mul lam).const_add 1).div_const 2 using 1
  norm_num

end PRA
