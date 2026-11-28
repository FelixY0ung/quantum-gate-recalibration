import Mathlib

open MeasureTheory
namespace PRA

section Pointwise
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem two_point_squared_loss (e g : F) :
    2*‖e‖^2 ≤ ‖e-g‖^2+‖-e-g‖^2 := by
  have heq : -e-g = -(e+g) := by abel
  rw [heq, norm_neg]
  have h := parallelogram_law_with_norm ℝ e g
  nlinarith [sq_nonneg ‖g‖]

theorem two_point_density_loss (e g : F) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    2*‖e‖^2*min p q ≤ p*‖e-g‖^2+q*‖-e-g‖^2 := by
  have hmin : 0 ≤ min p q := le_min hp hq
  have h1 := mul_le_mul_of_nonneg_left (two_point_squared_loss e g) hmin
  have h2 := mul_le_mul_of_nonneg_right (min_le_left p q) (sq_nonneg ‖e-g‖)
  have h3 := mul_le_mul_of_nonneg_right (min_le_right p q) (sq_nonneg ‖-e-g‖)
  nlinarith

end Pointwise

section Integral
variable {Ω F : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

/- Extended nonnegative integrals include policies with infinite risk. The
   outcome can contain an independent random seed, so the proof also applies
   to randomized actions. No integrability of the policy is imposed. -/
theorem two_point_integrated_risk (μ : Measure Ω) (p q : Ω → ℝ) (g : Ω → F) (e : F)
    (hp : Measurable p) (hq : Measurable q) (hg : Measurable g)
    (hpn : ∀ x, 0 ≤ p x) (hqn : ∀ x, 0 ≤ q x) :
    (2 : ENNReal)*ENNReal.ofReal (‖e‖^2)*(∫⁻ x, ENNReal.ofReal (min (p x) (q x)) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (p x*‖e-g x‖^2) ∂μ)+
      (∫⁻ x, ENNReal.ofReal (q x*‖-e-g x‖^2) ∂μ) := by
  have hpm : Measurable (fun x => ENNReal.ofReal (p x*‖e-g x‖^2)) := by fun_prop
  have hmin : Measurable (fun x => ENNReal.ofReal (min (p x) (q x))) := by fun_prop
  have hpoint : ∀ x,
      ((2 : ENNReal)*ENNReal.ofReal (‖e‖^2))*ENNReal.ofReal (min (p x) (q x)) ≤
        ENNReal.ofReal (p x*‖e-g x‖^2)+ENNReal.ofReal (q x*‖-e-g x‖^2) := by
    intro x
    have h := ENNReal.ofReal_le_ofReal (two_point_density_loss e (g x) (p x) (q x) (hpn x) (hqn x))
    simpa [ENNReal.ofReal_add (mul_nonneg (hpn x) (sq_nonneg _))
      (mul_nonneg (hqn x) (sq_nonneg _)), ENNReal.ofReal_mul, mul_assoc] using h
  have h := lintegral_mono (μ := μ) hpoint
  rw [lintegral_const_mul _ hmin, lintegral_add_left hpm] at h
  exact h

theorem two_point_maximum_risk (μ : Measure Ω) (p q : Ω → ℝ) (g : Ω → F) (e : F)
    (hp : Measurable p) (hq : Measurable q) (hg : Measurable g)
    (hpn : ∀ x, 0 ≤ p x) (hqn : ∀ x, 0 ≤ q x) :
    ENNReal.ofReal (‖e‖^2)*(∫⁻ x, ENNReal.ofReal (min (p x) (q x)) ∂μ) ≤
      max (∫⁻ x, ENNReal.ofReal (p x*‖e-g x‖^2) ∂μ)
          (∫⁻ x, ENNReal.ofReal (q x*‖-e-g x‖^2) ∂μ) := by
  have h := two_point_integrated_risk μ p q g e hp hq hg hpn hqn
  let Rp := ∫⁻ x, ENNReal.ofReal (p x*‖e-g x‖^2) ∂μ
  let Rq := ∫⁻ x, ENNReal.ofReal (q x*‖-e-g x‖^2) ∂μ
  have hmax : Rp+Rq ≤ 2*max Rp Rq := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have hh := h.trans hmax
  rw [mul_assoc] at hh
  exact (ENNReal.mul_le_mul_left (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num)).mp hh

end Integral
end PRA
