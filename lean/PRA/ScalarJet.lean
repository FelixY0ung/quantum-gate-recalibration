import Mathlib

namespace PRA

/- A certificate for the actual value and first two derivatives at zero.
   Closure rules below use derivatives of the functions themselves. -/
structure ScalarJet (f : ℝ → ℝ) (v d h : ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  value : f 0 = v
  first : HasDerivAt f d 0
  second : HasDerivAt (deriv f) h 0

theorem scalarJet_const (v : ℝ) : ScalarJet (fun _ => v) v 0 0 := by
  refine ⟨contDiff_const, rfl, hasDerivAt_const _ _, ?_⟩
  simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ))

theorem scalarJet_add {f g : ℝ → ℝ} {v d h w e k : ℝ}
    (hf : ScalarJet f v d h) (hg : ScalarJet g w e k) :
    ScalarJet (fun t => f t + g t) (v+w) (d+e) (h+k) := by
  refine ⟨hf.smooth.add hg.smooth, by simp [hf.value, hg.value], hf.first.add hg.first, ?_⟩
  have heq : deriv (fun t => f t+g t) = fun t => deriv f t+deriv g t := by
    funext t
    exact deriv_add (hf.smooth.differentiable (by norm_num) t)
      (hg.smooth.differentiable (by norm_num) t)
  rw [heq]
  exact hf.second.add hg.second

theorem scalarJet_neg {f : ℝ → ℝ} {v d h : ℝ} (hf : ScalarJet f v d h) :
    ScalarJet (fun t => -f t) (-v) (-d) (-h) := by
  refine ⟨hf.smooth.neg, by simp [hf.value], hf.first.neg, ?_⟩
  have heq : deriv (fun t => -f t) = fun t => -deriv f t := by
    funext t
    exact (hf.smooth.differentiable (by norm_num) t).hasDerivAt.neg.deriv
  rw [heq]
  exact hf.second.neg

theorem scalarJet_sub {f g : ℝ → ℝ} {v d h w e k : ℝ}
    (hf : ScalarJet f v d h) (hg : ScalarJet g w e k) :
    ScalarJet (fun t => f t-g t) (v-w) (d-e) (h-k) := by
  simpa only [sub_eq_add_neg] using scalarJet_add hf (scalarJet_neg hg)

theorem scalarJet_mul {f g : ℝ → ℝ} {v d h w e k : ℝ}
    (hf : ScalarJet f v d h) (hg : ScalarJet g w e k) :
    ScalarJet (fun t => f t*g t) (v*w) (d*w+v*e) (h*w+2*d*e+v*k) := by
  refine ⟨hf.smooth.mul hg.smooth, by simp [hf.value, hg.value], ?_, ?_⟩
  · simpa only [hf.value, hg.value] using hf.first.mul hg.first
  · have heq : deriv (fun t => f t*g t) = fun t => deriv f t*g t+f t*deriv g t := by
      funext t
      exact deriv_mul (hf.smooth.differentiable (by norm_num) t)
        (hg.smooth.differentiable (by norm_num) t)
    rw [heq]
    convert (hf.second.mul hg.first).add (hf.first.mul hg.second) using 1
    simp only [hf.value, hg.value, hf.first.deriv, hg.first.deriv]
    ring

theorem scalarJet_cos_affine (a b : ℝ) :
    ScalarJet (fun t => Real.cos (a*t+b)) (Real.cos b)
      (-a*Real.sin b) (-a^2*Real.cos b) := by
  have hd (t : ℝ) : HasDerivAt (fun r => a*r+b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  refine ⟨((contDiff_const.mul contDiff_id).add contDiff_const).cos, by simp, ?_, ?_⟩
  · convert (hd 0).cos using 1
    simp
    ring
  · have heq : deriv (fun t => Real.cos (a*t+b)) =
        fun t => -Real.sin (a*t+b)*a := by
      funext t
      exact ((hd t).cos).deriv
    rw [heq]
    convert (((hd 0).sin).neg).mul_const a using 1
    simp
    ring

theorem scalarJet_sin_affine (a b : ℝ) :
    ScalarJet (fun t => Real.sin (a*t+b)) (Real.sin b)
      (a*Real.cos b) (-a^2*Real.sin b) := by
  have hd (t : ℝ) : HasDerivAt (fun r => a*r+b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  refine ⟨((contDiff_const.mul contDiff_id).add contDiff_const).sin, by simp, ?_, ?_⟩
  · convert (hd 0).sin using 1
    simp
    ring
  · have heq : deriv (fun t => Real.sin (a*t+b)) =
        fun t => Real.cos (a*t+b)*a := by
      funext t
      exact ((hd t).sin).deriv
    rw [heq]
    convert ((hd 0).cos).mul_const a using 1
    simp
    ring

end PRA
