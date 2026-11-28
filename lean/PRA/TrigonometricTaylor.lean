import Mathlib

open Set
namespace PRA

theorem smooth_iterated_derivative_within {f : ℝ → ℝ} (n : ℕ) (s : Set ℝ) (x : ℝ)
    (hf : ContDiff ℝ n f) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    iteratedDerivWithin n f s x = iteratedDeriv n f x := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDerivWithin_eq_iteratedFDeriv hs hf.contDiffAt hx]

theorem sine_taylor_nine (x : ℝ) (hx : 0 < x) :
    |Real.sin x-(x-x^3/6+x^5/120-x^7/5040+x^9/362880)| ≤ x^10/362880 := by
  have hid (n : ℕ) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) x) :
      iteratedDerivWithin n Real.sin (Icc (0 : ℝ) x) y = iteratedDeriv n Real.sin y :=
    smooth_iterated_derivative_within n _ y Real.contDiff_sin
      (uniqueDiffOn_Icc hx) hy
  have hb : ∀ y ∈ Icc (0 : ℝ) x,
      ‖iteratedDerivWithin 10 Real.sin (Icc (0 : ℝ) x) y‖ ≤ 1 := by
    intro y hy
    rw [hid 10 y hy]
    simpa [iteratedDeriv_succ, Real.deriv_sin, Real.deriv_cos', deriv.neg', Real.norm_eq_abs]
      using Real.abs_sin_le_one y
  have hh := taylor_mean_remainder_bound (n := 9) hx.le
    (show ContDiffOn ℝ 10 Real.sin (Icc (0 : ℝ) x) from Real.contDiff_sin.contDiffOn)
    (show x ∈ Icc (0 : ℝ) x from ⟨hx.le, le_rfl⟩) hb
  have hp : taylorWithinEval Real.sin 9 (Icc (0 : ℝ) x) 0 x =
      x-x^3/6+x^5/120-x^7/5040+x^9/362880 := by
    norm_num [taylorWithinEval_succ, hid _ 0 ⟨le_rfl,hx.le⟩,
      iteratedDeriv_succ, Real.deriv_sin, Real.deriv_cos', deriv.neg', smul_eq_mul]
    ring
  simpa only [hp, Real.norm_eq_abs, sub_zero, one_mul,
    show (Nat.factorial 9 : ℝ) = 362880 by norm_num] using hh

theorem cosine_taylor_eight (x : ℝ) (hx : 0 < x) :
    |Real.cos x-(1-x^2/2+x^4/24-x^6/720+x^8/40320)| ≤ x^9/40320 := by
  have hid (n : ℕ) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) x) :
      iteratedDerivWithin n Real.cos (Icc (0 : ℝ) x) y = iteratedDeriv n Real.cos y :=
    smooth_iterated_derivative_within n _ y Real.contDiff_cos
      (uniqueDiffOn_Icc hx) hy
  have hb : ∀ y ∈ Icc (0 : ℝ) x,
      ‖iteratedDerivWithin 9 Real.cos (Icc (0 : ℝ) x) y‖ ≤ 1 := by
    intro y hy
    rw [hid 9 y hy]
    simpa [iteratedDeriv_succ, Real.deriv_sin, Real.deriv_cos', deriv.neg', Real.norm_eq_abs]
      using Real.abs_sin_le_one y
  have hh := taylor_mean_remainder_bound (n := 8) hx.le
    (show ContDiffOn ℝ 9 Real.cos (Icc (0 : ℝ) x) from Real.contDiff_cos.contDiffOn)
    (show x ∈ Icc (0 : ℝ) x from ⟨hx.le, le_rfl⟩) hb
  have hp : taylorWithinEval Real.cos 8 (Icc (0 : ℝ) x) 0 x =
      1-x^2/2+x^4/24-x^6/720+x^8/40320 := by
    norm_num [taylorWithinEval_succ, hid _ 0 ⟨le_rfl,hx.le⟩,
      iteratedDeriv_succ, Real.deriv_sin, Real.deriv_cos', deriv.neg', smul_eq_mul]
    ring
  simpa only [hp, Real.norm_eq_abs, sub_zero, one_mul,
    show (Nat.factorial 8 : ℝ) = 40320 by norm_num] using hh

end PRA
