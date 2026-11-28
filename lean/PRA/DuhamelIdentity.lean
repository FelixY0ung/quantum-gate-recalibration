import Mathlib

open Set MeasureTheory
namespace PRA

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem evolution_product_derivative (U V : ℝ → A) (L M : A) (t : ℝ)
    (hU : HasDerivAt U (-U t*L) t) (hV : HasDerivAt V (M*V t) t) :
    HasDerivAt (fun r => U r*V r) (U t*(M-L)*V t) t := by
  convert hU.mul hV using 1
  noncomm_ring

theorem duhamel_difference_identity (U V : ℝ → A) (L M : ℝ → A) (a b : ℝ)
    (hab : a ≤ b) (hU : ContinuousOn U (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hdU : ∀ t ∈ Ioo a b, HasDerivAt U (-U t*L t) t)
    (hdV : ∀ t ∈ Ioo a b, HasDerivAt V (M t*V t) t)
    (hI : IntervalIntegrable (fun t => U t*(M t-L t)*V t) volume a b) :
    U b*V b-U a*V a = ∫ t in a..b, U t*(M t-L t)*V t := by
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hU.mul hV)
    (fun t ht => evolution_product_derivative U V (L t) (M t) t (hdU t ht) (hdV t ht)) hI).symm

theorem duhamel_affine_increment (U V : ℝ → A) (L B : ℝ → A) (eps a b : ℝ)
    (hab : a ≤ b) (hU : ContinuousOn U (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hdU : ∀ t ∈ Ioo a b, HasDerivAt U (-U t*L t) t)
    (hdV : ∀ t ∈ Ioo a b, HasDerivAt V ((L t+eps • B t)*V t) t)
    (hI : IntervalIntegrable (fun t => U t*B t*V t) volume a b) :
    U b*V b-U a*V a = eps • (∫ t in a..b, U t*B t*V t) := by
  have he : (fun t => U t*((L t+eps • B t)-L t)*V t) =
      (fun t => eps • (U t*B t*V t)) := by
    funext t
    rw [add_sub_cancel_left, mul_smul_comm, smul_mul_assoc]
  have hh := duhamel_difference_identity U V L (fun t => L t+eps • B t) a b hab hU hV hdU hdV
    (by rw [he]; exact hI.smul eps)
  rw [he, intervalIntegral.integral_smul] at hh
  exact hh

theorem piecewise_duhamel_identity (U V : ℝ → A) (L M : ℝ → A)
    (t : ℕ → ℝ) (N : ℕ)
    (ht : ∀ k < N, t k ≤ t (k+1))
    (hU : ∀ k < N, ContinuousOn U (Icc (t k) (t (k+1))))
    (hV : ∀ k < N, ContinuousOn V (Icc (t k) (t (k+1))))
    (hdU : ∀ k < N, ∀ r ∈ Ioo (t k) (t (k+1)), HasDerivAt U (-U r*L r) r)
    (hdV : ∀ k < N, ∀ r ∈ Ioo (t k) (t (k+1)), HasDerivAt V (M r*V r) r)
    (hI : ∀ k < N, IntervalIntegrable (fun r => U r*(M r-L r)*V r) volume (t k) (t (k+1))) :
    U (t N)*V (t N)-U (t 0)*V (t 0) =
      ∫ r in (t 0)..(t N), U r*(M r-L r)*V r := by
  have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n,
      (U (t (k+1))*V (t (k+1))-U (t k)*V (t k)) =
      U (t n)*V (t n)-U (t 0)*V (t 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n hn => rw [Finset.sum_range_succ, hn]; abel
  calc
    _ = ∑ k ∈ Finset.range N,
        (U (t (k+1))*V (t (k+1))-U (t k)*V (t k)) := (htel N).symm
    _ = ∑ k ∈ Finset.range N, ∫ r in t k..t (k+1), U r*(M r-L r)*V r := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.1 hk
      exact duhamel_difference_identity U V L M (t k) (t (k+1))
        (ht k hk') (hU k hk') (hV k hk') (hdU k hk') (hdV k hk') (hI k hk')
    _ = _ := intervalIntegral.sum_integral_adjacent_intervals hI

end
end PRA
