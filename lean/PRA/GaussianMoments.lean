import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace PRA

theorem gaussian_law_exponential_integrable {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) (X : Ω → ℝ) (m : ℝ) (v : ℝ≥0)
    (h : mu.map X = gaussianReal m v) (t : ℝ) :
    Integrable (fun w => Real.exp (t*X w)) mu := by
  by_contra hn
  have hh := mgf_gaussianReal h t
  unfold mgf at hh
  rw [integral_undef hn] at hh
  exact (Real.exp_ne_zero _).symm hh

theorem gaussian_law_interior_exp_set {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) (X : Ω → ℝ) (m : ℝ) (v : ℝ≥0)
    (h : mu.map X = gaussianReal m v) :
    (0 : ℝ) ∈ interior (integrableExpSet X mu) := by
  have heq : integrableExpSet X mu = univ := by
    ext t
    simp only [integrableExpSet, mem_setOf_eq, mem_univ, iff_true]
    exact gaussian_law_exponential_integrable mu X m v h t
  rw [heq, interior_univ]
  exact mem_univ _

theorem gaussian_law_moments {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) (X : Ω → ℝ) (m : ℝ) (v : ℝ≥0)
    (h : mu.map X = gaussianReal m v) :
    (∫ w, X w ∂mu) = m ∧ (∫ w, X w^2 ∂mu) = m^2+v ∧ MemLp X 2 mu := by
  have hmem := gaussian_law_interior_exp_set mu X m v h
  have heq : mgf X mu = fun t => Real.exp (m*t+(v : ℝ)*t^2/2) :=
    funext (mgf_gaussianReal h)
  have hpoly (t : ℝ) : HasDerivAt (fun r => m*r+(v : ℝ)*r^2/2) (m+(v : ℝ)*t) t := by
    convert ((hasDerivAt_id t).const_mul m).add
      (((hasDerivAt_id t).pow 2).const_mul (v : ℝ) |>.div_const 2) using 1
    simp
    ring
  have hdexp (t : ℝ) : HasDerivAt (fun r => Real.exp (m*r+(v : ℝ)*r^2/2))
      ((m+(v : ℝ)*t)*Real.exp (m*t+(v : ℝ)*t^2/2)) t := by
    convert (hpoly t).exp using 1
    ring
  have hderiv : deriv (mgf X mu) = fun t =>
      (m+(v : ℝ)*t)*Real.exp (m*t+(v : ℝ)*t^2/2) := by
    rw [heq]
    exact funext (fun t => (hdexp t).deriv)
  have hmean : (∫ w, X w ∂mu) = m := by
    rw [← deriv_mgf_zero hmem, hderiv]
    simp
  have hd2 : HasDerivAt (deriv (mgf X mu)) (m^2+(v : ℝ)) 0 := by
    rw [hderiv]
    convert ((hasDerivAt_const 0 m).add ((hasDerivAt_id 0).const_mul (v : ℝ))).mul (hdexp 0) using 1
    simp
    ring
  have hm2 : (∫ w, X w^2 ∂mu) = m^2+(v : ℝ) := by
    have hv : iteratedDeriv 2 (mgf X mu) 0 = m^2+(v : ℝ) := by
      simpa [iteratedDeriv_succ] using hd2.deriv
    rwa [iteratedDeriv_mgf_zero hmem 2] at hv
  exact ⟨hmean, hm2, memLp_of_mem_interior_integrableExpSet hmem 2⟩

/- Standard projection definition of a finite-dimensional Gaussian vector.
   This contains distribution laws, not the desired risk or moment formulas.
   Covariance is symmetric positive semidefinite and degeneracy is allowed. -/
structure GaussianProjections {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (mu : Measure Ω) (X : Ω → ι → ℝ) (m : ι → ℝ) (P : Matrix ι ι ℝ) : Prop where
  symmetric : ∀ i j, P i j = P j i
  nonnegative : ∀ a : ι → ℝ, 0 ≤ ∑ i, ∑ j, a i*P i j*a j
  law : ∀ a : ι → ℝ, mu.map (fun w => ∑ i, a i*X w i) =
    gaussianReal (∑ i, a i*m i) ⟨∑ i, ∑ j, a i*P i j*a j, nonnegative a⟩

theorem gaussian_coordinate_moments {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (mu : Measure Ω) (X : Ω → ι → ℝ) (m : ι → ℝ) (P : Matrix ι ι ℝ)
    (h : GaussianProjections mu X m P) (i : ι) :
    (∫ w, X w i ∂mu) = m i ∧
      (∫ w, (X w i)^2 ∂mu) = (m i)^2+P i i ∧ MemLp (fun w => X w i) 2 mu := by
  classical
  have hl := h.law (Pi.single i 1)
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq] at hl
  exact gaussian_law_moments mu (fun w => X w i) (m i) _ hl

end PRA
