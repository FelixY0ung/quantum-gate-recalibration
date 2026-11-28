import PRA.BernoulliMGF
import Mathlib.Probability.ProbabilityMassFunction.Binomial
import Mathlib.Probability.ProbabilityMassFunction.Integrals

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace PRA

noncomputable def binomialLaw (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) : PMF (Fin (n+1)) :=
  PMF.binomial (p : ℝ≥0∞) (by exact_mod_cast hp) n

noncomputable def binomialCentered (p : ℝ≥0) (n : ℕ) (k : Fin (n+1)) : ℝ :=
  (k : ℝ)-(n : ℝ)*p

theorem binomial_mass_real (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) (k : Fin (n+1)) :
    (binomialLaw p hp n k).toReal =
      (p : ℝ)^(k : ℕ)*(1-(p : ℝ))^(n-(k : ℕ))*(n.choose (k : ℕ) : ℝ) := by
  have hsub : (1-(p : ℝ≥0∞)).toReal = 1-(p : ℝ) := by
    rw [ENNReal.toReal_sub_of_le (by exact_mod_cast hp) (by simp)]
    simp
  simp [binomialLaw, PMF.binomial, NNReal.coe_sub hp,
    Fin.sub_val_of_le (Fin.le_last k), Fin.last, hsub]

theorem binomial_centered_mgf_exact (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) (t : ℝ) :
    mgf (binomialCentered p n) (binomialLaw p hp n).toMeasure t =
      ((1-(p : ℝ))*Real.exp (-t*p)+(p : ℝ)*Real.exp (t*(1-p)))^n := by
  rw [mgf, PMF.integral_eq_sum]
  simp only [smul_eq_mul, binomial_mass_real]
  calc
    ∑ k : Fin (n+1), (p : ℝ)^(k : ℕ)*(1-(p : ℝ))^(n-(k : ℕ))*
        (n.choose (k : ℕ) : ℝ)*Real.exp (t*binomialCentered p n k) =
      ∑ k : Fin (n+1), ((p : ℝ)*Real.exp (t*(1-p)))^(k : ℕ)*
        ((1-(p : ℝ))*Real.exp (-t*p))^(n-(k : ℕ))*(n.choose (k : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro k _
      have hk : (k : ℕ) ≤ n := Nat.le_of_lt_succ k.isLt
      have he : t*binomialCentered p n k =
          (k : ℝ)*(t*(1-p))+((n-(k : ℕ) : ℕ) : ℝ)*(-t*p) := by
        rw [Nat.cast_sub hk]
        unfold binomialCentered
        ring
      rw [he, Real.exp_add, mul_pow, mul_pow,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      ring
    _ = ((p : ℝ)*Real.exp (t*(1-p))+(1-(p : ℝ))*Real.exp (-t*p))^n := by
      simpa only [add_pow] using
        (Fin.sum_univ_eq_sum_range (n := n+1) (fun k : ℕ =>
          ((p : ℝ)*Real.exp (t*(1-p)))^k*
          ((1-(p : ℝ))*Real.exp (-t*p))^(n-k)*(n.choose k : ℝ)))
    _ = _ := by rw [add_comm]

theorem binomial_centered_subgaussian (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) :
    HasSubgaussianMGF (binomialCentered p n) ((n : ℝ≥0)/4)
      (binomialLaw p hp n).toMeasure := by
  refine ⟨fun _ => Integrable.of_finite, ?_⟩
  intro t
  rw [binomial_centered_mgf_exact]
  have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp
  have hb := bernoulli_centered_mgf_bound p t p.coe_nonneg hp1
  have hbase : 0 ≤ (1-(p : ℝ))*Real.exp (-t*p)+(p : ℝ)*Real.exp (t*(1-p)) := by
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (Real.exp_pos _).le)
      (mul_nonneg p.coe_nonneg (Real.exp_pos _).le)
  have hpow := pow_le_pow_left₀ hbase hb n
  rw [← Real.exp_nat_mul] at hpow
  convert hpow using 1
  push_cast
  ring

theorem subgaussian_neg {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) (X : Ω → ℝ) (c : ℝ≥0) (h : HasSubgaussianMGF X c mu) :
    HasSubgaussianMGF (fun w => -X w) c mu := by
  refine ⟨?_, ?_⟩
  · intro t
    simpa only [neg_mul, mul_neg] using h.integrable_exp_mul (-t)
  · intro t
    have hh := h.mgf_le (-t)
    simpa only [mgf, neg_mul, mul_neg, neg_sq] using hh

end PRA
