import PRA.BinomialMGF

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace PRA

noncomputable def binomialEstimate (n : ℕ) (k : Fin (n+1)) : ℝ := (k : ℝ)/(n : ℝ)
noncomputable def hoeffdingWidth (n : ℕ) (delta : ℝ) : ℝ :=
  Real.sqrt (Real.log (2/delta)/(2*(n : ℝ)))

theorem binomial_two_sided_tail (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ)
    (hn : 0 < n) (eps : ℝ) (heps : 0 ≤ eps) :
    (binomialLaw p hp n).toMeasure.real
      {k | eps < |binomialEstimate n k-(p : ℝ)|} ≤
        2*Real.exp (-2*(n : ℝ)*eps^2) := by
  let mu := (binomialLaw p hp n).toMeasure
  let X := binomialCentered p n
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub := binomial_centered_subgaussian p hp n
  have hup := hsub.measure_ge_le (ε := (n : ℝ)*eps) (by positivity)
  have hneg := (subgaussian_neg mu X ((n : ℝ≥0)/4) hsub).measure_ge_le
    (ε := (n : ℝ)*eps) (by positivity)
  have harg : -((n : ℝ)*eps)^2/(2*(((n : ℝ≥0)/4 : ℝ≥0) : ℝ)) =
      -2*(n : ℝ)*eps^2 := by
    push_cast
    field_simp
    ring
  rw [harg] at hup hneg
  have hset : {k | eps < |binomialEstimate n k-(p : ℝ)|} ⊆
      {k | (n : ℝ)*eps ≤ X k} ∪ {k | (n : ℝ)*eps ≤ -X k} := by
    intro k hk
    change eps < |binomialEstimate n k-(p : ℝ)| at hk
    have heq : binomialEstimate n k-(p : ℝ) = X k/(n : ℝ) := by
      dsimp [binomialEstimate, X, binomialCentered]
      field_simp
    rw [heq, abs_div, abs_of_pos hN] at hk
    have hd : (n : ℝ)*eps < |X k| := by
      have hh := (lt_div_iff₀ hN).1 hk
      linarith
    rcases lt_abs.mp hd with hh | hh
    · exact Or.inl hh.le
    · exact Or.inr hh.le
  have hm := (measureReal_mono (μ := mu) hset).trans
    (measureReal_union_le (μ := mu) _ _)
  change mu.real {k | eps < |binomialEstimate n k-(p : ℝ)|} ≤ _
  linarith

theorem hoeffding_tail_at_width (n : ℕ) (hn : 0 < n) (delta : ℝ)
    (hd0 : 0 < delta) (hd1 : delta < 1) :
    2*Real.exp (-2*(n : ℝ)*(hoeffdingWidth n delta)^2) = delta := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log (2/delta) :=
    Real.log_pos ((lt_div_iff₀ hd0).2 (by linarith))
  have heps : (hoeffdingWidth n delta)^2 = Real.log (2/delta)/(2*(n : ℝ)) :=
    Real.sq_sqrt (by positivity)
  rw [heps]
  have harg : -2*(n : ℝ)*(Real.log (2/delta)/(2*(n : ℝ))) = -Real.log (2/delta) := by
    field_simp
    ring
  rw [harg, Real.exp_neg, Real.exp_log (by positivity : 0 < 2/delta)]
  field_simp

theorem binomial_hoeffding_coverage (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ)
    (hn : 0 < n) (delta : ℝ) (hd0 : 0 < delta) (hd1 : delta < 1) :
    (binomialLaw p hp n).toMeasure
      {k | ¬ |binomialEstimate n k-(p : ℝ)| ≤ hoeffdingWidth n delta} ≤
        ENNReal.ofReal delta := by
  have ht := binomial_two_sided_tail p hp n hn (hoeffdingWidth n delta)
    (Real.sqrt_nonneg _)
  rw [hoeffding_tail_at_width n hn delta hd0 hd1] at ht
  have heq : {k : Fin (n+1) | ¬ |binomialEstimate n k-(p : ℝ)| ≤ hoeffdingWidth n delta} =
      {k | hoeffdingWidth n delta < |binomialEstimate n k-(p : ℝ)|} := by
    ext k
    simp
  rw [heq]
  exact (ENNReal.le_ofReal_iff_toReal_le (by finiteness) hd0.le).2 ht

end PRA
