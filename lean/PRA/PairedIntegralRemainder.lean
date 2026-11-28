import PRA.AnalyticCoefficients

open Set MeasureTheory
namespace PRA

theorem scalar_second_integral_identity (f d1 d2 d3 : ℝ → ℝ)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (d1 t) t)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt d1 (d2 t) t)
    (h3 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt d2 (d3 t) t)
    (hc : ContinuousOn d3 (Icc (0 : ℝ) 1)) :
    f 1 - (f 0 + d1 0 + d2 0 / 2) =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (1-t)^2 * d3 t := by
  let P := fun t : ℝ => f t + (1-t)*d1 t + (1-t)^2/2*d2 t
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt P ((1-t)^2/2*d3 t) t := by
    have hlin := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    convert ((h1 t ht).add (hlin.mul (h2 t ht))).add
      ((hlin.pow 2 |>.div_const 2).mul (h3 t ht)) using 1
    dsimp only [P, id]
    ring
  have hi : IntervalIntegrable (fun t : ℝ => (1-t)^2/2*d3 t) volume 0 1 :=
    (show ContinuousOn (fun t : ℝ => (1-t)^2/2) (Icc 0 1) by fun_prop).mul hc
      |>.intervalIntegrable_of_Icc (by norm_num)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := P) (f' := fun t : ℝ => (1-t)^2/2*d3 t)
    (fun t ht => hd t (by simpa using ht)) hi
  have hI : (∫ t in (0 : ℝ)..1, (1-t)^2/2*d3 t) =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (1-t)^2*d3 t := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    ring
  rw [hI] at he
  dsimp only [P] at he
  norm_num only [sub_self, zero_pow, zero_div, zero_mul, add_zero, sub_zero, one_pow, one_mul] at he
  linarith

theorem paired_second_integral_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → ℝ) (b0 b1 h : E)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 4 L (b0+t • h) ∧ ContDiffAt ℝ 4 L (b1+t • h)) :
    pairedCurve L b0 b1 h 1 -
      (pairedCurve L b0 b1 h 0 + pairedJet 1 L b0 b1 h 0 + pairedJet 2 L b0 b1 h 0 / 2) =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, (1-t)^2 * pairedJet 3 L b0 b1 h t := by
  have he0 : pairedJet 0 L b0 b1 h = pairedCurve L b0 b1 h := by
    funext t
    simp [pairedJet, pairedCurve, directionalJet]
  apply scalar_second_integral_identity
  · intro t ht
    rw [← he0]
    exact paired_jet_derivative 0 L b0 b1 h t ((hs t ht).1.of_le (by exact_mod_cast (show (1 : ℕ) ≤ 4 by omega)))
      ((hs t ht).2.of_le (by exact_mod_cast (show (1 : ℕ) ≤ 4 by omega)))
  · intro t ht
    exact paired_jet_derivative 1 L b0 b1 h t ((hs t ht).1.of_le (by exact_mod_cast (show (2 : ℕ) ≤ 4 by omega)))
      ((hs t ht).2.of_le (by exact_mod_cast (show (2 : ℕ) ≤ 4 by omega)))
  · intro t ht
    exact paired_jet_derivative 2 L b0 b1 h t ((hs t ht).1.of_le (by exact_mod_cast (show (3 : ℕ) ≤ 4 by omega)))
      ((hs t ht).2.of_le (by exact_mod_cast (show (3 : ℕ) ≤ 4 by omega)))
  · intro t ht
    have hC (b : E) (hb : ContDiffAt ℝ 4 L (b+t • h)) :
        ContinuousAt (fun r : ℝ => directionalJet 3 L h (b+r • h)) t := by
      have hj := hb.iteratedFDeriv_right (m := 0) (i := 3)
        (by exact_mod_cast (show (0+3 : ℕ) ≤ 4 by omega))
      have he := hj.continuousAt.eval_const (fun _ : Fin 3 => h)
      exact he.comp (f := fun r : ℝ => b+r • h) (by fun_prop)
    exact ((hC b0 (hs t ht).1).sub (hC b1 (hs t ht).2)).continuousWithinAt

end PRA
