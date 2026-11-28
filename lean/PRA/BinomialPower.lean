import PRA.BinomialHoeffding
import PRA.FiniteCountPower
import PRA.MainPropositions

open MeasureTheory Set
open scoped NNReal ENNReal
namespace PRA

theorem binomial_positive_margin_failure (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) (hn : 0 < n)
    (delta S0 : ℝ) (hd0 : 0 < delta) (hd1 : delta < 1)
    (hgap : S0 < (p : ℝ)-1/2)
    (hcount : 2*Real.log (2/delta)/((p : ℝ)-1/2-S0)^2 < (n : ℝ)) :
    (binomialLaw p hp n).toMeasure
      {k | ¬ 0 < binomialEstimate n k-1/2-hoeffdingWidth n delta-S0} ≤
        ENNReal.ofReal delta := by
  apply le_trans (measure_mono (show
    {k : Fin (n+1) | ¬ 0 < binomialEstimate n k-1/2-hoeffdingWidth n delta-S0} ⊆
      {k | ¬ |binomialEstimate n k-(p : ℝ)| ≤ hoeffdingWidth n delta} from ?_))
    (binomial_hoeffding_coverage p hp n hn delta hd0 hd1)
  intro k hk hcover
  exact hk (shot_power_margin n delta p (binomialEstimate n k) S0
    (by exact_mod_cast hn) hd0 hd1 hgap hcount hcover)

theorem binomial_nonzero_step_failure (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) (hn : 0 < n)
    (delta a q offset sbar : ℝ) (hd0 : 0 < delta) (hd1 : delta < 1)
    (ha : 0 < a) (hq : 0 ≤ q) (hbar : 0 < sbar) (hpi : sbar < Real.pi/2)
    (hgap : offset+q < (p : ℝ)-1/2)
    (hcount : 2*Real.log (2/delta)/((p : ℝ)-1/2-(offset+q))^2 < (n : ℝ)) :
    (binomialLaw p hp n).toMeasure
      {k | ¬ ∃ s ∈ Ioc (0 : ℝ) sbar,
        stepBound a (binomialEstimate n k-1/2-hoeffdingWidth n delta-offset) q s < 0} ≤
      ENNReal.ofReal delta := by
  apply le_trans (measure_mono (show
    {k : Fin (n+1) | ¬ ∃ s ∈ Ioc (0 : ℝ) sbar,
      stepBound a (binomialEstimate n k-1/2-hoeffdingWidth n delta-offset) q s < 0} ⊆
    {k | ¬ 0 < binomialEstimate n k-1/2-hoeffdingWidth n delta-(offset+q)} from ?_))
    (binomial_positive_margin_failure p hp n hn delta (offset+q) hd0 hd1 hgap hcount)
  intro k hk hm
  apply hk
  exact (stepBound_negative_exists_iff _ _ _ _ ha hq hbar hpi).2 (by linarith)

end PRA
