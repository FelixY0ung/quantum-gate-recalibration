import PRA.FiniteStep

namespace PRA

theorem shot_power_margin (N delta p phat S0 : ℝ)
    (hN : 0 < N) (hd0 : 0 < delta) (hd1 : delta < 1)
    (hgap : S0 < p-1/2)
    (hcount : 2*Real.log (2/delta)/(p-1/2-S0)^2 < N)
    (hobs : |phat-p| ≤ Real.sqrt (Real.log (2/delta)/(2*N))) :
    0 < phat-1/2-Real.sqrt (Real.log (2/delta)/(2*N))-S0 := by
  let eps := Real.sqrt (Real.log (2/delta)/(2*N))
  let gap := p-1/2-S0
  have hg : 0 < gap := by dsimp [gap]; linarith
  have hl : 0 < Real.log (2/delta) := Real.log_pos ((lt_div_iff₀ hd0).2 (by linarith))
  have hs : eps^2 = Real.log (2/delta)/(2*N) := Real.sq_sqrt (by positivity)
  have hm : 2*N*eps^2 = Real.log (2/delta) := by rw [hs]; field_simp
  have hnum : 2*Real.log (2/delta) < N*gap^2 :=
    (div_lt_iff₀ (sq_pos_of_pos hg)).mp hcount
  have he : 2*eps < gap := by
    by_contra hnot
    have hle : gap ≤ 2*eps := le_of_not_gt hnot
    have hsq : gap^2 ≤ 4*eps^2 := by nlinarith [Real.sqrt_nonneg (Real.log (2/delta)/(2*N))]
    have hmul := mul_le_mul_of_nonneg_left hsq hN.le
    have hcontr : 2*Real.log (2/delta) < 2*Real.log (2/delta) := by
      calc
        2*Real.log (2/delta) < N*gap^2 := hnum
        _ ≤ N*(4*eps^2) := hmul
        _ = 2*Real.log (2/delta) := by linear_combination 2*hm
    exact (lt_irrefl _ hcontr)
  have hlow := (abs_le.mp hobs).1
  dsimp [gap] at he
  linarith

end PRA
