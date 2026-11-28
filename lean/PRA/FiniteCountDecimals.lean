import PRA.TrigonometricTaylor
import PRA.FiniteCountWitness

namespace PRA

theorem finite_count_full_decimal_interval :
    -(4901213942/10000000000000 : ℝ) <
      stepBound (1881/4000) (517/20000-19/(15000*Real.sqrt 2))
        (19*Real.sqrt 3/10000) (1/25) ∧
    stepBound (1881/4000) (517/20000-19/(15000*Real.sqrt 2))
        (19*Real.sqrt 3/10000) (1/25) < -(4901213940/10000000000000 : ℝ) := by
  let l2 : ℝ := 1414213562373095/1000000000000000
  let u2 : ℝ := 1414213562373096/1000000000000000
  let l3 : ℝ := 1732050807568877/1000000000000000
  let u3 : ℝ := 1732050807568878/1000000000000000
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hl2 : l2 ≤ Real.sqrt 2 := by dsimp [l2]; nlinarith [Real.sqrt_nonneg 2]
  have hu2 : Real.sqrt 2 ≤ u2 := by dsimp [u2]; nlinarith [Real.sqrt_nonneg 2]
  have hl3 : l3 ≤ Real.sqrt 3 := by dsimp [l3]; nlinarith [Real.sqrt_nonneg 3]
  have hu3 : Real.sqrt 3 ≤ u3 := by dsimp [u3]; nlinarith [Real.sqrt_nonneg 3]
  have hi2lo : 19/(15000*u2) ≤ (19/(15000*Real.sqrt 2) : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have hi2hi : (19/(15000*Real.sqrt 2) : ℝ) ≤ 19/(15000*l2) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num [l2]) (by nlinarith)
  let sp : ℝ := (1/25)-(1/25)^3/6+(1/25)^5/120-(1/25)^7/5040+(1/25)^9/362880
  let se : ℝ := (1/25)^10/362880
  let cp : ℝ := 1-(1/25)^2/2+(1/25)^4/24-(1/25)^6/720+(1/25)^8/40320
  let ce : ℝ := (1/25)^9/40320
  have hs := abs_le.mp (sine_taylor_nine (1/25) (by norm_num))
  have hc := abs_le.mp (cosine_taylor_eight (1/25) (by norm_num))
  change -se ≤ Real.sin (1/25)-sp ∧ Real.sin (1/25)-sp ≤ se at hs
  change -ce ≤ Real.cos (1/25)-cp ∧ Real.cos (1/25)-cp ≤ ce at hc
  have hb0 : (0 : ℝ) ≤ 517/20000-19/(15000*Real.sqrt 2) := by
    have : (19/(15000*l2) : ℝ) < 517/20000 := by norm_num [l2]
    linarith
  have hsl : (0 : ℝ) ≤ sp-se := by norm_num [sp,se]
  have hsin : 0 ≤ Real.sin (1/25) := by linarith [hs.1]
  have hprodlo := mul_le_mul
    (show (517/20000-19/(15000*l2) : ℝ) ≤ 517/20000-19/(15000*Real.sqrt 2) by linarith)
    (show sp-se ≤ Real.sin (1/25) by linarith [hs.1]) hsl hb0
  have hprodhi := mul_le_mul
    (show (517/20000-19/(15000*Real.sqrt 2) : ℝ) ≤ 517/20000-19/(15000*u2) by linarith)
    (show Real.sin (1/25) ≤ sp+se by linarith [hs.2]) hsin
    (by norm_num [u2] : (0 : ℝ) ≤ 517/20000-19/(15000*u2))
  have hlow : -(4901213942/10000000000000 : ℝ) <
      (1881/4000)*(1-cp-ce)-(517/20000-19/(15000*u2))*(sp+se)+(19*l3/10000)*(1/25) := by
    norm_num [cp,ce,sp,se,u2,l3]
  have hhigh : (1881/4000)*(1-cp+ce)-(517/20000-19/(15000*l2))*(sp-se)+
      (19*u3/10000)*(1/25) < -(4901213940/10000000000000 : ℝ) := by
    norm_num [cp,ce,sp,se,l2,u3]
  unfold stepBound
  have hcl := mul_le_mul_of_nonneg_left
    (show 1-cp-ce ≤ 1-Real.cos (1/25) by linarith [hc.2])
    (by norm_num : (0 : ℝ) ≤ 1881/4000)
  have hcu := mul_le_mul_of_nonneg_left
    (show 1-Real.cos (1/25) ≤ 1-cp+ce by linarith [hc.1])
    (by norm_num : (0 : ℝ) ≤ 1881/4000)
  have hql : (19*l3/10000)*(1/25) ≤ (19*Real.sqrt 3/10000)*(1/25) := by
    convert mul_le_mul_of_nonneg_left hl3 (by norm_num : (0 : ℝ) ≤ 19/250000) using 1 <;> ring
  have hqu : (19*Real.sqrt 3/10000)*(1/25) ≤ (19*u3/10000)*(1/25) := by
    convert mul_le_mul_of_nonneg_left hu3 (by norm_num : (0 : ℝ) ≤ 19/250000) using 1 <;> ring
  constructor
  · linarith only [hlow,hcl,hprodhi,hql]
  · linarith only [hhigh,hcu,hprodlo,hqu]

end PRA
