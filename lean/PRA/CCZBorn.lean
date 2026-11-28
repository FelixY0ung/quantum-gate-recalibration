import PRA.CCZChoi

open Matrix
namespace PRA

noncomputable def firstPlusDensity : ThreeQubitMatrix := fun i j =>
  if i.2 = 0 ∧ j.2 = 0 then 1/2 else 0

noncomputable def firstPlusYEffect : ThreeQubitMatrix := fun i j =>
  if i.2 = j.2 then
    if i.1 = j.1 then 1/2 else if i.1 = 0 then -Complex.I/2 else Complex.I/2
  else 0

theorem ccz_channel_entry (lam theta : ℝ) (rho : ThreeQubitMatrix)
    (i j : ThreeQubitIndex) :
    cczDephasedChannel lam theta rho i j =
      (((1+lam)/2 : ℝ) : ℂ)*(cczSign i*firstPhase theta i)*rho i j*
        star (cczSign j*firstPhase theta j)+
      (((1-lam)/2 : ℝ) : ℂ)*(firstZSign i*(cczSign i*firstPhase theta i))*rho i j*
        star (firstZSign j*(cczSign j*firstPhase theta j)) := by
  simp [cczDephasedChannel, cczErrorUnitary, firstZMatrix, diagonal_mul_diagonal,
    diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem ccz_supplemental_born_probability (lam theta : ℝ) :
    trace (firstPlusYEffect*cczDephasedChannel lam theta firstPlusDensity) =
      (((1+lam*Real.sin (2*theta))/2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ccz_channel_entry]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, firstPlusYEffect,
    firstPlusDensity, cczSign, firstZSign, firstPhase, Prod.ext_iff]
  simp (disch := decide) only [if_pos, if_neg]
  apply Complex.ext <;>
    norm_num [firstPlusYEffect, firstPlusDensity, cczSign, firstZSign, firstPhase,
      Complex.mul_re, Complex.mul_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.sin_two_mul, Prod.ext_iff]
  all_goals
    rw [show 2*(theta : ℂ) = ((2*theta : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin]
  all_goals norm_num only [Complex.ofReal_re, Complex.ofReal_im, Real.sin_two_mul, mul_zero]
  all_goals nlinarith [Real.sin_sq_add_cos_sq theta]

end PRA
