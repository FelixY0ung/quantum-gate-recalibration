import PRA.PauliModel

open Matrix
namespace PRA

noncomputable def plusXDensity : QubitMatrix := !![1/2,1/2;1/2,1/2]
noncomputable def plusYEffect : QubitMatrix := !![1/2,-Complex.I/2;Complex.I/2,1/2]
noncomputable def depolarize (eta : ℝ) (rho : QubitMatrix) : QubitMatrix :=
  (eta : ℂ) • rho + ((1-eta)/2 : ℝ) • (1 : QubitMatrix)

theorem rotateX_preserves_plusX (x : ℝ) :
    rotateX x * plusXDensity * (rotateX x)ᴴ = plusXDensity := by
  have hsc := Real.sin_sq_add_cos_sq (x/2)
  unfold rotateX
  generalize hC : Real.cos (x/2) = C at *
  generalize hS : Real.sin (x/2) = S at *
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [plusXDensity, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.mul_re, Complex.mul_im] <;>
      nlinarith

set_option maxHeartbeats 1000000 in
theorem rotation_born_probability (eta x y z : ℝ) :
    trace (plusYEffect * depolarize eta
      (rotateZ z * (rotateY y * (rotateX x * plusXDensity * (rotateX x)ᴴ) *
        (rotateY y)ᴴ) * (rotateZ z)ᴴ)) = (rotationProbability eta y z : ℂ) := by
  rw [rotateX_preserves_plusX]
  have hy := Real.sin_sq_add_cos_sq (y/2)
  have hz := Real.sin_sq_add_cos_sq (z/2)
  have hz' : Real.sin z = 2*Real.sin (z/2)*Real.cos (z/2) := by
    simpa only [show 2*(z/2) = z by ring] using Real.sin_two_mul (z/2)
  have hy' : Real.cos y = 2*Real.cos (y/2)^2-1 := by
    simpa only [show 2*(y/2) = y by ring] using Real.cos_two_mul (y/2)
  unfold rotateZ rotateY rotationProbability
  rw [hy', hz']
  generalize hCy : Real.cos (y/2) = Cy at *
  generalize hSy : Real.sin (y/2) = Sy at *
  generalize hCz : Real.cos (z/2) = Cz at *
  generalize hSz : Real.sin (z/2) = Sz at *
  apply Complex.ext <;>
    norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two,
      plusYEffect, plusXDensity, depolarize, Matrix.conjTranspose_apply,
      Complex.mul_re, Complex.mul_im, Complex.real_smul, ← Complex.ofReal_pow]
  · have hy2 : Sy^2 = 1-Cy^2 := by linarith
    have hz2 : Sz^2 = 1-Cz^2 := by linarith
    ring_nf
    rw [hy2, hz2]
    ring
  · ring

end PRA
