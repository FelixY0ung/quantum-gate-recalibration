import PRA.ScalarJet
import PRA.CurvatureSupport

namespace PRA

noncomputable def rotationTrace (x y z : ℝ) : ℝ :=
  Real.cos (x/2)*Real.cos (y/2)*Real.cos (z/2)+
  Real.sin (x/2)*Real.sin (y/2)*Real.sin (z/2)

noncomputable def rotationLoss (eta x y z : ℝ) : ℝ :=
  eta*(1-rotationTrace x y z ^ 2)+3*(1-eta)/4

noncomputable def rotationProbability (eta y z : ℝ) : ℝ :=
  (1+eta*Real.sin z*Real.cos y)/2

theorem rotation_trace_directional_jet (s x y z : ℝ) :
    ScalarJet (fun t => rotationTrace (x*t) (y*t) (z*t-s))
      (Real.cos (s/2)) (Real.sin (s/2)*z/2)
      (-Real.cos (s/2)*(x^2+y^2+z^2)/4-Real.sin (s/2)*x*y/2) := by
  have hc := scalarJet_mul
    (scalarJet_mul (scalarJet_cos_affine (x/2) 0) (scalarJet_cos_affine (y/2) 0))
    (scalarJet_cos_affine (z/2) (-s/2))
  have hs := scalarJet_mul
    (scalarJet_mul (scalarJet_sin_affine (x/2) 0) (scalarJet_sin_affine (y/2) 0))
    (scalarJet_sin_affine (z/2) (-s/2))
  convert scalarJet_add hc hs using 1
  · funext t
    simp only [rotationTrace]
    congr 2 <;> congr 2 <;> ring
  · simp [neg_div]
  · simp [neg_div]
    ring
  · simp [neg_div]
    ring

theorem rotation_loss_directional_jet (eta s x y z : ℝ) :
    ScalarJet (fun t => rotationLoss eta (x*t) (y*t) (z*t-s))
      (eta*(1-Real.cos (s/2)^2)+3*(1-eta)/4)
      (-eta*Real.cos (s/2)*Real.sin (s/2)*z)
      (eta*(Real.cos (s/2)^2*(x^2+y^2+z^2)/2+
        Real.cos (s/2)*Real.sin (s/2)*x*y-Real.sin (s/2)^2*z^2/2)) := by
  have h := rotation_trace_directional_jet s x y z
  convert scalarJet_add
    (scalarJet_mul (scalarJet_const eta)
      (scalarJet_sub (scalarJet_const 1) (scalarJet_mul h h)))
    (scalarJet_const (3*(1-eta)/4)) using 1
  · simp only [rotationLoss, pow_two]
  · ring
  · ring
  · ring

theorem rotation_paired_loss_jet (eta s x y z : ℝ) :
    ScalarJet (fun t => rotationLoss eta (x*t) (y*t) (z*t-s)-
      rotationLoss eta (x*t) (y*t) (z*t))
      (eta*(1-Real.cos s)/2) (-eta*Real.sin s*z/2)
      (eta*(Real.cos s-1)/4*(x^2+y^2)+eta*Real.sin s*x*y/2+
        eta*(Real.cos s-1)*z^2/2) := by
  have hd : Real.sin s = 2*Real.sin (s/2)*Real.cos (s/2) := by
    simpa only [show 2*(s/2) = s by ring] using Real.sin_two_mul (s/2)
  have hc : Real.cos s = 2*Real.cos (s/2)^2-1 := by
    simpa only [show 2*(s/2) = s by ring] using Real.cos_two_mul (s/2)
  have hsc := Real.sin_sq_add_cos_sq (s/2)
  convert scalarJet_sub (rotation_loss_directional_jet eta s x y z)
    (rotation_loss_directional_jet eta 0 x y z) using 1
  · simp
  · simp only [zero_div, Real.cos_zero, one_pow, mul_one, sub_self, mul_zero,
      zero_add, add_zero]
    rw [hc]
    ring
  · simp only [zero_div, Real.cos_zero, Real.sin_zero, mul_zero, zero_mul, sub_zero]
    rw [hd]
    ring
  · simp only [zero_div, Real.cos_zero, Real.sin_zero, one_pow, mul_one,
      mul_zero, zero_mul, add_zero, sub_zero]
    rw [hc, hd]
    have hS : Real.sin (s/2)^2 = 1-Real.cos (s/2)^2 := by linarith
    rw [hS]
    ring

theorem rotation_probability_jet (eta y z : ℝ) :
    ScalarJet (fun t => rotationProbability eta (y*t) (z*t))
      (1/2) (eta*z/2) 0 := by
  convert scalarJet_mul
    (scalarJet_add (scalarJet_const 1)
      (scalarJet_mul (scalarJet_const eta)
        (scalarJet_mul (scalarJet_sin_affine z 0) (scalarJet_cos_affine y 0))))
    (scalarJet_const (1/2)) using 1
  · funext t
    simp [rotationProbability]
    ring
  · simp
  · simp
    ring
  · simp

/- Because these identities hold for every direction (x,y,z), they give the
   full gradient and Hessian quadratic form, including mixed directions. -/
theorem rotation_paired_loss_derivatives (eta s x y z : ℝ) :
    deriv (fun t => rotationLoss eta (x*t) (y*t) (z*t-s)-
      rotationLoss eta (x*t) (y*t) (z*t)) 0 = -eta*Real.sin s*z/2 ∧
    deriv (deriv (fun t => rotationLoss eta (x*t) (y*t) (z*t-s)-
      rotationLoss eta (x*t) (y*t) (z*t))) 0 =
      eta*(Real.cos s-1)/4*(x^2+y^2)+eta*Real.sin s*x*y/2+
        eta*(Real.cos s-1)*z^2/2 :=
  ⟨(rotation_paired_loss_jet eta s x y z).first.deriv,
    (rotation_paired_loss_jet eta s x y z).second.deriv⟩

end PRA
