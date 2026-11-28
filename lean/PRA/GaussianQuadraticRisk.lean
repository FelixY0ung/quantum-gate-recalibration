import PRA.GaussianMoments

open MeasureTheory ProbabilityTheory
namespace PRA

theorem gaussian_coordinate_cross_moment {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (mu : Measure Ω) (X : Ω → ι → ℝ) (m : ι → ℝ) (P : Matrix ι ι ℝ)
    (h : GaussianProjections mu X m P) (i j : ι) :
    (∫ w, X w i*X w j ∂mu) = m i*m j+P i j := by
  classical
  have hi := gaussian_coordinate_moments mu X m P h i
  have hj := gaussian_coordinate_moments mu X m P h j
  have hijInt := hi.2.2.integrable_mul hj.2.2
  change Integrable (fun w => X w i*X w j) mu at hijInt
  have hiiInt : Integrable (fun w => (X w i)^2) mu := by
    simpa only [pow_two] using hi.2.2.integrable_mul hi.2.2
  have hjjInt : Integrable (fun w => (X w j)^2) mu := by
    simpa only [pow_two] using hj.2.2.integrable_mul hj.2.2
  have hl := h.law (Pi.single i 1+Pi.single j 1)
  simp [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, Pi.single_apply] at hl
  have hs := (gaussian_law_moments mu (fun w => X w i+X w j) (m i+m j) _ hl).2.1
  have heq : (fun w => (X w i+X w j)^2) =
      (fun w => (X w i)^2+2*(X w i*X w j)+(X w j)^2) := by
    funext w
    ring
  have hmulInt : Integrable (fun w => 2*(X w i*X w j)) mu := hijInt.const_mul 2
  have haddInt : Integrable (fun w => (X w i)^2+2*(X w i*X w j)) mu := hiiInt.add hmulInt
  rw [heq, integral_add haddInt hjjInt,
    integral_add hiiInt hmulInt, integral_const_mul, hi.2.1, hj.2.1] at hs
  change m i^2+P i i+2*(∫ w, X w i*X w j ∂mu)+(m j^2+P j j) =
    (m i+m j)^2+(P i i+P j i+(P i j+P j j)) at hs
  nlinarith [h.symmetric i j]

theorem gaussian_shifted_cross_moment {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (mu : Measure Ω) [IsProbabilityMeasure mu] (X : Ω → ι → ℝ) (m : ι → ℝ)
    (P : Matrix ι ι ℝ) (h : GaussianProjections mu X m P) (c : ι → ℝ) (i j : ι) :
    (∫ w, (X w i-c i)*(X w j-c j) ∂mu) = (m i-c i)*(m j-c j)+P i j := by
  have hi := gaussian_coordinate_moments mu X m P h i
  have hj := gaussian_coordinate_moments mu X m P h j
  have hiInt := hi.2.2.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hjInt := hj.2.2.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hijInt := hi.2.2.integrable_mul hj.2.2
  change Integrable (fun w => X w i*X w j) mu at hijInt
  have hci : Integrable (fun w => c j*X w i) mu := hiInt.const_mul (c j)
  have hcj : Integrable (fun w => c i*X w j) mu := hjInt.const_mul (c i)
  have hsub1 : Integrable (fun w => X w i*X w j-c j*X w i) mu := hijInt.sub hci
  have hsub2 : Integrable (fun w => X w i*X w j-c j*X w i-c i*X w j) mu := hsub1.sub hcj
  have heq : (fun w => (X w i-c i)*(X w j-c j)) =
      (fun w => X w i*X w j-c j*X w i-c i*X w j+c i*c j) := by
    funext w
    ring
  rw [heq, integral_add hsub2 (integrable_const _), integral_sub hsub1 hcj,
    integral_sub hijInt hci, integral_const_mul, integral_const_mul,
    gaussian_coordinate_cross_moment mu X m P h i j, hi.1, hj.1]
  simp
  ring

noncomputable def finiteQuadratic {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, W i j*x i*x j

theorem gaussian_quadratic_risk {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (mu : Measure Ω) [IsProbabilityMeasure mu] (X : Ω → ι → ℝ) (m : ι → ℝ)
    (P : Matrix ι ι ℝ) (h : GaussianProjections mu X m P) (W : Matrix ι ι ℝ) (c : ι → ℝ) :
    (∫ w, finiteQuadratic W (X w-c) ∂mu) = finiteQuadratic W (m-c)+Matrix.trace (W*P) := by
  classical
  have hiLp (i : ι) : MemLp (fun w => X w i-c i) 2 mu :=
    (gaussian_coordinate_moments mu X m P h i).2.2.sub (memLp_const _)
  have hInt (i j : ι) : Integrable (fun w => W i j*(X w i-c i)*(X w j-c j)) mu := by
    convert ((hiLp i).integrable_mul (hiLp j)).const_mul (W i j) using 1
    funext w
    simp only [Pi.mul_apply]
    ring
  change (∫ w, ∑ i, ∑ j, W i j*(X w i-c i)*(X w j-c j) ∂mu) = _
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hInt i j))]
  have heval (i j : ι) : (∫ w, W i j*(X w i-c i)*(X w j-c j) ∂mu) =
      W i j*((m i-c i)*(m j-c j)+P i j) := by
    have heq : (fun w => W i j*(X w i-c i)*(X w j-c j)) =
        (fun w => W i j*((X w i-c i)*(X w j-c j))) := by
      funext w
      ring
    rw [heq, integral_const_mul, gaussian_shifted_cross_moment mu X m P h c i j]
  simp_rw [integral_finset_sum _ (fun j _ => hInt _ j), heval]
  simp only [finiteQuadratic, Pi.sub_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [h.symmetric j i]
  ring

end PRA
