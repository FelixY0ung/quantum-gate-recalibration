import PRA.GaussianMoments

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal
namespace PRA

theorem real_linear_form_pullback {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (a : κ → ℝ) (x : ι → ℝ) :
    (∑ i, a i*(A*ᵥx) i) = ∑ j, (Aᵀ*ᵥa) j*x j := by
  change dotProduct a (A*ᵥx) = dotProduct (Aᵀ*ᵥa) x
  rw [dotProduct_mulVec]
  have hh : a ᵥ* A = Aᵀ*ᵥa := by
    simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose Aᵀ a
  rw [hh]

theorem covariance_quadratic_dot {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (a : ι → ℝ) :
    (∑ i, ∑ j, a i*P i j*a j) = dotProduct a (P*ᵥa) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

theorem covariance_linear_pullback {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (P : Matrix ι ι ℝ) (a : κ → ℝ) :
    (∑ i, ∑ j, a i*(A*P*Aᵀ) i j*a j) =
      ∑ i, ∑ j, (Aᵀ*ᵥa) i*P i j*(Aᵀ*ᵥa) j := by
  rw [covariance_quadratic_dot, covariance_quadratic_dot]
  simp only [← Matrix.mulVec_mulVec]
  exact real_linear_form_pullback A a (P*ᵥ(Aᵀ*ᵥa))

theorem gaussian_linear_image {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] (mu : Measure Ω) (X : Ω → ι → ℝ)
    (m : ι → ℝ) (P : Matrix ι ι ℝ) (h : GaussianProjections mu X m P)
    (A : Matrix κ ι ℝ) :
    GaussianProjections mu (fun w => A*ᵥX w) (A*ᵥm) (A*P*Aᵀ) := by
  have hPt : Pᵀ = P := by ext i j; exact h.symmetric j i
  have hn : ∀ a : κ → ℝ, 0 ≤ ∑ i, ∑ j, a i*(A*P*Aᵀ) i j*a j := by
    intro a
    rw [covariance_linear_pullback]
    exact h.nonnegative _
  refine ⟨?_, hn, ?_⟩
  · intro i j
    have ht : (A*P*Aᵀ)ᵀ = A*P*Aᵀ := by simp [Matrix.transpose_mul, hPt, Matrix.mul_assoc]
    exact congrArg (fun M : Matrix κ κ ℝ => M j i) ht
  · intro a
    have hv : (⟨∑ i, ∑ j, a i*(A*P*Aᵀ) i j*a j, hn a⟩ : ℝ≥0) =
        ⟨∑ i, ∑ j, (Aᵀ*ᵥa) i*P i j*(Aᵀ*ᵥa) j, h.nonnegative _⟩ :=
      Subtype.ext (covariance_linear_pullback A P a)
    simp_rw [real_linear_form_pullback A a]
    rw [hv]
    exact h.law (Aᵀ*ᵥa)

end PRA
