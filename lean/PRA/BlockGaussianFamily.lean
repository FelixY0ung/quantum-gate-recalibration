import PRA.GaussianFiniteSum
import PRA.GaussianLinearImage

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal
namespace PRA

theorem block_diagonal_quadratic {J : Type*} [Fintype J] [DecidableEq J]
    {κ : J → Type*} [∀ j, Fintype (κ j)]
    (R : ∀ j, Matrix (κ j) (κ j) ℝ) (a : (Σ j, κ j) → ℝ) :
    (∑ i, ∑ k, a i*(Matrix.blockDiagonal' R) i k*a k) =
      ∑ j, ∑ i, ∑ k, a ⟨j,i⟩*R j i k*a ⟨j,k⟩ := by
  simp only [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single j]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro k hk
    apply Finset.sum_eq_zero
    intro l _
    rw [Matrix.blockDiagonal'_apply_ne R i l hk.symm,mul_zero,zero_mul]

theorem independent_gaussian_block_family {Ω J : Type*} [MeasurableSpace Ω]
    [Fintype J] [DecidableEq J] {κ : J → Type*} [∀ j, Fintype (κ j)]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (X : ∀ j, Ω → κ j → ℝ) (hXm : ∀ j, Measurable (X j)) (hI : iIndepFun X mu)
    (m : ∀ j, κ j → ℝ) (R : ∀ j, Matrix (κ j) (κ j) ℝ)
    (hX : ∀ j, GaussianProjections mu (X j) (m j) (R j)) :
    GaussianProjections mu (fun w i => X i.1 w i.2) (fun i => m i.1 i.2)
      (Matrix.blockDiagonal' R) := by
  have hn : ∀ a : (Σ j, κ j) → ℝ,
      0 ≤ ∑ i, ∑ k, a i*(Matrix.blockDiagonal' R) i k*a k := by
    intro a
    rw [block_diagonal_quadratic]
    exact Finset.sum_nonneg (fun j _ => (hX j).nonnegative _)
  refine ⟨?_,hn,?_⟩
  · intro ⟨j,i⟩ ⟨k,l⟩
    by_cases h : j=k
    · subst k
      simpa only [Matrix.blockDiagonal'_apply_eq] using (hX j).symmetric i l
    · rw [Matrix.blockDiagonal'_apply_ne R i l h,
        Matrix.blockDiagonal'_apply_ne R l i (Ne.symm h)]
  · intro a
    let Z := fun j w => ∑ i, a ⟨j,i⟩*X j w i
    have hZm : ∀ j, Measurable (Z j) := by intro j; dsimp [Z]; fun_prop
    have hIZ : iIndepFun Z mu := hI.comp
      (fun j (x : κ j → ℝ) => ∑ i, a ⟨j,i⟩*x i) (by intro j; fun_prop)
    have hh := independent_gaussian_finite_sum mu Z hZm hIZ
      (fun j => ∑ i, a ⟨j,i⟩*m j i)
      (fun j => ⟨∑ i, ∑ k, a ⟨j,i⟩*R j i k*a ⟨j,k⟩,(hX j).nonnegative _⟩)
      (fun j => (hX j).law _) Finset.univ
    have hv : (⟨∑ i, ∑ k, a i*(Matrix.blockDiagonal' R) i k*a k,hn a⟩ : ℝ≥0) =
        ∑ j, (⟨∑ i, ∑ k, a ⟨j,i⟩*R j i k*a ⟨j,k⟩,(hX j).nonnegative _⟩ : ℝ≥0) := by
      apply Subtype.ext
      calc
        _ = ∑ j, ∑ i, ∑ k, a ⟨j,i⟩*R j i k*a ⟨j,k⟩ := block_diagonal_quadratic R a
        _ = _ := (map_sum NNReal.toRealHom
          (fun j => (⟨∑ i, ∑ k, a ⟨j,i⟩*R j i k*a ⟨j,k⟩,(hX j).nonnegative _⟩ : ℝ≥0))
          Finset.univ).symm
    rw [hv]
    simpa only [Fintype.sum_sigma,Z] using hh

end PRA
