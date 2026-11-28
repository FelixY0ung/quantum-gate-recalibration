import PRA.GaussianBlockIndependence

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace PRA

theorem gaussian_diagonal_block_marginals {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (mu : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ)
    (mx : ι → ℝ) (my : κ → ℝ) (P : Matrix ι ι ℝ) (Q : Matrix κ κ ℝ)
    (h : GaussianProjections mu (fun w => Sum.elim (X w) (Y w)) (Sum.elim mx my)
      (Matrix.fromBlocks P 0 0 Q)) :
    GaussianProjections mu X mx P ∧ GaussianProjections mu Y my Q := by
  have hnX : ∀ a : ι → ℝ, 0 ≤ ∑ i, ∑ j, a i*P i j*a j := by
    intro a
    simpa [Fintype.sum_sum_type, Matrix.fromBlocks] using h.nonnegative (Sum.elim a 0)
  have hnY : ∀ a : κ → ℝ, 0 ≤ ∑ i, ∑ j, a i*Q i j*a j := by
    intro a
    simpa [Fintype.sum_sum_type, Matrix.fromBlocks] using h.nonnegative (Sum.elim 0 a)
  constructor
  · refine ⟨?_, hnX, ?_⟩
    · intro i j
      exact h.symmetric (Sum.inl i) (Sum.inl j)
    · intro a
      simpa [Fintype.sum_sum_type, Matrix.fromBlocks] using h.law (Sum.elim a 0)
  · refine ⟨?_, hnY, ?_⟩
    · intro i j
      exact h.symmetric (Sum.inr i) (Sum.inr j)
    · intro a
      simpa [Fintype.sum_sum_type, Matrix.fromBlocks] using h.law (Sum.elim 0 a)

theorem gaussian_diagonal_blocks_independent {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (mu : Measure Ω) [IsProbabilityMeasure mu] (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ)
    (hXm : Measurable X) (hYm : Measurable Y)
    (mx : ι → ℝ) (my : κ → ℝ) (P : Matrix ι ι ℝ) (Q : Matrix κ κ ℝ)
    (h : GaussianProjections mu (fun w => Sum.elim (X w) (Y w)) (Sum.elim mx my)
      (Matrix.fromBlocks P 0 0 Q)) : IndepFun X Y mu := by
  have hm := gaussian_diagonal_block_marginals mu X Y mx my P Q h
  apply gaussian_block_independence mu X Y hXm hYm mx my P Q hm.1 hm.2
  intro a b
  have hl := h.law (Sum.elim a b)
  have hv : (⟨∑ i, ∑ j, (Sum.elim a b) i*(Matrix.fromBlocks P 0 0 Q) i j*(Sum.elim a b) j,
      h.nonnegative _⟩ : ℝ≥0) =
      (⟨∑ i, ∑ j, a i*P i j*a j, hm.1.nonnegative _⟩ : ℝ≥0)+
      (⟨∑ i, ∑ j, b i*Q i j*b j, hm.2.nonnegative _⟩ : ℝ≥0) := by
    apply Subtype.ext
    simp [Fintype.sum_sum_type, Matrix.fromBlocks]
  rw [hv] at hl
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hl

end PRA
