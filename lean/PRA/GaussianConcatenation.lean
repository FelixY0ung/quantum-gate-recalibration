import PRA.GaussianIndependentSum

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal
namespace PRA

theorem independent_gaussian_concatenation {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (mu : Measure Ω) [IsProbabilityMeasure mu] (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ)
    (mx : ι → ℝ) (my : κ → ℝ) (P : Matrix ι ι ℝ) (Q : Matrix κ κ ℝ)
    (hX : GaussianProjections mu X mx P) (hY : GaussianProjections mu Y my Q)
    (hI : IndepFun X Y mu) :
    GaussianProjections mu (fun w => Sum.elim (X w) (Y w)) (Sum.elim mx my)
      (Matrix.fromBlocks P 0 0 Q) := by
  have hquad (a : ι ⊕ κ → ℝ) :
      (∑ i, ∑ j, a i*(Matrix.fromBlocks P 0 0 Q) i j*a j) =
      (∑ i, ∑ j, a (Sum.inl i)*P i j*a (Sum.inl j))+
      (∑ i, ∑ j, a (Sum.inr i)*Q i j*a (Sum.inr j)) := by
    simp [Fintype.sum_sum_type, Matrix.fromBlocks]
  have hn : ∀ a : ι ⊕ κ → ℝ,
      0 ≤ ∑ i, ∑ j, a i*(Matrix.fromBlocks P 0 0 Q) i j*a j := by
    intro a
    rw [hquad]
    exact add_nonneg (hX.nonnegative _) (hY.nonnegative _)
  refine ⟨?_, hn, ?_⟩
  · intro i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks, hX.symmetric, hY.symmetric]
  · intro a
    have hx := hX.law (fun i => a (Sum.inl i))
    have hy := hY.law (fun i => a (Sum.inr i))
    have hax : Measurable (fun x : ι → ℝ => ∑ i, a (Sum.inl i)*x i) := by fun_prop
    have hay : Measurable (fun y : κ → ℝ => ∑ i, a (Sum.inr i)*y i) := by fun_prop
    have hh := gaussian_independent_sum mu _ _ _ _ _ _ hx hy (hI.comp hax hay)
    have hv : (⟨∑ i, ∑ j, a i*(Matrix.fromBlocks P 0 0 Q) i j*a j, hn a⟩ : ℝ≥0) =
        (⟨∑ i, ∑ j, a (Sum.inl i)*P i j*a (Sum.inl j), hX.nonnegative _⟩ : ℝ≥0)+
        (⟨∑ i, ∑ j, a (Sum.inr i)*Q i j*a (Sum.inr j), hY.nonnegative _⟩ : ℝ≥0) := by
      apply Subtype.ext
      exact hquad a
    rw [hv]
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hh

end PRA
