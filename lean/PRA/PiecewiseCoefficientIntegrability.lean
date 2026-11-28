import Mathlib

open Set MeasureTheory Filter
open scoped Topology
namespace PRA

theorem interval_integrable_continuous_piece_extension {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f g : ℝ → F) (a b : ℝ) (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (he : EqOn f g (Ioo a b)) :
    IntervalIntegrable f volume a b := by
  apply (hg.intervalIntegrable_of_Icc hab).congr
  rw [uIoc_of_le hab]
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ b := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with x hx hn
  exact (he ⟨hx.1, lt_of_le_of_ne hx.2 hn⟩).symm

theorem finite_piecewise_coefficient_integrable {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (grid : ℕ → ℝ) (N : ℕ)
    (hgrid : ∀ j < N, grid j ≤ grid (j + 1))
    (hpieces : ∀ j < N, ∃ g : ℝ → F,
      ContinuousOn g (Icc (grid j) (grid (j + 1))) ∧ EqOn f g (Ioo (grid j) (grid (j + 1)))) :
    IntervalIntegrable f volume (grid 0) (grid N) := by
  apply IntervalIntegrable.trans_iterate
  intro j hj
  obtain ⟨g, hg, he⟩ := hpieces j hj
  exact interval_integrable_continuous_piece_extension f g _ _ (hgrid j hj) hg he

end PRA
