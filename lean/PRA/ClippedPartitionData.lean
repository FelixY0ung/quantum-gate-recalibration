import Mathlib

open Set
namespace PRA

def finitePartitionExtension {N : ℕ} (grid : Fin (N + 1) → ℝ) (j : ℕ) : ℝ :=
  grid ⟨min j N, Nat.lt_succ_of_le (Nat.min_le_right j N)⟩

theorem finite_partition_extension_monotone {N : ℕ} (grid : Fin (N + 1) → ℝ)
    (hgrid : Monotone grid) : Monotone (finitePartitionExtension grid) := by
  intro i j hij
  apply hgrid
  exact min_le_min_right N hij

theorem finite_partition_extension_endpoints {N : ℕ} (grid : Fin (N + 1) → ℝ) :
    finitePartitionExtension grid 0 = grid 0 ∧
      finitePartitionExtension grid N = grid (Fin.last N) := by
  constructor <;> simp [finitePartitionExtension, Fin.last]

def clippedTimeGrid (grid : ℕ → ℝ) (t : ℝ) (j : ℕ) : ℝ := min (grid j) t

theorem clipped_time_grid_inputs (grid : ℕ → ℝ) (N : ℕ) (T t : ℝ)
    (hgrid : Monotone grid) (hfirst : grid 0 = 0) (hlast : grid N = T)
    (ht : t ∈ Icc (0 : ℝ) T) :
    clippedTimeGrid grid t 0 = 0 ∧ clippedTimeGrid grid t N = t ∧
      (∀ j < N, clippedTimeGrid grid t j ≤ clippedTimeGrid grid t (j + 1)) ∧
      (∀ j < N, 0 ≤ clippedTimeGrid grid t j ∧ clippedTimeGrid grid t (j + 1) ≤ T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [clippedTimeGrid, hfirst, min_eq_left ht.1]
  · simp only [clippedTimeGrid, hlast, min_eq_right ht.2]
  · intro j _
    exact min_le_min_right t (hgrid (Nat.le_succ j))
  · intro j _
    have hj : 0 ≤ grid j := by simpa only [hfirst] using hgrid (Nat.zero_le j)
    exact ⟨le_min hj ht.1, (min_le_right _ _).trans ht.2⟩

theorem clipped_piece_subset (a b t : ℝ) :
    Ioo (min a t) (min b t) ⊆ Ioo a b := by
  intro s hs
  have hst : s < t := (lt_min_iff.mp hs.2).2
  rcases min_lt_iff.mp hs.1 with ha | ht
  · exact ⟨ha, (lt_min_iff.mp hs.2).1⟩
  · exact (not_lt_of_ge hst.le ht).elim

end PRA
