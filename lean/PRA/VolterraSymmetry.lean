import PRA.VolterraHigherDerivatives
import Mathlib.GroupTheory.Perm.Fin

open Set MeasureTheory
open scoped BigOperators
namespace PRA

def remainingDirectionIndex {n : ℕ} (i : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  Equiv.swap 0 i j.succ

theorem remaining_direction_index_injective {n : ℕ} (i : Fin (n + 1)) :
    Function.Injective (remainingDirectionIndex i) :=
  (Equiv.swap 0 i).injective.comp (Fin.succ_injective n)

theorem remaining_direction_index_ne {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    remainingDirectionIndex i j ≠ i := by
  intro h
  have he := (Equiv.swap 0 i).injective
    (show Equiv.swap 0 i j.succ = Equiv.swap 0 i 0 by simpa [remainingDirectionIndex] using h)
  exact Fin.succ_ne_zero j he

theorem prod_remaining_directions {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin (n + 1) → M) (i : Fin (n + 1)) :
    (∏ j : Fin n, f (remainingDirectionIndex i j)) =
      ∏ j ∈ (Finset.univ : Finset (Fin (n + 1))).erase i, f j := by
  classical
  apply Finset.prod_bij (fun j _ => remainingDirectionIndex i j)
  · intro j _
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact remaining_direction_index_ne i j
  · intro j _ k _ h
    exact remaining_direction_index_injective i h
  · intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hne : Equiv.swap 0 i j ≠ 0 := by
      intro h
      have := congrArg (Equiv.swap 0 i) h
      simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      exact hji this
    have hex : ∃ k : Fin n, Equiv.swap 0 i j = k.succ := by
      exact Fin.cases (fun h => False.elim (h rfl)) (fun k _ => ⟨k, rfl⟩)
        (Equiv.swap 0 i j) hne
    obtain ⟨k, hk⟩ := hex
    refine ⟨k, Finset.mem_univ _, ?_⟩
    have := congrArg (Equiv.swap 0 i) hk
    simpa only [Equiv.swap_apply_self, remainingDirectionIndex] using this.symm
  · intro j _
    rfl

section
variable {A E : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (T : ℝ) (hT : 0 ≤ T)

noncomputable def symmetricVolterraPath
    (U : C(EvolutionTime T × EvolutionTime T, A))
    (B : ℝ → E →L[ℝ] A) (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A)) {n : ℕ} (v : Fin n → E) : C(EvolutionTime T, A) :=
  ∑ sigma : Equiv.Perm (Fin n),
    orderedVolterraPath T hT U B hB y0 (List.ofFn (fun i => v (sigma i)))

theorem symmetric_volterra_zero
    (U : C(EvolutionTime T × EvolutionTime T, A))
    (B : ℝ → E →L[ℝ] A) (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A)) (v : Fin 0 → E) :
    symmetricVolterraPath T hT U B hB y0 v = y0 := by
  simp [symmetricVolterraPath, orderedVolterraPath]

theorem symmetric_volterra_succ
    (U : C(EvolutionTime T × EvolutionTime T, A))
    (B : ℝ → E →L[ℝ] A) (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A)) {n : ℕ} (v : Fin (n + 1) → E) :
    symmetricVolterraPath T hT U B hB y0 v =
      ∑ i : Fin (n + 1),
        volterraOperator T hT U (fun s => B s (v i)) (hB.apply_continuousLinearMap (v i))
          (symmetricVolterraPath T hT U B hB y0
            (fun j => v (remainingDirectionIndex i j))) := by
  classical
  unfold symmetricVolterraPath
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro sigma _
  rw [List.ofFn_succ]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ, orderedVolterraPath, remainingDirectionIndex]

end
end PRA
