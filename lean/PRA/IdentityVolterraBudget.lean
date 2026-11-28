import PRA.ScalarVolterraFamily
import PRA.VolterraSharpBudget
import PRA.CumulativeBudget
import PRA.ClippedPartitionData
import PRA.VolterraFactorialIdentity

open Set MeasureTheory
open scoped BigOperators
namespace PRA
section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  (T : ℝ) (hT : 0 ≤ T)

noncomputable def identityVolterraKernel : C(EvolutionTime T × EvolutionTime T, A) :=
  ContinuousMap.const _ 1

noncomputable def identityVolterraInitial : C(EvolutionTime T, A) := ContinuousMap.const _ 1

theorem identity_volterra_symmetric_budget
    (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T))
    (hone : ‖(1 : A)‖ ≤ 1)
    (grid : ℕ → ℝ) (N : ℕ) (hgrid : Monotone grid) (hfirst : grid 0 = 0) (hlast : grid N = T)
    (hc : ∀ j < N, ∀ s ∈ Ioo (grid j) (grid (j + 1)), ContinuousAt b s)
    (q : ℕ) (t : EvolutionTime T) :
    ‖symmetricVolterraPath T hT (identityVolterraKernel T) (scalarVolterraGenerator b)
      (scalar_volterra_generator_integrable T b hb) (identityVolterraInitial T)
        (fun _ : Fin q => (1 : ℝ)) t‖ ≤ cumulativeBudget (fun s => ‖b s‖) t ^ q := by
  let k : ℝ → ℝ → ℝ := fun h s => |h| * ‖b s‖
  let K : ℝ → ℝ → ℝ := fun h s => |h| * cumulativeBudget (fun r => ‖b r‖) s
  have hi : IntervalIntegrable (fun s => ‖b s‖) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact hb.norm
  have hg (r : EvolutionTime T) := clipped_time_grid_inputs grid N T r hgrid hfirst hlast r.property
  have hs := symmetric_volterra_sharp_budget T hT (identityVolterraKernel T) (scalarVolterraGenerator b)
    (scalar_volterra_generator_integrable T b hb) (identityVolterraInitial T) k K
    (fun h => hi.const_mul |h|)
    (fun h => continuousOn_const.mul (cumulative_budget_continuousOn (fun r => ‖b r‖) T hT hi))
    (fun h => by simp only [K, cumulative_budget_zero, mul_zero])
    (fun _ => N) (fun r => clippedTimeGrid grid r)
    (fun r => (hg r).1) (fun r => (hg r).2.1)
    (fun r => (hg r).2.2.1) (fun r => (hg r).2.2.2)
    (by
      intro h r j hj s hs
      have hin := clipped_piece_subset (grid j) (grid (j + 1)) r hs
      have hbound := (hg r).2.2.2 j hj
      have hd := cumulative_budget_hasDerivAt (fun r => ‖b r‖) T hT hi s
        ⟨hbound.1.trans_lt hs.1, hs.2.trans_le hbound.2⟩ (hc j hj s hin).norm
      exact hd.const_mul |h|)
    (fun _ _ _ => hone)
    (fun h s _ => (scalar_volterra_generator_norm b s h).le)
    (fun _ => hone) q (fun _ => (1 : ℝ)) t
  simpa only [K, abs_one, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hs

theorem identity_volterra_ordered_factorial_budget
    (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T))
    (hone : ‖(1 : A)‖ ≤ 1)
    (grid : ℕ → ℝ) (N : ℕ) (hgrid : Monotone grid) (hfirst : grid 0 = 0) (hlast : grid N = T)
    (hc : ∀ j < N, ∀ s ∈ Ioo (grid j) (grid (j + 1)), ContinuousAt b s)
    (q : ℕ) (t : EvolutionTime T) :
    ‖orderedVolterraPath T hT (identityVolterraKernel T) (scalarVolterraGenerator b)
      (scalar_volterra_generator_integrable T b hb) (identityVolterraInitial T)
        (List.replicate q (1 : ℝ)) t‖ ≤ cumulativeBudget (fun s => ‖b s‖) t ^ q / (q.factorial : ℝ) := by
  exact ordered_volterra_factorial_from_symmetric_bound T hT _ _ _ _ q 1 t _
    (identity_volterra_symmetric_budget T hT b hb hone grid N hgrid hfirst hlast hc q t)

end
end PRA
