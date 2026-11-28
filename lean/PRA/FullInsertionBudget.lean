import PRA.DiamondAlgebra
import PRA.HamiltonianLift

open Matrix
open scoped Matrix.L2OpNorm
namespace PRA

structure CPTPInsertion (n : Type*) [Fintype n] [DecidableEq n] where
  channel : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ
  generator : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ
  completely_positive : channelCompletelyPositive channel
  trace_preserving : ∀ Y, trace (channel Y) = trace Y
  generator_bounded : DiamondBounded generator

noncomputable def fullInsertionMap {n : Type*} [Fintype n] [DecidableEq n]
    (a : CPTPInsertion n) := a.channel.comp a.generator

theorem full_insertion_map_bounded {n : Type*} [Fintype n] [DecidableEq n]
    (a : CPTPInsertion n) : DiamondBounded (fullInsertionMap a) :=
  diamond_composition_bounded a.channel a.generator
    (channel_cp_diamond_bounded a.channel a.completely_positive a.trace_preserving)
    a.generator_bounded

theorem full_insertion_map_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    (a : CPTPInsertion n) :
    allFiniteDiamondNorm (fullInsertionMap a) ≤ allFiniteDiamondNorm a.generator := by
  have hch := channel_cp_diamond_bounded a.channel a.completely_positive a.trace_preserving
  have hb := diamond_composition_norm_le a.channel a.generator hch a.generator_bounded
  apply hb.trans
  have hn := mul_le_mul_of_nonneg_right
    (channel_cp_diamond_norm_le_one a.channel a.completely_positive a.trace_preserving)
    (all_finite_diamond_norm_nonneg a.generator a.generator_bounded)
  simpa only [one_mul] using hn

theorem identity_channel_cp {n : Type*} [Fintype n] [DecidableEq n] :
    channelCompletelyPositive (LinearMap.id : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) := by
  intro d X hX
  exact hX

noncomputable def fullInsertionChain {n : Type*} [Fintype n] [DecidableEq n] :
    List (CPTPInsertion n) → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
  | [] => LinearMap.id
  | a :: rest => (fullInsertionMap a).comp (fullInsertionChain rest)

noncomputable def fullInsertionCost {n : Type*} [Fintype n] [DecidableEq n]
    (actions : List (CPTPInsertion n)) : ℝ :=
  (actions.map (fun a => allFiniteDiamondNorm a.generator)).prod

theorem full_insertion_cost_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (actions : List (CPTPInsertion n)) : 0 ≤ fullInsertionCost actions := by
  induction actions with
  | nil => norm_num [fullInsertionCost]
  | cons a rest hi =>
    exact mul_nonneg (all_finite_diamond_norm_nonneg a.generator a.generator_bounded) hi

theorem full_insertion_chain_budget {n : Type*} [Fintype n] [DecidableEq n]
    (actions : List (CPTPInsertion n)) :
    DiamondBounded (fullInsertionChain actions) ∧
      allFiniteDiamondNorm (fullInsertionChain actions) ≤ fullInsertionCost actions := by
  induction actions with
  | nil =>
    exact ⟨channel_cp_diamond_bounded _ identity_channel_cp (by intro X; rfl),
      channel_cp_diamond_norm_le_one _ identity_channel_cp (by intro X; rfl)⟩
  | cons a rest hi =>
    refine ⟨diamond_composition_bounded _ _ (full_insertion_map_bounded a) hi.1, ?_⟩
    have hb := diamond_composition_norm_le (fullInsertionMap a) (fullInsertionChain rest)
      (full_insertion_map_bounded a) hi.1
    apply hb.trans
    exact mul_le_mul (full_insertion_map_norm_le a) hi.2
      (all_finite_diamond_norm_nonneg _ hi.1)
      (all_finite_diamond_norm_nonneg a.generator a.generator_bounded)

theorem full_insertion_chain_action_bound {n : Type*} [Fintype n] [DecidableEq n]
    (actions : List (CPTPInsertion n)) (d : ℕ) (X : Matrix (n × Fin d) (n × Fin d) ℂ) :
    matrixTraceNorm (matrixAmplification (fullInsertionChain actions) X) ≤
      fullInsertionCost actions * matrixTraceNorm X := by
  have hb := full_insertion_chain_budget actions
  exact (full_diamond_action_bound _ hb.1 d X).trans
    (mul_le_mul_of_nonneg_right hb.2 (matrix_trace_norm_nonneg X))

noncomputable def hamiltonianInsertion {n : Type*} [Fintype n] [DecidableEq n]
    (channel : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hCP : channelCompletelyPositive channel) (hTP : ∀ X, trace (channel X) = trace X)
    (H : Matrix n n ℂ) : CPTPInsertion n where
  channel := channel
  generator := hamiltonianDirection H
  completely_positive := hCP
  trace_preserving := hTP
  generator_bounded := hamiltonian_diamond_bounded H

end PRA
