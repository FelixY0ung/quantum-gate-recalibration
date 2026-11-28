import PRA.FixedHamiltonianPulse
import PRA.PiecewiseQuantumBudget

open Set MeasureTheory Filter Matrix
open scoped Topology BigOperators Matrix.L2OpNorm
namespace PRA
namespace FixedHamiltonianPulse
variable {n E : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (p : FixedHamiltonianPulse n E)

theorem path_quantum_derivative_budget (x : E)
    (hcp : ∀ t s : EvolutionTime p.partition.duration, (s : ℝ) ≤ t →
      channelCompletelyPositive (p.propagator x (t, s)).toLinearMap)
    (htp : ∀ t s : EvolutionTime p.partition.duration, (s : ℝ) ≤ t →
      ∀ X, trace (p.propagator x (t, s) X) = trace X)
    (q : ℕ) (v : Fin q → E) (t : EvolutionTime p.partition.duration) :
    AnalyticAt ℝ (fun h => p.path h t) x ∧
      DiamondBounded (iteratedFDeriv ℝ q (fun h => p.path h t) x v).toLinearMap ∧
      allFiniteDiamondNorm (iteratedFDeriv ℝ q (fun h => p.path h t) x v).toLinearMap ≤
        ∏ i, quantumDirectionalBudget (hamiltonianFamilyGenerator p.directions) (v i) t := by
  let P := p.partition
  have hg (r : EvolutionTime P.duration) :=
    clipped_time_grid_inputs P.cut P.steps P.duration r P.monotone P.first P.last r.property
  have hycp : ∀ r : EvolutionTime P.duration, channelCompletelyPositive (p.path x r).toLinearMap := by
    intro r
    rw [← p.propagator_reference x r]
    exact hcp r (Set.projIcc 0 P.duration P.nonneg 0)
      (by simpa only [Set.projIcc_of_mem P.nonneg ⟨le_refl _, P.nonneg⟩] using r.property.1)
  have hytp : ∀ r : EvolutionTime P.duration, ∀ X, trace (p.path x r X) = trace X := by
    intro r X
    rw [← p.propagator_reference x r]
    exact htp r (Set.projIcc 0 P.duration P.nonneg 0)
      (by simpa only [Set.projIcc_of_mem P.nonneg ⟨le_refl _, P.nonneg⟩] using r.property.1) X
  apply piecewise_hamiltonian_quantum_derivative_budget P.duration P.nonneg
    (p.propagator x) (p.generator x) p.directions p.directions_integrable (p.path x) p.path x
    (fun _ => P.steps) (fun r => clippedTimeGrid P.cut r)
    (fun r => (hg r).1) (fun r => (hg r).2.1) (fun r => (hg r).2.2.1) (fun r => (hg r).2.2.2)
    (p.propagator_diagonal x) (p.propagator_reference x)
    (Eventually.of_forall (fun h => p.path_initial (x + h)))
    (p.propagator_backward_derivative x)
    (Eventually.of_forall (fun h r j hj s hs => by
      have hd := p.path_piecewise_time_derivative (x + h) j hj s (clipped_piece_subset _ _ _ hs)
      rw [p.generator_affine_increment x h s] at hd
      exact hd))
    (fun h _ j hj s hs =>
      (ContinuousLinearMap.apply ℝ (Matrix n n ℂ) h).continuous.continuousAt.comp
        (piecewise_on_partition_continuousAt _ _ p.direction_pieces j hj s
          (clipped_piece_subset _ _ _ hs)))
    hcp htp hycp hytp q v t

end FixedHamiltonianPulse
end PRA
