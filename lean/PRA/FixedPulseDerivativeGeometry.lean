import PRA.FixedPulseQuantumBudget
import PRA.VolterraInsertionGeometry

open Set MeasureTheory Filter Matrix
open scoped Topology BigOperators Matrix.L2OpNorm
namespace PRA
namespace FixedHamiltonianPulse
variable {n E : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (p : FixedHamiltonianPulse n E)

omit [FiniteDimensional ℝ E] in
theorem path_volterra_variation (x h : E) (t : EvolutionTime p.partition.duration) :
    p.path (x + h) t - p.path x t = ∫ s in (0 : ℝ)..(t : ℝ),
      volterraKernel p.partition.duration p.partition.nonneg (p.propagator x)
        (fun s => hamiltonianFamilyGenerator p.directions s h) (p.path (x + h)) t s := by
  let P := p.partition
  have hg (r : EvolutionTime P.duration) :=
    clipped_time_grid_inputs P.cut P.steps P.duration r P.monotone P.first P.last r.property
  exact piecewise_model_volterra_equation P.duration P.nonneg (p.propagator x) (p.generator x)
    (hamiltonianFamilyGenerator p.directions)
    (hamiltonian_family_generator_integrable _ _ p.directions_integrable) (p.path x)
    (fun h => p.path (x + h)) h (fun _ => P.steps) (fun r => clippedTimeGrid P.cut r)
    (fun r => (hg r).1) (fun r => (hg r).2.1) (fun r => (hg r).2.2.1) (fun r => (hg r).2.2.2)
    (p.propagator_diagonal x) (p.propagator_reference x) (p.path_initial (x + h))
    (p.propagator_backward_derivative x)
    (fun r j hj s hs => by
      have hd := p.path_piecewise_time_derivative (x + h) j hj s (clipped_piece_subset _ _ _ hs)
      rw [p.generator_affine_increment x h s] at hd
      exact hd) t

theorem path_iterated_derivative (x : E) (q : ℕ) (v : Fin q → E)
    (t : EvolutionTime p.partition.duration) :
    iteratedFDeriv ℝ q (fun h => p.path h t) x v =
      ∑ sigma : Equiv.Perm (Fin q), orderedVolterraPath p.partition.duration p.partition.nonneg
        (p.propagator x) (hamiltonianFamilyGenerator p.directions)
        (hamiltonian_family_generator_integrable _ _ p.directions_integrable) (p.path x)
        (List.ofFn (fun i => v (sigma i))) t := by
  exact volterra_endpoint_shifted_iteratedFDeriv _ _ _ _ _ _ p.path x
    (Eventually.of_forall (fun h t => p.path_volterra_variation x h t)) t q v

theorem path_amplified_nonzero_derivative_geometry {k : Type*} [Fintype k] [DecidableEq k]
    (x : E)
    (hcp : ∀ t s : EvolutionTime p.partition.duration, (s : ℝ) ≤ t →
      channelCompletelyPositive (p.propagator x (t, s)).toLinearMap)
    (htp : ∀ t s : EvolutionTime p.partition.duration, (s : ℝ) ≤ t →
      ∀ X, trace (p.propagator x (t, s) X) = trace X)
    (hHerm : ∀ a s, (p.directions s a).IsHermitian)
    (q : ℕ) (v : Fin (q + 1) → E) (t : EvolutionTime p.partition.duration)
    (X : Matrix (n × k) (n × k) ℂ) (hX : X.IsHermitian) :
    (amplifiedInputMap X (iteratedFDeriv ℝ (q + 1) (fun h => p.path h t) x v)).IsHermitian ∧
      trace (amplifiedInputMap X (iteratedFDeriv ℝ (q + 1) (fun h => p.path h t) x v)) = 0 := by
  have hycp : ∀ r : EvolutionTime p.partition.duration, channelCompletelyPositive (p.path x r).toLinearMap := by
    intro r
    rw [← p.propagator_reference x r]
    exact hcp r (Set.projIcc 0 p.partition.duration p.partition.nonneg 0)
      (by simpa only [Set.projIcc_of_mem p.partition.nonneg ⟨le_refl _, p.partition.nonneg⟩] using r.property.1)
  rw [p.path_iterated_derivative, map_sum]
  constructor
  · change (∑ sigma : Equiv.Perm (Fin (q + 1)), amplifiedInputMap X
        (orderedVolterraPath p.partition.duration p.partition.nonneg (p.propagator x)
          (hamiltonianFamilyGenerator p.directions) _ (p.path x) (List.ofFn (fun i => v (sigma i))) t))ᴴ = _
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro sigma _
    exact ordered_volterra_amplified_hermitian _ _ _ _ _ _ hcp
      (fun a s Y => hamiltonian_direction_star _ (hHerm a s) Y) hycp _ t X hX
  · rw [Matrix.trace_sum]
    apply Finset.sum_eq_zero
    intro sigma _
    rw [List.ofFn_succ]
    exact ordered_volterra_amplified_traceless _ _ _ _ _ _ htp
      (fun a s Y => hamiltonian_direction_trace_zero _ Y) _ _ t X

end FixedHamiltonianPulse
end PRA
