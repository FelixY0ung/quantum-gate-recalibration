import PRA.FixedTimePartition
import PRA.ConstructedPropagator
import PRA.HamiltonianQuantumMap

open Set MeasureTheory Matrix
open scoped Matrix.L2OpNorm
namespace PRA

/- A fixed-time affine pulse specification.  Coefficients may jump at the
   prescribed cuts; their open-piece values admit continuous extensions.
   No evolution, parameter derivative, or derivative budget is a field. -/
structure FixedHamiltonianPulse (n E : Type*) [Fintype n] [DecidableEq n]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  partition : FixedTimePartition
  reference : ℝ → QuantumOperator n
  directions : ℝ → E →L[ℝ] Matrix n n ℂ
  reference_pieces : PiecewiseOnPartition partition reference
  direction_pieces : PiecewiseOnPartition partition directions

namespace FixedHamiltonianPulse
variable {n E : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup E] [NormedSpace ℝ E] (p : FixedHamiltonianPulse n E)

noncomputable def generator (x : E) (s : ℝ) : QuantumOperator n :=
  p.reference s + hamiltonianFamilyGenerator p.directions s x

theorem directions_integrable : Integrable p.directions (evolutionTimeMeasure p.partition.duration) :=
  piecewise_on_partition_integrable (F := E →L[ℝ] Matrix n n ℂ) p.partition p.directions p.direction_pieces

theorem generator_integrable (x : E) :
    Integrable (p.generator x) (evolutionTimeMeasure p.partition.duration) :=
  (piecewise_on_partition_integrable _ _ p.reference_pieces).add
    ((hamiltonian_family_generator_integrable _ p.directions p.directions_integrable).apply_continuousLinearMap x)

theorem generator_continuousAt (x : E) (j : ℕ) (hj : j < p.partition.steps)
    (s : ℝ) (hs : s ∈ Ioo (p.partition.cut j) (p.partition.cut (j + 1))) :
    ContinuousAt (p.generator x) s := by
  have hR := piecewise_on_partition_continuousAt _ _ p.reference_pieces j hj s hs
  have hH := piecewise_on_partition_continuousAt _ _ p.direction_pieces j hj s hs
  exact hR.add (hamiltonianQuantumMap.continuous.continuousAt.comp
    ((ContinuousLinearMap.apply ℝ (Matrix n n ℂ) x).continuous.continuousAt.comp hH))

theorem generator_affine_increment (x h : E) (s : ℝ) :
    p.generator (x + h) s = p.generator x s + hamiltonianFamilyGenerator p.directions s h := by
  simp only [generator, map_add, add_assoc]

noncomputable def path (x : E) : C(EvolutionTime p.partition.duration, QuantumOperator n) :=
  volterraEvolutionPath p.partition.duration p.partition.nonneg (p.generator x) (p.generator_integrable x)

noncomputable def propagator (x : E) :
    C(EvolutionTime p.partition.duration × EvolutionTime p.partition.duration, QuantumOperator n) :=
  constructedPropagator p.partition.duration p.partition.nonneg (p.generator x) (p.generator_integrable x)

theorem path_initial (x : E) :
    p.path x (Set.projIcc 0 p.partition.duration p.partition.nonneg 0) = 1 :=
  volterra_evolution_initial _ _ _ _ ContinuousLinearMap.norm_id_le
    p.partition.cut p.partition.steps p.partition.monotone p.partition.first p.partition.last
    (p.generator_continuousAt x)

theorem path_piecewise_time_derivative (x : E) (j : ℕ) (hj : j < p.partition.steps)
    (s : ℝ) (hs : s ∈ Ioo (p.partition.cut j) (p.partition.cut (j + 1))) :
    HasDerivAt (fun r => p.path x (Set.projIcc 0 p.partition.duration p.partition.nonneg r))
      (p.generator x s * p.path x (Set.projIcc 0 p.partition.duration p.partition.nonneg s)) s :=
  volterra_evolution_piecewise_time_derivative _ _ _ _ ContinuousLinearMap.norm_id_le
    p.partition.cut p.partition.steps p.partition.monotone p.partition.first p.partition.last
    (p.generator_continuousAt x) j hj s hs

theorem propagator_reference (x : E) (t : EvolutionTime p.partition.duration) :
    p.propagator x (t, Set.projIcc 0 p.partition.duration p.partition.nonneg 0) = p.path x t :=
  constructed_propagator_reference _ _ _ _ ContinuousLinearMap.norm_id_le
    p.partition.cut p.partition.steps p.partition.monotone p.partition.first p.partition.last
    (p.generator_continuousAt x) t

theorem propagator_diagonal (x : E) (t : EvolutionTime p.partition.duration) :
    p.propagator x (t, t) = 1 :=
  constructed_propagator_diagonal _ _ _ _ ContinuousLinearMap.norm_id_le
    p.partition.cut p.partition.steps p.partition.monotone p.partition.first p.partition.last
    (p.generator_continuousAt x) continuous_endomorphism_one_sided_inverse t

theorem propagator_backward_derivative (x : E) (t : EvolutionTime p.partition.duration)
    (j : ℕ) (hj : j < p.partition.steps) (s : ℝ)
    (hs : s ∈ Ioo (clippedTimeGrid p.partition.cut t j) (clippedTimeGrid p.partition.cut t (j + 1))) :
    HasDerivAt (fun r => p.propagator x (t, Set.projIcc 0 p.partition.duration p.partition.nonneg r))
      (-p.propagator x (t, Set.projIcc 0 p.partition.duration p.partition.nonneg s) * p.generator x s) s :=
  constructed_propagator_backward_derivative _ _ _ _ ContinuousLinearMap.norm_id_le
    p.partition.cut p.partition.steps p.partition.monotone p.partition.first p.partition.last
    (p.generator_continuousAt x) t j hj s hs

end FixedHamiltonianPulse
end PRA
