import PRA.FixedHamiltonianPulse
import PRA.ConstructedEvolutionUniqueness

open Set MeasureTheory Matrix
open scoped Matrix.L2OpNorm
namespace PRA
namespace FixedHamiltonianPulse
variable {n E : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup E] [NormedSpace ℝ E] (p : FixedHamiltonianPulse n E)

theorem path_unique (x : E)
    (f : C(EvolutionTime p.partition.duration, QuantumOperator n))
    (hf0 : f (Set.projIcc 0 p.partition.duration p.partition.nonneg 0) = 1)
    (hdf : ∀ j < p.partition.steps, ∀ s ∈ Ioo (p.partition.cut j) (p.partition.cut (j + 1)),
      HasDerivAt (fun r => f (Set.projIcc 0 p.partition.duration p.partition.nonneg r))
        (p.generator x s * f (Set.projIcc 0 p.partition.duration p.partition.nonneg s)) s) :
    f = p.path x :=
  constructed_evolution_unique _ _ _ _ ContinuousLinearMap.norm_id_le
    p.partition.cut p.partition.steps p.partition.monotone p.partition.first p.partition.last
    (p.generator_continuousAt x) continuous_endomorphism_one_sided_inverse f hf0 hdf

end FixedHamiltonianPulse
end PRA
