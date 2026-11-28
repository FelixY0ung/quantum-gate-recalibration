import PRA.HamiltonianBudgetRegularity

open Matrix MeasureTheory
open scoped Matrix.L2OpNorm
namespace PRA

theorem hamiltonian_diamond_norm_integrable {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] (mu : Measure Ω) (H : Ω → Matrix n n ℂ)
    (hH : Integrable H mu) :
    Integrable (fun s => allFiniteDiamondNorm (hamiltonianDirection (H s))) mu := by
  have hm := (hamiltonian_diamond_norm_lipschitz (n := n)).continuous.comp_aestronglyMeasurable
    hH.aestronglyMeasurable
  apply (hH.norm.const_mul 2).mono' hm
  apply Filter.Eventually.of_forall
  intro s
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg (all_finite_diamond_norm_nonneg _ (hamiltonian_diamond_bounded (H s)))] using
    hamiltonian_diamond_norm_bound (H s)

theorem hamiltonian_diamond_norm_continuousAt {X n : Type*} [TopologicalSpace X]
    [Fintype n] [DecidableEq n] (H : X → Matrix n n ℂ) (x : X) (hH : ContinuousAt H x) :
    ContinuousAt (fun s => allFiniteDiamondNorm (hamiltonianDirection (H s))) x :=
  (hamiltonian_diamond_norm_lipschitz (n := n)).continuous.continuousAt.comp hH

end PRA
