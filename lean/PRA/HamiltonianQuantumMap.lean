import PRA.AmplifiedTraceMap
import PRA.HamiltonianBudgetIntegrability
import PRA.VolterraKernel

open Matrix Set MeasureTheory
open scoped Matrix.L2OpNorm
namespace PRA

noncomputable def hamiltonianQuantumLinearMap {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix n n ℂ →ₗ[ℝ] QuantumOperator n where
  toFun H := (hamiltonianDirection H).toContinuousLinearMap
  map_add' H G := by
    apply ContinuousLinearMap.ext
    intro X
    exact congrArg (fun L => L X) (hamiltonian_direction_add H G)
  map_smul' c H := by
    apply ContinuousLinearMap.ext
    intro X
    exact congrArg (fun L => L X) (hamiltonian_direction_real_smul H c)

noncomputable def hamiltonianQuantumMap {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix n n ℂ →L[ℝ] QuantumOperator n :=
  { toLinearMap := hamiltonianQuantumLinearMap
    cont := by
      exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := Matrix n n ℂ)
        (F' := QuantumOperator n) hamiltonianQuantumLinearMap }

noncomputable def hamiltonianFamilyGenerator {n E : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : ℝ → E →L[ℝ] Matrix n n ℂ) : ℝ → E →L[ℝ] QuantumOperator n :=
  fun s => hamiltonianQuantumMap.comp (H s)

theorem hamiltonian_family_generator_integrable {n E : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (H : ℝ → E →L[ℝ] Matrix n n ℂ) (hH : Integrable H (evolutionTimeMeasure T)) :
    Integrable (hamiltonianFamilyGenerator H) (evolutionTimeMeasure T) :=
  (ContinuousLinearMap.compL ℝ E (Matrix n n ℂ) (QuantumOperator n) hamiltonianQuantumMap).integrable_comp hH

theorem hamiltonian_family_generator_bounded {n E : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : ℝ → E →L[ℝ] Matrix n n ℂ) (h : E) (s : ℝ) :
    DiamondBounded (hamiltonianFamilyGenerator H s h).toLinearMap :=
  hamiltonian_diamond_bounded (H s h)

theorem hamiltonian_family_budget_integrable {n E : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (hT : 0 ≤ T) (H : ℝ → E →L[ℝ] Matrix n n ℂ)
    (hH : Integrable H (evolutionTimeMeasure T)) (h : E) :
    IntervalIntegrable (fun s => allFiniteDiamondNorm (hamiltonianFamilyGenerator H s h).toLinearMap)
      volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact hamiltonian_diamond_norm_integrable (evolutionTimeMeasure T) (fun s => H s h)
    (hH.apply_continuousLinearMap h)

theorem hamiltonian_family_budget_continuousAt {n E : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : ℝ → E →L[ℝ] Matrix n n ℂ) (h : E) (s : ℝ)
    (hc : ContinuousAt (fun r => H r h) s) :
    ContinuousAt (fun r => allFiniteDiamondNorm (hamiltonianFamilyGenerator H r h).toLinearMap) s :=
  hamiltonian_diamond_norm_continuousAt (fun r => H r h) s hc

end PRA
