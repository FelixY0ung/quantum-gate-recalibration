import PRA.VolterraTimeDerivative

open Set MeasureTheory
namespace PRA
section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (T : ℝ) (hT : 0 ≤ T)

noncomputable def backwardVolterraCoefficient (b : ℝ → A) : ℝ → Aᵐᵒᵖ :=
  fun s => -MulOpposite.op (b s)

omit [CompleteSpace A] in
theorem backward_volterra_coefficient_integrable
    (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) :
    Integrable (backwardVolterraCoefficient b) (evolutionTimeMeasure T) := by
  exact ((MulOpposite.opContinuousLinearEquiv (M := A) ℝ).toContinuousLinearMap.integrable_comp hb).neg

omit [CompleteSpace A] in
theorem backward_volterra_coefficient_continuousAt
    (b : ℝ → A) (s : ℝ) (hb : ContinuousAt b s) :
    ContinuousAt (backwardVolterraCoefficient b) s := by
  exact ((MulOpposite.opContinuousLinearEquiv ℝ).continuous.continuousAt.comp hb).neg

noncomputable def backwardVolterraPath (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) :
    C(EvolutionTime T, A) :=
  { toFun := fun t => MulOpposite.unop (volterraEvolutionPath T hT
      (backwardVolterraCoefficient b) (backward_volterra_coefficient_integrable T b hb) t)
    continuous_toFun := (MulOpposite.opContinuousLinearEquiv ℝ).symm.continuous.comp
      (volterraEvolutionPath T hT (backwardVolterraCoefficient b)
        (backward_volterra_coefficient_integrable T b hb)).continuous }

theorem backward_volterra_initial
    (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) (hone : ‖(1 : A)‖ ≤ 1)
    (grid : ℕ → ℝ) (N : ℕ) (hgrid : Monotone grid) (hfirst : grid 0 = 0) (hlast : grid N = T)
    (hc : ∀ j < N, ∀ s ∈ Ioo (grid j) (grid (j + 1)), ContinuousAt b s) :
    backwardVolterraPath T hT b hb (Set.projIcc 0 T hT 0) = 1 := by
  have hh := volterra_evolution_initial T hT (backwardVolterraCoefficient b)
    (backward_volterra_coefficient_integrable T b hb) hone grid N hgrid hfirst hlast
    (fun j hj s hs => backward_volterra_coefficient_continuousAt b s (hc j hj s hs))
  exact congrArg MulOpposite.unop hh

theorem backward_volterra_piecewise_time_derivative
    (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) (hone : ‖(1 : A)‖ ≤ 1)
    (grid : ℕ → ℝ) (N : ℕ) (hgrid : Monotone grid) (hfirst : grid 0 = 0) (hlast : grid N = T)
    (hc : ∀ j < N, ∀ s ∈ Ioo (grid j) (grid (j + 1)), ContinuousAt b s)
    (j : ℕ) (hj : j < N) (s : ℝ) (hs : s ∈ Ioo (grid j) (grid (j + 1))) :
    HasDerivAt (fun r => backwardVolterraPath T hT b hb (Set.projIcc 0 T hT r))
      (-backwardVolterraPath T hT b hb (Set.projIcc 0 T hT s) * b s) s := by
  have hd := volterra_evolution_piecewise_time_derivative T hT (backwardVolterraCoefficient b)
    (backward_volterra_coefficient_integrable T b hb) hone grid N hgrid hfirst hlast
    (fun j hj s hs => backward_volterra_coefficient_continuousAt b s (hc j hj s hs)) j hj s hs
  have he := (MulOpposite.opContinuousLinearEquiv ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hd
  simpa only [ContinuousLinearEquiv.coe_coe, MulOpposite.opContinuousLinearEquiv_symm_apply,
    ContinuousLinearMap.coe_comp', Function.comp_apply, backwardVolterraCoefficient,
    MulOpposite.unop_mul, MulOpposite.unop_neg, MulOpposite.unop_op, mul_neg, neg_mul,
    backwardVolterraPath, ContinuousMap.coe_mk] using he

end
end PRA
