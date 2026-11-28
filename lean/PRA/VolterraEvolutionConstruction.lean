import PRA.VolterraPowerBudget

open Set MeasureTheory
namespace PRA
section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (T : ℝ) (hT : 0 ≤ T)

theorem identity_volterra_powers_summable
    (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) (hone : ‖(1 : A)‖ ≤ 1)
    (grid : ℕ → ℝ) (N : ℕ) (hgrid : Monotone grid) (hfirst : grid 0 = 0) (hlast : grid N = T)
    (hc : ∀ j < N, ∀ s ∈ Ioo (grid j) (grid (j + 1)), ContinuousAt b s) :
    Summable (fun q : ℕ => (identityVolterraOperator T hT b hb ^ q) (identityVolterraInitial T)) := by
  exact Summable.of_norm_bounded (fun q => cumulativeBudget (fun s => ‖b s‖) T ^ q / (q.factorial : ℝ))
    (Real.summable_pow_div_factorial _) (fun q =>
      identity_volterra_power_norm_factorial T hT b hb hone grid N hgrid hfirst hlast hc q)

noncomputable def volterraEvolutionPath (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) :
    C(EvolutionTime T, A) :=
  ∑' q : ℕ, (identityVolterraOperator T hT b hb ^ q) (identityVolterraInitial T)

theorem volterra_evolution_fixed_point
    (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) (hone : ‖(1 : A)‖ ≤ 1)
    (grid : ℕ → ℝ) (N : ℕ) (hgrid : Monotone grid) (hfirst : grid 0 = 0) (hlast : grid N = T)
    (hc : ∀ j < N, ∀ s ∈ Ioo (grid j) (grid (j + 1)), ContinuousAt b s) :
    volterraEvolutionPath T hT b hb = identityVolterraInitial T +
      identityVolterraOperator T hT b hb (volterraEvolutionPath T hT b hb) := by
  let K := identityVolterraOperator T hT b hb
  let f0 : C(EvolutionTime T, A) := identityVolterraInitial T
  have hs : Summable (fun q : ℕ => (K ^ q) f0) :=
    identity_volterra_powers_summable T hT b hb hone grid N hgrid hfirst hlast hc
  change (∑' q : ℕ, (K ^ q) f0) = f0 + K (∑' q : ℕ, (K ^ q) f0)
  rw [K.map_tsum hs]
  have he : (fun q : ℕ => K ((K ^ q) f0)) = (fun q : ℕ => (K ^ (q + 1)) f0) := by
    funext q
    rw [pow_succ']
    rfl
  rw [he]
  exact hs.tsum_eq_zero_add

theorem volterra_evolution_integral_equation
    (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) (hone : ‖(1 : A)‖ ≤ 1)
    (grid : ℕ → ℝ) (N : ℕ) (hgrid : Monotone grid) (hfirst : grid 0 = 0) (hlast : grid N = T)
    (hc : ∀ j < N, ∀ s ∈ Ioo (grid j) (grid (j + 1)), ContinuousAt b s)
    (t : EvolutionTime T) :
    volterraEvolutionPath T hT b hb t = 1 + ∫ s in (0 : ℝ)..(t : ℝ),
      b s * volterraEvolutionPath T hT b hb (Set.projIcc 0 T hT s) := by
  have he := congrArg (fun f : C(EvolutionTime T, A) => f t)
    (volterra_evolution_fixed_point T hT b hb hone grid N hgrid hfirst hlast hc)
  change volterraEvolutionPath T hT b hb t = 1 +
    volterraRaw T hT (identityVolterraKernel T) b (volterraEvolutionPath T hT b hb) t at he
  rw [volterra_raw_interval] at he
  simpa only [volterraKernel, identityVolterraKernel, ContinuousMap.const_apply, one_mul] using he

theorem volterra_evolution_initial
    (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) (hone : ‖(1 : A)‖ ≤ 1)
    (grid : ℕ → ℝ) (N : ℕ) (hgrid : Monotone grid) (hfirst : grid 0 = 0) (hlast : grid N = T)
    (hc : ∀ j < N, ∀ s ∈ Ioo (grid j) (grid (j + 1)), ContinuousAt b s) :
    volterraEvolutionPath T hT b hb (Set.projIcc 0 T hT 0) = 1 := by
  have he := volterra_evolution_integral_equation T hT b hb hone grid N hgrid hfirst hlast hc
    (Set.projIcc 0 T hT 0)
  have hz : ((Set.projIcc 0 T hT 0 : EvolutionTime T) : ℝ) = 0 := by
    rw [Set.projIcc_of_mem hT ⟨le_refl _, hT⟩]
  simpa only [hz, intervalIntegral.integral_same, add_zero] using he

end
end PRA
