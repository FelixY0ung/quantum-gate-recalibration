import PRA.IdentityVolterraBudget

open Set MeasureTheory Filter
namespace PRA
section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  (T : ℝ) (hT : 0 ≤ T)

noncomputable def identityVolterraOperator (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) :
    C(EvolutionTime T, A) →L[ℝ] C(EvolutionTime T, A) :=
  volterraOperator T hT (identityVolterraKernel T) b hb

theorem scalar_one_volterra_operator (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) :
    volterraOperator T hT (identityVolterraKernel T) (fun s => scalarVolterraGenerator b s 1)
      ((scalar_volterra_generator_integrable T b hb).apply_continuousLinearMap 1) =
      identityVolterraOperator T hT b hb := by
  apply ContinuousLinearMap.ext
  intro f
  ext t
  change volterraRaw T hT (identityVolterraKernel T) (fun s => scalarVolterraGenerator b s 1) f t =
    volterraRaw T hT (identityVolterraKernel T) b f t
  simp only [volterraRaw, volterraKernel, scalar_volterra_generator_apply, one_smul]

theorem identity_volterra_power_path (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T))
    (q : ℕ) :
    (identityVolterraOperator T hT b hb ^ q) (identityVolterraInitial T) =
      orderedVolterraPath T hT (identityVolterraKernel T) (scalarVolterraGenerator b)
        (scalar_volterra_generator_integrable T b hb) (identityVolterraInitial T)
          (List.replicate q (1 : ℝ)) := by
  induction q with
  | zero => rfl
  | succ q hq =>
    rw [List.replicate_succ, orderedVolterraPath, scalar_one_volterra_operator, pow_succ']
    change identityVolterraOperator T hT b hb
      ((identityVolterraOperator T hT b hb ^ q) (identityVolterraInitial T)) = _
    rw [hq]

theorem identity_volterra_power_norm_factorial
    (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) (hone : ‖(1 : A)‖ ≤ 1)
    (grid : ℕ → ℝ) (N : ℕ) (hgrid : Monotone grid) (hfirst : grid 0 = 0) (hlast : grid N = T)
    (hc : ∀ j < N, ∀ s ∈ Ioo (grid j) (grid (j + 1)), ContinuousAt b s)
    (q : ℕ) :
    ‖(identityVolterraOperator T hT b hb ^ q) (identityVolterraInitial T)‖ ≤
      cumulativeBudget (fun s => ‖b s‖) T ^ q / (q.factorial : ℝ) := by
  have hi : IntervalIntegrable (fun s => ‖b s‖) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact hb.norm
  have hn : 0 ≤ cumulativeBudget (fun s => ‖b s‖) T :=
    cumulative_budget_nonneg (fun s => ‖b s‖) T (fun s _ => norm_nonneg (b s)) T ⟨hT, le_refl _⟩
  apply ((ContinuousMap.norm_le _ (div_nonneg (pow_nonneg hn q) (Nat.cast_nonneg _)))).mpr
  intro t
  have hp := identity_volterra_ordered_factorial_budget T hT b hb hone grid N hgrid hfirst hlast hc q t
  rw [← identity_volterra_power_path] at hp
  have htn : 0 ≤ cumulativeBudget (fun s => ‖b s‖) t :=
    cumulative_budget_nonneg (fun s => ‖b s‖) T (fun s _ => norm_nonneg (b s)) t t.property
  have hmono : cumulativeBudget (fun s => ‖b s‖) t ≤ cumulativeBudget (fun s => ‖b s‖) T :=
    intervalIntegral.integral_mono_interval (le_refl (0 : ℝ)) t.property.1 t.property.2
      (Eventually.of_forall (fun s => norm_nonneg (b s))) hi
  exact hp.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ htn hmono q) (Nat.cast_nonneg _))

end
end PRA
