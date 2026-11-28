import PRA.ObservationBound

open Set
namespace PRA

section Coefficients
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev QuadraticCoefficients (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)

/- Hessians are represented by their continuous bilinear forms. In finite
   real coordinates this evaluates bᵀu + uᵀGu/2. Symmetry is not needed by
   weak duality itself. -/
noncomputable def quadraticEval (u : E) : QuadraticCoefficients E →ₗ[ℝ] ℝ where
  toFun C := C.1 u+(C.2 u u)/2
  map_add' C D := by simp; ring
  map_smul' r C := by simp; ring

theorem quadratic_adjustment {ι : Type*} [Fintype ι]
    (C : QuadraticCoefficients E) (Cobs : ι → QuadraticCoefficients E)
    (lam : ι → ℝ) (u : E) :
    quadraticEval u (C-∑ i, lam i • Cobs i) =
      quadraticEval u C-∑ i, lam i*quadraticEval u (Cobs i) := by
  simp

theorem quadraticEval_continuous (C : QuadraticCoefficients E) :
    Continuous (fun u : E => quadraticEval u C) := by
  unfold quadraticEval
  dsimp
  fun_prop

end Coefficients

section Pullback
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/- In real matrix coordinates these two components are Sᵀb and SᵀGS. -/
noncomputable def pullbackQuadratic (S : E →L[ℝ] F) (C : QuadraticCoefficients F) :
    QuadraticCoefficients E := ⟨C.1.comp S, C.2.bilinearComp S S⟩

theorem quadratic_pullback_evaluation (S : E →L[ℝ] F) (C : QuadraticCoefficients F) (u : E) :
    quadraticEval u (pullbackQuadratic S C) = quadraticEval (S u) C := rfl

end Pullback

section Main
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

theorem quadratic_support_bounded
    (S : E →L[ℝ] F) (C : QuadraticCoefficients F) :
    BddAbove ((fun u => quadraticEval (S u) C) '' Metric.closedBall (0 : E) 1) := by
  exact ((isCompact_closedBall (0 : E) 1).image
    ((quadraticEval_continuous C).comp S.continuous)).bddAbove

theorem quadratic_support_attained
    (S : E →L[ℝ] F) (C : QuadraticCoefficients F) :
    ∃ u ∈ Metric.closedBall (0 : E) 1,
      functionSupport (Metric.closedBall (0 : E) 1) (fun v => quadraticEval (S v) C) =
        quadraticEval (S u) C := by
  obtain ⟨u, hu, hmax⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    (show (Metric.closedBall (0 : E) 1).Nonempty from ⟨0, by simp⟩)
    (((quadraticEval_continuous C).comp S.continuous).continuousOn)
  refine ⟨u, hu, le_antisymm ?_ ?_⟩
  · exact csSup_le ⟨_, u, hu, rfl⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hmax hv)
  · exact le_functionSupport (quadratic_support_bounded S C) hu

/- The model remainder hypotheses below are exactly the declared expansions
   and remainder budgets used by the observation-bound proposition, stated
   as errors rather than taking the desired loss bound as an assumption. -/
theorem observation_constrained_quadratic_bound
    (S : E →L[ℝ] F) (xe : F) (loss : F → ℝ) (p : ι → F → ℝ)
    (C : QuadraticCoefficients F) (Cobs : ι → QuadraticCoefficients F)
    (p0 lo hi rho : ι → ℝ) (delta rhoF : ℝ) (lam : ι → ℝ)
    (u : E) (hu : ‖u‖ ≤ 1)
    (hF : |loss (xe+S u)-delta-quadraticEval (S u) C| ≤ rhoF)
    (hp : ∀ i, |p i (xe+S u)-p0 i-quadraticEval (S u) (Cobs i)| ≤ rho i)
    (hlo : ∀ i, lo i ≤ p i (xe+S u))
    (hhi : ∀ i, p i (xe+S u) ≤ hi i) :
    loss (xe+S u) ≤
      delta+boxSupport (fun i => (lo i+hi i)/2-p0 i)
        (fun i => (hi i-lo i)/2+rho i) lam+rhoF+
      functionSupport (Metric.closedBall (0 : E) 1)
        (fun v => quadraticEval (S v) (C-∑ i, lam i • Cobs i)) := by
  let q := fun v : E => quadraticEval (S v) C
  let t := fun v : E => fun i => quadraticEval (S v) (Cobs i)
  let r := fun v : E => loss (xe+S v)-delta-q v
  have hobs : ∀ i, |t u i-((lo i+hi i)/2-p0 i)| ≤ (hi i-lo i)/2+rho i := by
    intro i
    apply expanded_interval_midrad (p i (xe+S u)) (p0 i) (t u i)
      (p i (xe+S u)-p0 i-t u i) (lo i) (hi i) (rho i)
    · ring
    · exact hlo i
    · exact hhi i
    · exact hp i
  have hbounded : BddAbove ((fun v => q v-∑ i, lam i*t v i) '' Metric.closedBall (0 : E) 1) := by
    have heq : (fun v => q v-∑ i, lam i*t v i) =
        fun v => quadraticEval (S v) (C-∑ i, lam i • Cobs i) := by
      funext v
      exact (quadratic_adjustment C Cobs lam (S v)).symm
    rw [heq]
    exact quadratic_support_bounded S _
  have h := observation_bound_pointwise (Metric.closedBall (0 : E) 1)
    (fun v => loss (xe+S v)) q r t (fun i => (lo i+hi i)/2-p0 i)
    (fun i => (hi i-lo i)/2+rho i) lam delta rhoF u
    (by simpa using hu) (by dsimp [r]; ring) hF hobs hbounded
  have heq : (fun v => q v-∑ i, lam i*t v i) =
      fun v => quadraticEval (S v) (C-∑ i, lam i • Cobs i) := by
    funext v
    exact (quadratic_adjustment C Cobs lam (S v)).symm
  rwa [heq] at h

/- Using the extended-real supremum also covers an empty confidence set.
   The algorithm holds on that case; the bound itself remains valid. -/
theorem observation_constrained_quadratic_sup
    (S : E →L[ℝ] F) (xe : F) (loss : F → ℝ) (p : ι → F → ℝ)
    (C : QuadraticCoefficients F) (Cobs : ι → QuadraticCoefficients F)
    (p0 lo hi rho : ι → ℝ) (delta rhoF : ℝ) (lam : ι → ℝ) (K : Set F)
    (houter : ∀ x ∈ K, ∃ u : E, ‖u‖ ≤ 1 ∧ x = xe+S u)
    (hF : ∀ u : E, ‖u‖ ≤ 1 → |loss (xe+S u)-delta-quadraticEval (S u) C| ≤ rhoF)
    (hp : ∀ u : E, ‖u‖ ≤ 1 → ∀ i,
      |p i (xe+S u)-p0 i-quadraticEval (S u) (Cobs i)| ≤ rho i)
    (hlo : ∀ x ∈ K, ∀ i, lo i ≤ p i x)
    (hhi : ∀ x ∈ K, ∀ i, p i x ≤ hi i) :
    sSup ((fun x => (loss x : EReal)) '' K) ≤
      ((delta+boxSupport (fun i => (lo i+hi i)/2-p0 i)
        (fun i => (hi i-lo i)/2+rho i) lam+rhoF+
      functionSupport (Metric.closedBall (0 : E) 1)
        (fun v => quadraticEval (S v) (C-∑ i, lam i • Cobs i))) : EReal) := by
  apply sSup_le
  rintro z ⟨x, hx, rfl⟩
  obtain ⟨u, hu, rfl⟩ := houter x hx
  have h := observation_constrained_quadratic_bound S xe loss p C Cobs p0 lo hi rho delta rhoF lam
    u hu (hF u hu) (hp u hu) (hlo _ hx) (hhi _ hx)
  exact EReal.coe_le_coe_iff.mpr h

end Main
end PRA
