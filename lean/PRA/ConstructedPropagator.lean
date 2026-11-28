import PRA.VolterraInverseIdentity

open Set MeasureTheory
namespace PRA
section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (T : ℝ) (hT : 0 ≤ T)

noncomputable def constructedPropagator
    (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) :
    C(EvolutionTime T × EvolutionTime T, A) :=
  { toFun := fun ts => volterraEvolutionPath T hT b hb ts.1 * backwardVolterraPath T hT b hb ts.2
    continuous_toFun := ((volterraEvolutionPath T hT b hb).continuous.comp continuous_fst).mul
      ((backwardVolterraPath T hT b hb).continuous.comp continuous_snd) }

theorem constructed_propagator_reference
    (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) (hone : ‖(1 : A)‖ ≤ 1)
    (grid : ℕ → ℝ) (N : ℕ) (hgrid : Monotone grid) (hfirst : grid 0 = 0) (hlast : grid N = T)
    (hc : ∀ j < N, ∀ s ∈ Ioo (grid j) (grid (j + 1)), ContinuousAt b s)
    (t : EvolutionTime T) :
    constructedPropagator T hT b hb (t, Set.projIcc 0 T hT 0) =
      volterraEvolutionPath T hT b hb t := by
  change volterraEvolutionPath T hT b hb t * backwardVolterraPath T hT b hb _ = _
  rw [backward_volterra_initial T hT b hb hone grid N hgrid hfirst hlast hc, mul_one]

theorem constructed_propagator_backward_derivative
    (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) (hone : ‖(1 : A)‖ ≤ 1)
    (grid : ℕ → ℝ) (N : ℕ) (hgrid : Monotone grid) (hfirst : grid 0 = 0) (hlast : grid N = T)
    (hc : ∀ j < N, ∀ s ∈ Ioo (grid j) (grid (j + 1)), ContinuousAt b s)
    (t : EvolutionTime T) (j : ℕ) (hj : j < N) (s : ℝ)
    (hs : s ∈ Ioo (clippedTimeGrid grid t j) (clippedTimeGrid grid t (j + 1))) :
    HasDerivAt (fun r => constructedPropagator T hT b hb (t, Set.projIcc 0 T hT r))
      (-constructedPropagator T hT b hb (t, Set.projIcc 0 T hT s) * b s) s := by
  have hd := backward_volterra_piecewise_time_derivative T hT b hb hone grid N hgrid
    hfirst hlast hc j hj s (clipped_piece_subset _ _ _ hs)
  convert hd.const_mul (volterraEvolutionPath T hT b hb t) using 1
  change -(volterraEvolutionPath T hT b hb t * backwardVolterraPath T hT b hb _) * b s = _
  noncomm_ring

theorem constructed_propagator_diagonal
    (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) (hone : ‖(1 : A)‖ ≤ 1)
    (grid : ℕ → ℝ) (N : ℕ) (hgrid : Monotone grid) (hfirst : grid 0 = 0) (hlast : grid N = T)
    (hc : ∀ j < N, ∀ s ∈ Ioo (grid j) (grid (j + 1)), ContinuousAt b s)
    (hfinite : ∀ F G : A, G * F = 1 → F * G = 1)
    (t : EvolutionTime T) : constructedPropagator T hT b hb (t, t) = 1 := by
  exact hfinite _ _
    (backward_forward_volterra_identity T hT b hb hone grid N hgrid hfirst hlast hc t)

end
end PRA
