import PRA.ConstructedPropagator

open Set MeasureTheory
namespace PRA
section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (T : ℝ) (hT : 0 ≤ T)

theorem constructed_evolution_unique
    (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) (hone : ‖(1 : A)‖ ≤ 1)
    (grid : ℕ → ℝ) (N : ℕ) (hgrid : Monotone grid) (hfirst : grid 0 = 0) (hlast : grid N = T)
    (hc : ∀ j < N, ∀ s ∈ Ioo (grid j) (grid (j + 1)), ContinuousAt b s)
    (hfinite : ∀ F G : A, G * F = 1 → F * G = 1)
    (f : C(EvolutionTime T, A)) (hf0 : f (Set.projIcc 0 T hT 0) = 1)
    (hdf : ∀ j < N, ∀ s ∈ Ioo (grid j) (grid (j + 1)),
      HasDerivAt (fun r => f (Set.projIcc 0 T hT r))
        (b s * f (Set.projIcc 0 T hT s)) s) :
    f = volterraEvolutionPath T hT b hb := by
  ext t
  let V := backwardVolterraPath T hT b hb
  have hVc : Continuous (fun r : ℝ => V (Set.projIcc 0 T hT r)) := V.continuous.comp continuous_projIcc
  have hfc : Continuous (fun r : ℝ => f (Set.projIcc 0 T hT r)) := f.continuous.comp continuous_projIcc
  have hg := clipped_time_grid_inputs grid N T t hgrid hfirst hlast t.property
  have he := piecewise_duhamel_identity
    (fun r => V (Set.projIcc 0 T hT r)) (fun r => f (Set.projIcc 0 T hT r)) b b
    (clippedTimeGrid grid t) N hg.2.2.1 (fun _ _ => hVc.continuousOn) (fun _ _ => hfc.continuousOn)
    (fun j hj s hs => backward_volterra_piecewise_time_derivative T hT b hb hone
      grid N hgrid hfirst hlast hc j hj s (clipped_piece_subset _ _ _ hs))
    (fun j hj s hs => hdf j hj s (clipped_piece_subset _ _ _ hs))
    (fun _ _ => by simpa only [sub_self, mul_zero, zero_mul] using
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : A)) volume _ _))
  have hV0 := backward_volterra_initial T hT b hb hone grid N hgrid hfirst hlast hc
  simp only [hg.1, hg.2.1, Set.projIcc_val, sub_self, mul_zero, zero_mul,
    intervalIntegral.integral_zero, V, hV0, hf0, one_mul] at he
  have hVf := sub_eq_zero.mp he
  have hFV := hfinite _ _ (backward_forward_volterra_identity T hT b hb hone
    grid N hgrid hfirst hlast hc t)
  calc
    f t = (1 : A) * f t := (one_mul _).symm
    _ = (volterraEvolutionPath T hT b hb t * backwardVolterraPath T hT b hb t) * f t := by rw [hFV]
    _ = volterraEvolutionPath T hT b hb t := by rw [mul_assoc, hVf, mul_one]

end
end PRA
