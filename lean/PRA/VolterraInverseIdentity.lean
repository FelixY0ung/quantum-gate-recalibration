import PRA.BackwardVolterraEvolution

open Set MeasureTheory
namespace PRA
section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (T : ℝ) (hT : 0 ≤ T)

theorem backward_forward_volterra_identity
    (b : ℝ → A) (hb : Integrable b (evolutionTimeMeasure T)) (hone : ‖(1 : A)‖ ≤ 1)
    (grid : ℕ → ℝ) (N : ℕ) (hgrid : Monotone grid) (hfirst : grid 0 = 0) (hlast : grid N = T)
    (hc : ∀ j < N, ∀ s ∈ Ioo (grid j) (grid (j + 1)), ContinuousAt b s)
    (t : EvolutionTime T) :
    backwardVolterraPath T hT b hb t * volterraEvolutionPath T hT b hb t = 1 := by
  let F := volterraEvolutionPath T hT b hb
  let V := backwardVolterraPath T hT b hb
  have hFc : Continuous (fun r : ℝ => F (Set.projIcc 0 T hT r)) :=
    F.continuous.comp continuous_projIcc
  have hVc : Continuous (fun r : ℝ => V (Set.projIcc 0 T hT r)) :=
    V.continuous.comp continuous_projIcc
  have hg := clipped_time_grid_inputs grid N T t hgrid hfirst hlast t.property
  have he := piecewise_duhamel_identity
    (fun r => V (Set.projIcc 0 T hT r)) (fun r => F (Set.projIcc 0 T hT r)) b b
    (clippedTimeGrid grid t) N hg.2.2.1
    (fun _ _ => hVc.continuousOn) (fun _ _ => hFc.continuousOn)
    (fun j hj s hs => backward_volterra_piecewise_time_derivative T hT b hb hone
      grid N hgrid hfirst hlast hc j hj s (clipped_piece_subset _ _ _ hs))
    (fun j hj s hs => volterra_evolution_piecewise_time_derivative T hT b hb hone
      grid N hgrid hfirst hlast hc j hj s (clipped_piece_subset _ _ _ hs))
    (fun _ _ => by simpa only [sub_self, mul_zero, zero_mul] using
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : A)) volume _ _))
  have hV0 := backward_volterra_initial T hT b hb hone grid N hgrid hfirst hlast hc
  have hF0 := volterra_evolution_initial T hT b hb hone grid N hgrid hfirst hlast hc
  simp only [hg.1, hg.2.1, Set.projIcc_val, sub_self, mul_zero, zero_mul,
    intervalIntegral.integral_zero, V, F, hV0, hF0, one_mul] at he
  exact sub_eq_zero.mp he

end

theorem continuous_endomorphism_one_sided_inverse
    {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [FiniteDimensional 𝕜 V] (F G : V →L[𝕜] V) (hGF : G * F = 1) : F * G = 1 := by
  have hh : G.toLinearMap * F.toLinearMap = 1 := congrArg ContinuousLinearMap.toLinearMap hGF
  have hi := LinearMap.mul_eq_one_comm.mp hh
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun p : V →ₗ[𝕜] V => p v) hi

end PRA
