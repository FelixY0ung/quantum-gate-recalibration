import PRA.AffineEvolutionSeries

open Set Filter
open scoped Topology NNReal ENNReal
namespace PRA
section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem affine_resolvent_hasFPowerSeries (K : E →L[ℝ] (F →L[ℝ] F)) (y0 : F) :
    HasFPowerSeriesOnBall (fun h => Ring.inverse (1 - K h) y0) (affineEvolutionSeries K y0)
      0 (affineEvolutionRadius K) := by
  refine ⟨affine_evolution_series_radius K y0, affine_evolution_radius_positive K, ?_⟩
  intro h hh
  have hnorm : ‖h‖ < (affineEvolutionRadius K : ℝ) := by
    rw [EMetric.mem_ball, edist_dist, dist_zero_right] at hh
    exact (ENNReal.ofReal_lt_coe_iff (norm_nonneg h)).mp hh
  have hkr : ‖K‖ * (affineEvolutionRadius K : ℝ) < 1 := by
    change ‖K‖ * (1 / (‖K‖ + 1)) < 1
    rw [mul_one_div]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hn : ‖K h‖ < 1 :=
    ((K.le_opNorm h).trans (mul_le_mul_of_nonneg_left hnorm.le (norm_nonneg K))).trans_lt hkr
  have hs := (ContinuousLinearMap.apply ℝ F y0).hasSum (hasSum_geom_series_inverse (K h) hn)
  simpa only [affine_evolution_series_apply, List.ofFn_const, List.prod_replicate, zero_add] using hs

theorem affine_fixed_point_hasFPowerSeriesAt (K : E →L[ℝ] (F →L[ℝ] F)) (y0 : F) (y : E → F)
    (hfix : ∀ᶠ h in 𝓝 (0 : E), y h = y0 + K h (y h)) :
    HasFPowerSeriesAt y (affineEvolutionSeries K y0) 0 := by
  have hr : HasFPowerSeriesAt (fun h => Ring.inverse (1 - K h) y0) (affineEvolutionSeries K y0) 0 :=
    ⟨affineEvolutionRadius K, affine_resolvent_hasFPowerSeries K y0⟩
  apply hr.congr
  have hc : ContinuousAt (fun h : E => ‖K h‖) 0 := by fun_prop
  have hn : ∀ᶠ h in 𝓝 (0 : E), ‖K h‖ < 1 := hc.eventually (isOpen_Iio.mem_nhds (by simp))
  filter_upwards [hfix, hn] with h hh hnorm
  exact (affine_fixed_point_resolvent K y0 y h hnorm hh).symm

theorem affine_fixed_point_iteratedFDeriv (K : E →L[ℝ] (F →L[ℝ] F)) (y0 : F) (y : E → F)
    (hfix : ∀ᶠ h in 𝓝 (0 : E), y h = y0 + K h (y h))
    (n : ℕ) (v : Fin n → E) :
    iteratedFDeriv ℝ n y 0 v =
      ∑ sigma : Equiv.Perm (Fin n), (List.ofFn (fun i => K (v (sigma i)))).prod y0 := by
  obtain ⟨r, hr⟩ := affine_fixed_point_hasFPowerSeriesAt K y0 y hfix
  have hh := hr.iteratedFDeriv_eq_sum_of_completeSpace v
  simpa only [affine_evolution_series_apply] using hh

end
end PRA
