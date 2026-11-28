import PRA.AffineFixedPointAnalytic

open Set Filter
open scoped Topology NNReal ENNReal
namespace PRA
section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def affineEvolutionSeries (K : E →L[ℝ] (F →L[ℝ] F)) (y0 : F) :
    FormalMultilinearSeries ℝ E F :=
  (ContinuousLinearMap.apply ℝ F y0).compFormalMultilinearSeries
    ((formalMultilinearSeries_geometric ℝ (F →L[ℝ] F)).compContinuousLinearMap K)

theorem affine_evolution_series_apply (K : E →L[ℝ] (F →L[ℝ] F)) (y0 : F)
    (n : ℕ) (v : Fin n → E) :
    affineEvolutionSeries K y0 n v = (List.ofFn (fun i => K (v i))).prod y0 := rfl

noncomputable def affineEvolutionRadius (K : E →L[ℝ] (F →L[ℝ] F)) : ℝ≥0 :=
  ⟨1 / (‖K‖ + 1), by positivity⟩

theorem affine_evolution_series_norm_bound (K : E →L[ℝ] (F →L[ℝ] F)) (y0 : F) (n : ℕ) :
    ‖affineEvolutionSeries K y0 n‖ ≤
      (‖ContinuousLinearMap.apply ℝ F y0‖ * max 1 ‖(1 : F →L[ℝ] F)‖) * ‖K‖ ^ n := by
  have h1 := (ContinuousLinearMap.apply ℝ F y0).norm_compContinuousMultilinearMap_le
    ((formalMultilinearSeries_geometric ℝ (F →L[ℝ] F) n).compContinuousLinearMap (fun _ => K))
  have h2 := (formalMultilinearSeries_geometric ℝ (F →L[ℝ] F) n).norm_compContinuousLinearMap_le
    (fun _ => K)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
  have h3 := formalMultilinearSeries_geometric_apply_norm_le ℝ (F →L[ℝ] F) n
  calc
    _ ≤ ‖ContinuousLinearMap.apply ℝ F y0‖ *
      ‖(formalMultilinearSeries_geometric ℝ (F →L[ℝ] F) n).compContinuousLinearMap (fun _ => K)‖ := h1
    _ ≤ ‖ContinuousLinearMap.apply ℝ F y0‖ *
      (‖formalMultilinearSeries_geometric ℝ (F →L[ℝ] F) n‖ * ‖K‖ ^ n) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg (ContinuousLinearMap.apply ℝ F y0))
    _ ≤ ‖ContinuousLinearMap.apply ℝ F y0‖ * (max 1 ‖(1 : F →L[ℝ] F)‖ * ‖K‖ ^ n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (pow_nonneg (norm_nonneg K) n))
        (norm_nonneg (ContinuousLinearMap.apply ℝ F y0))
    _ = _ := by ring

theorem affine_evolution_radius_positive (K : E →L[ℝ] (F →L[ℝ] F)) :
    0 < (affineEvolutionRadius K : ℝ≥0∞) := by
  apply ENNReal.coe_pos.mpr
  change 0 < (1 / (‖K‖ + 1) : ℝ)
  exact one_div_pos.mpr (by positivity)

theorem affine_evolution_series_radius (K : E →L[ℝ] (F →L[ℝ] F)) (y0 : F) :
    (affineEvolutionRadius K : ℝ≥0∞) ≤ (affineEvolutionSeries K y0).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _
    (‖ContinuousLinearMap.apply ℝ F y0‖ * max 1 ‖(1 : F →L[ℝ] F)‖)
  intro n
  have hr : 0 ≤ (affineEvolutionRadius K : ℝ) := (affineEvolutionRadius K).coe_nonneg
  have hq : ‖K‖ * (affineEvolutionRadius K : ℝ) ≤ 1 := by
    change ‖K‖ * (1 / (‖K‖ + 1)) ≤ 1
    rw [mul_one_div]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hq0 : 0 ≤ ‖K‖ * (affineEvolutionRadius K : ℝ) := mul_nonneg (norm_nonneg K) hr
  have hpow : (‖K‖ * (affineEvolutionRadius K : ℝ)) ^ n ≤ 1 := pow_le_one₀ hq0 hq
  have hC : 0 ≤ ‖ContinuousLinearMap.apply ℝ F y0‖ * max 1 ‖(1 : F →L[ℝ] F)‖ :=
    mul_nonneg (norm_nonneg (ContinuousLinearMap.apply ℝ F y0))
      (le_trans zero_le_one (le_max_left _ _))
  calc
    _ ≤ ((‖ContinuousLinearMap.apply ℝ F y0‖ * max 1 ‖(1 : F →L[ℝ] F)‖) * ‖K‖ ^ n) *
      (affineEvolutionRadius K : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (affine_evolution_series_norm_bound K y0 n) (pow_nonneg hr n)
    _ = (‖ContinuousLinearMap.apply ℝ F y0‖ * max 1 ‖(1 : F →L[ℝ] F)‖) *
      (‖K‖ * (affineEvolutionRadius K : ℝ)) ^ n := by ring
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hC

end
end PRA
