import PRA.GaussianMoments

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace PRA

theorem gaussian_affine_projection_law {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (mu : Measure Ω) (X : Ω → ι → ℝ) (m : ι → ℝ) (P : Matrix ι ι ℝ)
    (h : GaussianProjections mu X m P) (a : ι → ℝ) (b : ℝ) :
    mu.map (fun w => b+∑ i, a i*X w i) =
      gaussianReal (b+∑ i, a i*m i)
        ⟨∑ i, ∑ j, a i*P i j*a j, h.nonnegative a⟩ := by
  have hm : AEMeasurable (fun w => ∑ i, a i*X w i) mu :=
    aemeasurable_of_map_neZero (by rw [h.law a]; infer_instance)
  calc
    mu.map (fun w => b+∑ i, a i*X w i) =
        (mu.map (fun w => ∑ i, a i*X w i)).map (fun x => b+x) :=
      (AEMeasurable.map_map_of_aemeasurable
        (measurable_const.add measurable_id).aemeasurable hm).symm
    _ = _ := by rw [h.law a, gaussianReal_map_const_add]; simp only [add_comm]

theorem gaussian_loss_difference_law {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (mu : Measure Ω) (X : Ω → ι → ℝ) (m : ι → ℝ) (P : Matrix ι ι ℝ)
    (h : GaussianProjections mu X m P) (w : ι → ℝ) (b : ℝ) :
    mu.map (fun z => b-2*∑ i, X z i*w i) =
      gaussianReal (b-2*∑ i, m i*w i)
        ⟨4*(∑ i, ∑ j, w i*P i j*w j), by nlinarith [h.nonnegative w]⟩ := by
  have hl := gaussian_affine_projection_law mu X m P h (fun i => -2*w i) b
  have hf : (fun z => b+∑ i, (-2*w i)*X z i) =
      (fun z => b-2*∑ i, X z i*w i) := by
    funext z
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_congr rfl (fun i _ => mul_comm (w i) (X z i))]
    ring
  have hm : b+∑ i, (-2*w i)*m i = b-2*∑ i, m i*w i := by
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_congr rfl (fun i _ => mul_comm (w i) (m i))]
    ring
  have hv : (⟨∑ i, ∑ j, (-2*w i)*P i j*(-2*w j), h.nonnegative (fun i => -2*w i)⟩ : ℝ≥0) =
      ⟨4*(∑ i, ∑ j, w i*P i j*w j), by nlinarith [h.nonnegative w]⟩ := by
    apply Subtype.ext
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hf, hm, hv] at hl
  exact hl

theorem gaussian_quantile_harm_bound {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) (r : Ω → ℝ) (m : ℝ) (v : ℝ≥0) (z alpha : ℝ)
    (hlaw : mu.map r = gaussianReal m v)
    (hquantile : gaussianReal 0 1 (Ioi z) ≤ ENNReal.ofReal alpha)
    (hdecision : m+Real.sqrt (v : ℝ)*z < 0) :
    mu {w | 0 ≤ r w} ≤ ENNReal.ofReal alpha := by
  have hr : AEMeasurable r mu := aemeasurable_of_map_neZero (by rw [hlaw]; infer_instance)
  have hevent : mu {w | 0 ≤ r w} = gaussianReal m v (Ici 0) := by
    have hh := congrArg (fun nu : Measure ℝ => nu (Ici 0)) hlaw
    dsimp only at hh
    rw [Measure.map_apply_of_aemeasurable hr measurableSet_Ici] at hh
    exact hh
  rw [hevent]
  by_cases hv : v = 0
  · have hm : m < 0 := by simpa [hv] using hdecision
    simp [hv, not_le.mpr hm]
  · have hs : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.mpr hv)
    have hscale : (gaussianReal 0 1).map (fun x : ℝ => Real.sqrt (v : ℝ)*x) = gaussianReal 0 v := by
      have hh := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt (v : ℝ))
      have hvar : (⟨Real.sqrt (v : ℝ)^2, sq_nonneg _⟩ : ℝ≥0)*1 = v := by
        apply Subtype.ext
        simp [Real.sq_sqrt v.coe_nonneg]
      simpa only [mul_zero, hvar] using hh
    have haffine : (gaussianReal 0 1).map (fun x : ℝ => m+Real.sqrt (v : ℝ)*x) = gaussianReal m v := by
      rw [show (fun x : ℝ => m+Real.sqrt (v : ℝ)*x) =
        (fun x : ℝ => m+x) ∘ (fun x : ℝ => Real.sqrt (v : ℝ)*x) from rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop), hscale, gaussianReal_map_const_add]
      simp
    rw [← haffine, Measure.map_apply (by fun_prop) measurableSet_Ici]
    apply le_trans (measure_mono (show
      (fun x : ℝ => m+Real.sqrt (v : ℝ)*x) ⁻¹' Ici 0 ⊆ Ioi z from ?_)) hquantile
    intro x hx
    change 0 ≤ m+Real.sqrt (v : ℝ)*x at hx
    change z < x
    by_contra! hnot
    have hh := mul_le_mul_of_nonneg_left hnot hs.le
    linarith

end PRA
