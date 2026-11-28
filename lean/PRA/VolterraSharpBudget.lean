import PRA.VolterraSymmetry
import PRA.VolterraPiecewiseModel
import PRA.PiecewiseBudgetProduct

open Set MeasureTheory
open scoped BigOperators
namespace PRA
section
variable {A E : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (T : ℝ) (hT : 0 ≤ T)

theorem volterra_operator_pointwise_bound
    (U : C(EvolutionTime T × EvolutionTime T, A)) (b : ℝ → A)
    (hb : Integrable b (evolutionTimeMeasure T)) (f : C(EvolutionTime T, A))
    (k G : ℝ → ℝ)
    (hk : IntervalIntegrable k volume 0 T) (hG : ContinuousOn G (Icc (0 : ℝ) T))
    (hU : ∀ t s : EvolutionTime T, (s : ℝ) ≤ t → ‖U (t, s)‖ ≤ 1)
    (hbnd : ∀ s ∈ Icc (0 : ℝ) T, ‖b s‖ ≤ k s)
    (hf : ∀ s : EvolutionTime T, ‖f s‖ ≤ G s)
    (t : EvolutionTime T) :
    ‖volterraOperator T hT U b hb f t‖ ≤ ∫ s in (0 : ℝ)..(t : ℝ), k s * G s := by
  have ht := t.property
  have hsub : Icc (0 : ℝ) (t : ℝ) ⊆ Icc (0 : ℝ) T :=
    fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hI := volterra_kernel_interval_integrable T hT U b hb f t 0 t (le_refl _) ht.1 ht.2
  have hg : IntervalIntegrable (fun s => k s * G s) volume 0 T :=
    hk.mul_continuousOn (by simpa only [uIcc_of_le hT] using hG)
  rw [volterra_operator_apply, volterra_raw_interval]
  apply (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
  apply intervalIntegral.integral_mono_on ht.1 hI.norm
    (hg.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact hsub))
  intro s hs
  let q : EvolutionTime T := ⟨s, hsub hs⟩
  have he : Set.projIcc 0 T hT s = q := by
    simpa only [q] using Set.projIcc_val hT q
  change ‖U (t, Set.projIcc 0 T hT s) * b s * f (Set.projIcc 0 T hT s)‖ ≤ _
  rw [he]
  calc
    ‖U (t, q) * b s * f q‖ ≤ ‖U (t, q)‖ * ‖b s‖ * ‖f q‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * k s * G s :=
      mul_le_mul (mul_le_mul (hU t q hs.2) (hbnd s (hsub hs)) (norm_nonneg _) (by norm_num))
        (hf q) (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans (hbnd s (hsub hs))))
    _ = k s * G s := by rw [one_mul]

theorem symmetric_volterra_sharp_budget
    (U : C(EvolutionTime T × EvolutionTime T, A))
    (B : ℝ → E →L[ℝ] A) (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A))
    (k K : E → ℝ → ℝ)
    (hk : ∀ h, IntervalIntegrable (k h) volume 0 T)
    (hK : ∀ h, ContinuousOn (K h) (Icc (0 : ℝ) T))
    (hzero : ∀ h, K h 0 = 0)
    (N : EvolutionTime T → ℕ) (grid : EvolutionTime T → ℕ → ℝ)
    (hfirst : ∀ t, grid t 0 = 0) (hlast : ∀ t, grid t (N t) = (t : ℝ))
    (hgrid : ∀ t, ∀ j < N t, grid t j ≤ grid t (j + 1))
    (hinside : ∀ t, ∀ j < N t, 0 ≤ grid t j ∧ grid t (j + 1) ≤ T)
    (hdK : ∀ h, ∀ t, ∀ j < N t, ∀ s ∈ Ioo (grid t j) (grid t (j + 1)),
      HasDerivAt (K h) (k h s) s)
    (hU : ∀ t s : EvolutionTime T, (s : ℝ) ≤ t → ‖U (t, s)‖ ≤ 1)
    (hBnd : ∀ h, ∀ s ∈ Icc (0 : ℝ) T, ‖B s h‖ ≤ k h s)
    (hy0 : ∀ t : EvolutionTime T, ‖y0 t‖ ≤ 1) :
    ∀ (n : ℕ) (v : Fin n → E) (t : EvolutionTime T),
      ‖symmetricVolterraPath T hT U B hB y0 v t‖ ≤ ∏ i, K (v i) t := by
  classical
  intro n
  induction n with
  | zero =>
    intro v t
    simpa only [symmetric_volterra_zero, Fin.prod_univ_zero] using hy0 t
  | succ n hi =>
    intro v t
    let S : Finset (Fin (n + 1)) := Finset.univ
    let g : Fin (n + 1) → ℝ → ℝ := fun i s =>
      k (v i) s * ∏ j ∈ S.erase i, K (v j) s
    have hg (i : Fin (n + 1)) : IntervalIntegrable (g i) volume 0 T :=
      product_budget_integrand_integrable S (fun i => K (v i)) (fun i => k (v i)) T hT
        (fun i _ => hK (v i)) (fun i _ => hk (v i)) i (Finset.mem_univ i)
    have hb (i : Fin (n + 1)) :
        ‖volterraOperator T hT U (fun s => B s (v i)) (hB.apply_continuousLinearMap (v i))
          (symmetricVolterraPath T hT U B hB y0
            (fun j => v (remainingDirectionIndex i j))) t‖ ≤ ∫ s in (0 : ℝ)..(t : ℝ), g i s := by
      apply volterra_operator_pointwise_bound T hT U _ _ _ (k (v i))
        (fun s => ∏ j ∈ S.erase i, K (v j) s) (hk (v i))
        (continuousOn_finset_prod _ (fun j _ => hK (v j))) hU (hBnd (v i))
      intro s
      exact (hi _ s).trans_eq (prod_remaining_directions (fun j => K (v j) s) i)
    have hproduct : (∫ s in (0 : ℝ)..(t : ℝ), ∑ i ∈ S, g i s) = ∏ i, K (v i) t := by
      exact piecewise_product_budget_identity S (by exact Finset.univ_nonempty)
        (fun i => K (v i)) (fun i => k (v i)) T hT (fun i _ => hK (v i))
        (fun i _ => hk (v i)) (fun i _ => hzero (v i)) t (grid t) (N t)
        (hfirst t) (hlast t) (hgrid t) (hinside t) (fun i _ => hdK (v i) t)
    rw [symmetric_volterra_succ, ContinuousMap.sum_apply]
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun i _ => hb i)).trans_eq
    rw [← intervalIntegral.integral_finset_sum]
    · exact hproduct
    · intro i _
      exact (hg i).mono_set (by
        rw [uIcc_of_le t.property.1, uIcc_of_le hT]
        intro s hs
        exact ⟨hs.1, hs.2.trans t.property.2⟩)

end
end PRA
