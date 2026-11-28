import Mathlib

namespace PRA
section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem selfadjoint_norm_of_order_interval (x : A) (r : ℝ) (hr : 0 ≤ r)
    (hx : IsSelfAdjoint x)
    (hlo : -(algebraMap ℝ A r) ≤ x) (hhi : x ≤ algebraMap ℝ A r) :
    ‖x‖ ≤ r := by
  rcases subsingleton_or_nontrivial A with hs | hn
  · have he : x = 0 := Subsingleton.elim _ _
    simpa [he] using hr
  · have hl : algebraMap ℝ A (-r) ≤ x := by simpa using hlo
    rw [algebraMap_le_iff_le_spectrum] at hl
    rw [le_algebraMap_iff_spectrum_le] at hhi
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum hx with hp | hp
    · exact hhi _ hp
    · have h := hl _ hp
      linarith

theorem effect_center_operator_norm (M : A) (hM0 : 0 ≤ M) (hM1 : M ≤ 1) :
    ‖M-algebraMap ℝ A (1/2 : ℝ)‖ ≤ 1/2 := by
  have hhalf : algebraMap ℝ A (1/2 : ℝ)+algebraMap ℝ A (1/2 : ℝ) = 1 := by
    rw [← map_add]
    norm_num
  apply selfadjoint_norm_of_order_interval _ (1/2) (by norm_num)
    (hM0.isSelfAdjoint.sub ((IsSelfAdjoint.all (1/2 : ℝ)).algebraMap A))
  · exact (le_sub_iff_add_le).2 (by simpa using hM0)
  · apply (sub_le_iff_le_add).2
    rw [hhalf]
    exact hM1

/- The centered-effect argument is now proved in an actual C*-algebra,
   rather than supplied as the scalar bound to the Taylor theorem. The
   identification of a matrix trace functional's dual norm with the paper's
   trace norm is tracked separately; it is not silently assumed here. -/
theorem traceless_functional_effect_half (f : A →L[ℝ] ℝ)
    (hf1 : f 1 = 0) (M : A) (hM0 : 0 ≤ M) (hM1 : M ≤ 1) :
    |f M| ≤ ‖f‖/2 := by
  have he : f (M-algebraMap ℝ A (1/2 : ℝ)) = f M := by
    rw [Algebra.algebraMap_eq_smul_one, map_sub, map_smul, hf1]
    simp
  have hn := f.le_opNorm (M-algebraMap ℝ A (1/2 : ℝ))
  rw [he, Real.norm_eq_abs] at hn
  have hb := mul_le_mul_of_nonneg_left (effect_center_operator_norm M hM0 hM1) (norm_nonneg f)
  linarith

end

theorem positive_unital_selfadjoint_contraction {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →ₚ[ℂ] B) (hf : f 1 = 1) (x : A) (hx : IsSelfAdjoint x) :
    ‖f x‖ ≤ ‖x‖ := by
  have hmap (r : ℝ) : f (algebraMap ℝ A r) = algebraMap ℝ B r := by
    simp only [Algebra.algebraMap_eq_smul_one]
    have hh := ((f : A →ₗ[ℂ] B).restrictScalars ℝ).map_smul r (1 : A)
    change f (r • (1 : A)) = r • f 1 at hh
    rwa [hf] at hh
  have hfx : IsSelfAdjoint (f x) := by
    change star (f x) = f x
    rw [← map_star, hx.star_eq]
  have hhi : f x ≤ algebraMap ℝ B ‖x‖ := by
    have hh := f.apply_le_of_isSelfAdjoint x hx
    rwa [hmap] at hh
  have hlo : -(algebraMap ℝ B ‖x‖) ≤ f x := by
    have hh := f.apply_le_of_isSelfAdjoint (-x) hx.neg
    rw [map_neg, norm_neg, hmap] at hh
    exact neg_le.mp hh
  exact selfadjoint_norm_of_order_interval (f x) ‖x‖ (norm_nonneg x) hfx hlo hhi

end PRA
