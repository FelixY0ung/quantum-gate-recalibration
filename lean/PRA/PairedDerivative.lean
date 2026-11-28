import PRA.TaylorCertificate

open Set MeasureTheory
namespace PRA
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def thirdDirection (L : E → ℝ) (h x : E) : ℝ :=
  iteratedFDeriv ℝ 3 L x (fun _ => h)

noncomputable def fourthDirection (L : E → ℝ) (c h x : E) : ℝ :=
  iteratedFDeriv ℝ 4 L x (Fin.cons c (fun _ => h))

theorem third_direction_along_correction (L : E → ℝ) (x c h : E) (v : ℝ)
    (hs : ContDiffAt ℝ 4 L (x-v • c)) :
    HasDerivAt (fun r : ℝ => thirdDirection L h (x-r • c))
      (-fourthDirection L c h (x-v • c)) v := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 3 L) (x-v • c) :=
    (hs.iteratedFDeriv_right (m := 1) (i := 3) (by norm_num)).differentiableAt le_rfl
  have hf := hd.hasFDerivAt.continuousMultilinear_apply_const (fun _ : Fin 3 => h)
  have hline : HasDerivAt (fun r : ℝ => x-r • c) (-c) v := by
    simpa using (hasDerivAt_const v x).sub ((hasDerivAt_id v).smul_const c)
  have hg := hf.comp_hasDerivAt v hline
  convert hg using 1
  simp only [map_neg]
  congr 1

theorem fourth_direction_continuous_on_path (L : E → ℝ) (x c h : E)
    (hs : ∀ v ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 4 L (x-v • c)) :
    ContinuousOn (fun v : ℝ => fourthDirection L c h (x-v • c)) (Icc (0 : ℝ) 1) := by
  intro v hv
  have hc := (hs v hv).iteratedFDeriv_right (m := 0) (i := 4) (by norm_num)
  have he := hc.continuousAt.eval_const (Fin.cons c (fun _ : Fin 3 => h))
  have hline : ContinuousAt (fun r : ℝ => x-r • c) v := by fun_prop
  exact (he.comp (f := fun r : ℝ => x-r • c) hline).continuousWithinAt

theorem paired_third_integral_identity (L : E → ℝ) (x c h : E)
    (hs : ∀ v ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 4 L (x-v • c)) :
    thirdDirection L h (x-c)-thirdDirection L h x =
      -(∫ v in (0 : ℝ)..1, fourthDirection L c h (x-v • c)) := by
  have hc := fourth_direction_continuous_on_path L x c h hs
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v : ℝ => thirdDirection L h (x-v • c))
    (f' := fun v => -fourthDirection L c h (x-v • c))
    (fun v hv => third_direction_along_correction L x c h v (hs v (by simpa using hv)))
    (hc.neg.intervalIntegrable_of_Icc (by norm_num))
  simpa [intervalIntegral.integral_neg] using ht.symm

theorem paired_third_budget_from_fourth (L : E → ℝ) (x c h : E) (Kc Kh : ℝ)
    (hs : ∀ v ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 4 L (x-v • c))
    (hbudget : ∀ v ∈ Icc (0 : ℝ) 1,
      |fourthDirection L c h (x-v • c)| ≤ Kc*Kh^3/2) :
    |thirdDirection L h (x-c)-thirdDirection L h x| ≤ Kc*Kh^3/2 := by
  have hd : ∀ v ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r : ℝ => thirdDirection L h (x-r • c))
        (-fourthDirection L c h (x-v • c)) (Icc (0 : ℝ) 1) v :=
    fun v hv => (third_direction_along_correction L x c h v (hs v hv)).hasDerivWithinAt
  have hbound : ∀ v ∈ Ico (0 : ℝ) 1,
      ‖-fourthDirection L c h (x-v • c)‖ ≤ Kc*Kh^3/2 := by
    intro v hv
    simpa [Real.norm_eq_abs] using hbudget v (Ico_subset_Icc_self hv)
  simpa [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment_01' hd hbound

end
end PRA
