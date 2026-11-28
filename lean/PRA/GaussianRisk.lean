import PRA.TwoPointRisk
import PRA.GaussianOverlap

open MeasureTheory ProbabilityTheory Set
namespace PRA

theorem ofReal_min_eq (a b : ℝ) :
    ENNReal.ofReal (min a b) = min (ENNReal.ofReal a) (ENNReal.ofReal b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (ENNReal.ofReal_le_ofReal h)]
  · rw [min_eq_right h, min_eq_right (ENNReal.ofReal_le_ofReal h)]

/- An actual Gaussian statistical experiment, not an assumed overlap bound.
   The multidimensional whitening/rotation bridge is recorded separately. -/
theorem scalar_gaussian_maximum_risk
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (a : ℝ) (ha : 0 ≤ a) (g : ℝ → F) (hg : Measurable g) (e : F) :
    ENNReal.ofReal (‖e‖^2)*(2*gaussianReal 0 1 (Iic (-a))) ≤
      max (∫⁻ x : ℝ, ENNReal.ofReal (gaussianPDFReal a 1 x*‖e-g x‖^2))
          (∫⁻ x : ℝ, ENNReal.ofReal (gaussianPDFReal (-a) 1 x*‖-e-g x‖^2)) := by
  have h := two_point_maximum_risk volume (gaussianPDFReal a 1) (gaussianPDFReal (-a) 1)
    g e (measurable_gaussianPDFReal _ _) (measurable_gaussianPDFReal _ _) hg
    (gaussianPDFReal_nonneg _ _) (gaussianPDFReal_nonneg _ _)
  have heq : (fun x : ℝ => ENNReal.ofReal (min (gaussianPDFReal a 1 x) (gaussianPDFReal (-a) 1 x))) =
      fun x => min (gaussianPDF a 1 x) (gaussianPDF (-a) 1 x) := by
    funext x
    simp only [gaussianPDF, ofReal_min_eq]
  rw [heq, scalar_gaussian_overlap a ha] at h
  exact h

theorem gaussian_ancillary_mass
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (a : ℝ) :
    (∫⁻ z : ℝ × Ω, gaussianPDF a 1 z.1 ∂volume.prod ν) = 1 := by
  rw [lintegral_prod _ (by fun_prop)]
  simp

/- Independent, uninformative coordinates and an independent random seed
   cannot remove the two-point lower bound. This supplies the product-space
   step needed after whitening and rotation of the original observations. -/
theorem gaussian_ancillary_maximum_risk
    {Ω F : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (a : ℝ) (ha : 0 ≤ a) (g : ℝ × Ω → F) (hg : Measurable g) (e : F) :
    ENNReal.ofReal (‖e‖^2)*(2*gaussianReal 0 1 (Iic (-a))) ≤
      max (∫⁻ z : ℝ × Ω, ENNReal.ofReal (gaussianPDFReal a 1 z.1*‖e-g z‖^2) ∂volume.prod ν)
          (∫⁻ z : ℝ × Ω, ENNReal.ofReal (gaussianPDFReal (-a) 1 z.1*‖-e-g z‖^2) ∂volume.prod ν) := by
  have h := two_point_maximum_risk (volume.prod ν)
    (fun z : ℝ × Ω => gaussianPDFReal a 1 z.1)
    (fun z : ℝ × Ω => gaussianPDFReal (-a) 1 z.1) g e
    ((measurable_gaussianPDFReal a 1).comp measurable_fst)
    ((measurable_gaussianPDFReal (-a) 1).comp measurable_fst) hg
    (fun z => gaussianPDFReal_nonneg _ _ _) (fun z => gaussianPDFReal_nonneg _ _ _)
  have hoverlap : (∫⁻ z : ℝ × Ω,
      ENNReal.ofReal (min (gaussianPDFReal a 1 z.1) (gaussianPDFReal (-a) 1 z.1)) ∂volume.prod ν) =
      2*gaussianReal 0 1 (Iic (-a)) := by
    simp_rw [ofReal_min_eq]
    change (∫⁻ z : ℝ × Ω, min (gaussianPDF a 1 z.1) (gaussianPDF (-a) 1 z.1) ∂volume.prod ν) = _
    rw [lintegral_prod _ (by fun_prop)]
    simpa using scalar_gaussian_overlap a ha
  rwa [hoverlap] at h

end PRA
