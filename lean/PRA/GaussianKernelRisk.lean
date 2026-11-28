import PRA.GaussianRisk

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
namespace PRA

noncomputable def kernelSquareRisk {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [MeasurableSpace F]
    (mu : Measure Ω) (K : Kernel Ω F) (e : F) : ENNReal :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖e-y‖^2) ∂K x ∂mu

theorem measurable_kernel_square_loss {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    (K : Kernel Ω F) (e : F) :
    Measurable (fun x => ∫⁻ y, ENNReal.ofReal (‖e-y‖^2) ∂K x) :=
  (show Measurable (fun y : F => ENNReal.ofReal (‖e-y‖^2)) by fun_prop).lintegral_kernel

theorem two_point_kernel_maximum_risk {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (mu : Measure Ω) [SFinite mu] (K : Kernel Ω F) [IsMarkovKernel K]
    (p q : Ω → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hpn : ∀ x, 0 ≤ p x) (hqn : ∀ x, 0 ≤ q x) (e : F) :
    ENNReal.ofReal (‖e‖^2)*(∫⁻ x, ENNReal.ofReal (min (p x) (q x)) ∂mu) ≤
      max (∫⁻ x, ∫⁻ y, ENNReal.ofReal (p x*‖e-y‖^2) ∂K x ∂mu)
          (∫⁻ x, ∫⁻ y, ENNReal.ofReal (q x*‖-e-y‖^2) ∂K x ∂mu) := by
  have hh := two_point_maximum_risk (mu ⊗ₘ K) (fun z => p z.1) (fun z => q z.1)
    Prod.snd e (hp.comp measurable_fst) (hq.comp measurable_fst) measurable_snd
    (fun z => hpn z.1) (fun z => hqn z.1)
  rw [Measure.lintegral_compProd (by fun_prop),
    Measure.lintegral_compProd (by fun_prop),
    Measure.lintegral_compProd (by fun_prop)] at hh
  simpa only [lintegral_const, measure_univ, mul_one] using hh

theorem gaussian_product_kernel_risk {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (nu : Measure Ω) [IsProbabilityMeasure nu] (K : Kernel (ℝ × Ω) F) [IsMarkovKernel K]
    (a : ℝ) (ha : 0 ≤ a) (e : F) :
    ENNReal.ofReal (‖e‖^2)*(2*gaussianReal 0 1 (Iic (-a))) ≤
      max (kernelSquareRisk ((gaussianReal a 1).prod nu) K e)
          (kernelSquareRisk ((gaussianReal (-a) 1).prod nu) K (-e)) := by
  have hh := two_point_kernel_maximum_risk (volume.prod nu) K
    (fun z => gaussianPDFReal a 1 z.1) (fun z => gaussianPDFReal (-a) 1 z.1)
    ((measurable_gaussianPDFReal _ _).comp measurable_fst)
    ((measurable_gaussianPDFReal _ _).comp measurable_fst)
    (fun z => gaussianPDFReal_nonneg _ _ _) (fun z => gaussianPDFReal_nonneg _ _ _) e
  have ho : (∫⁻ z : ℝ × Ω,
      ENNReal.ofReal (min (gaussianPDFReal a 1 z.1) (gaussianPDFReal (-a) 1 z.1))
      ∂volume.prod nu) = 2*gaussianReal 0 1 (Iic (-a)) := by
    simp_rw [ofReal_min_eq]
    change (∫⁻ z : ℝ × Ω, min (gaussianPDF a 1 z.1) (gaussianPDF (-a) 1 z.1)
      ∂volume.prod nu) = _
    rw [lintegral_prod _ (by fun_prop)]
    simpa using scalar_gaussian_overlap a ha
  rw [ho] at hh
  have hr (b : ℝ) (v : F) :
      kernelSquareRisk ((gaussianReal b 1).prod nu) K v =
        ∫⁻ z : ℝ × Ω, ∫⁻ y, ENNReal.ofReal (gaussianPDFReal b 1 z.1*‖v-y‖^2)
          ∂K z ∂volume.prod nu := by
    rw [kernelSquareRisk, gaussianReal_of_var_ne_zero _ (by norm_num),
      prod_withDensity_left (measurable_gaussianPDF _ _)]
    rw [lintegral_withDensity_eq_lintegral_mul (volume.prod nu)
      (show Measurable (fun z : ℝ × Ω => gaussianPDF b 1 z.1) by fun_prop)
      (measurable_kernel_square_loss K v)]
    apply lintegral_congr_ae
    exact Filter.Eventually.of_forall (fun z => by
      dsimp only [Pi.mul_apply]
      rw [← lintegral_const_mul _ (show Measurable (fun y : F =>
        ENNReal.ofReal (‖v-y‖^2)) by fun_prop)]
      apply lintegral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        change ENNReal.ofReal (gaussianPDFReal b 1 z.1)*ENNReal.ofReal (‖v-y‖^2) =
          ENNReal.ofReal (gaussianPDFReal b 1 z.1*‖v-y‖^2)
        exact (ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)).symm) )
  rwa [← hr a e, ← hr (-a) (-e)] at hh

end PRA
