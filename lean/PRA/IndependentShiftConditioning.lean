import PRA.GaussianBlockIndependence

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ProbabilityTheory
namespace PRA

noncomputable def shiftedResidualKernel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rLaw : Measure (ι → ℝ)) (K : Matrix ι κ ℝ) : Kernel (κ → ℝ) (ι → ℝ) :=
  (Kernel.id ×ₖ Kernel.const (κ → ℝ) rLaw).map
    (fun p : (κ → ℝ) × (ι → ℝ) => p.2+K*ᵥp.1)

instance shifted_residual_kernel_markov {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rLaw : Measure (ι → ℝ)) [IsProbabilityMeasure rLaw] (K : Matrix ι κ ℝ) :
    IsMarkovKernel (shiftedResidualKernel rLaw K) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

theorem shifted_residual_kernel_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rLaw : Measure (ι → ℝ)) [IsProbabilityMeasure rLaw] (K : Matrix ι κ ℝ) (y : κ → ℝ) :
    shiftedResidualKernel rLaw K y = rLaw.map (fun r => r+K*ᵥy) := by
  rw [shiftedResidualKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (by fun_prop) measurable_prodMk_left]
  rfl

theorem shifted_residual_compProd {ι κ : Type*} [Fintype ι] [Fintype κ]
    (yLaw : Measure (κ → ℝ)) [IsProbabilityMeasure yLaw]
    (rLaw : Measure (ι → ℝ)) [IsProbabilityMeasure rLaw] (K : Matrix ι κ ℝ) :
    yLaw ⊗ₘ shiftedResidualKernel rLaw K =
      (yLaw.prod rLaw).map (fun p : (κ → ℝ) × (ι → ℝ) => (p.1,p.2+K*ᵥp.1)) := by
  ext s hs
  have hm : Measurable (fun p : (κ → ℝ) × (ι → ℝ) => (p.1,p.2+K*ᵥp.1)) := by fun_prop
  rw [Measure.compProd_apply hs, Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  apply lintegral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by
    dsimp only
    rw [shifted_residual_kernel_apply,
      Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
    rfl)

theorem conditional_shift_of_independence {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (X R : Ω → ι → ℝ) (Y : Ω → κ → ℝ) (K : Matrix ι κ ℝ)
    (hXm : Measurable X) (hRm : Measurable R) (hYm : Measurable Y)
    (hI : IndepFun Y R mu) (hrep : ∀ w, X w = R w+K*ᵥY w) :
    ∀ᵐ y ∂mu.map Y, shiftedResidualKernel (mu.map R) K y = condDistrib X Y mu y := by
  haveI : IsProbabilityMeasure (mu.map R) := isProbabilityMeasure_map hRm.aemeasurable
  haveI : IsProbabilityMeasure (mu.map Y) := isProbabilityMeasure_map hYm.aemeasurable
  have hi := (indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable hRm.aemeasurable).1 hI
  have hjoint : mu.map (fun w => (Y w,X w)) =
      ((mu.map Y).prod (mu.map R)).map
        (fun p : (κ → ℝ) × (ι → ℝ) => (p.1,p.2+K*ᵥp.1)) := by
    rw [← hi, Measure.map_map (by fun_prop) (hYm.prodMk hRm)]
    congr 1
    funext w
    exact Prod.ext rfl (hrep w)
  have hfst : (mu.map (fun w => (Y w,X w))).fst = mu.map Y :=
    Measure.fst_map_prodMk hXm
  have hdis : mu.map (fun w => (Y w,X w)) =
      (mu.map (fun w => (Y w,X w))).fst ⊗ₘ shiftedResidualKernel (mu.map R) K := by
    rw [hfst, shifted_residual_compProd]
    exact hjoint
  have hh := eq_condKernel_of_measure_eq_compProd (shiftedResidualKernel (mu.map R) K) hdis
  simpa only [hfst, condDistrib] using hh

end PRA
