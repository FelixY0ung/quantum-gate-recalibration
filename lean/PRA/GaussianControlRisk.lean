import PRA.CanonicalGaussianRisk

open MeasureTheory ProbabilityTheory Matrix Set
namespace PRA

noncomputable def controlSquareRisk {Ω U F : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    [NormedAddCommGroup F]
    (mu : Measure Ω) (K : Kernel Ω U) (C : U → F) (e : F) : ENNReal :=
  ∫⁻ x, ∫⁻ u, ENNReal.ofReal (‖e-C u‖^2) ∂K x ∂mu

theorem control_response_risk {Ω U F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace U] [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    (mu : Measure Ω) (K : Kernel Ω U) (C : U → F) (hC : Measurable C) (e : F) :
    kernelSquareRisk mu (K.map C) e = controlSquareRisk mu K C e := by
  unfold kernelSquareRisk controlSquareRisk
  apply lintegral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    dsimp only
    rw [Kernel.map_apply _ hC,lintegral_map
      (show Measurable (fun y : F => ENNReal.ofReal (‖e-y‖^2)) by fun_prop) hC])

noncomputable def worstControlRisk {E ι U F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace U] [NormedAddCommGroup F]
    (laws : E → Measure (ι → ℝ)) (K : Kernel (ι → ℝ) U) (C : U → F)
    (B : E → F) (rho : ℝ) : ENNReal :=
  ⨆ s : Metric.closedBall (0 : E) rho, controlSquareRisk (laws s) K C (B s)

theorem finite_diagnostic_control_risk {E ι U F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (A : E →L[ℝ] EuclideanSpace ℝ ι) (B : E →L[ℝ] F)
    (R : Matrix ι ι ℝ) (hR : R.PosDef) (rho t : ℝ) (N : ℕ)
    (hrho : 0 ≤ rho) (ht : 0 ≤ t) (hN : 1 ≤ N)
    (laws : E → Measure (ι → ℝ))
    (hprob : ∀ s, ‖s‖ ≤ rho → IsProbabilityMeasure (laws s))
    (hgauss : ∀ s, ‖s‖ ≤ rho →
      GaussianProjections (laws s) id (fun i => A s i) ((N : ℝ)⁻¹ • R))
    (K : Kernel (ι → ℝ) U) [IsMarkovKernel K] (C : U →L[ℝ] F) :
    ENNReal.ofReal ((sSup (finiteResponses A B
      (euclideanMatrixMap (covarianceRootWhitening R hR)) rho t (Real.sqrt (N : ℝ))))^2)*
      (2*gaussianReal 0 1 (Iic (-t))) ≤ worstControlRisk laws K C B rho := by
  have hC : Measurable C := C.continuous.measurable
  haveI : IsMarkovKernel (K.map C) := Kernel.IsMarkovKernel.map K hC
  have hh := canonical_finite_diagnostic_risk A B R hR rho t N hrho ht hN laws hprob hgauss (K.map C)
  simpa only [worstKernelRisk,worstControlRisk,control_response_risk _ K C hC] using hh

end PRA
