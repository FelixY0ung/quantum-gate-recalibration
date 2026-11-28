import PRA.GaussianControlRisk

open MeasureTheory ProbabilityTheory Matrix Set
namespace PRA

noncomputable def diagnosticObservationLaws {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (A : E →L[ℝ] EuclideanSpace ℝ ι) (noise : Measure (ι → ℝ)) (s : E) :
    Measure (ι → ℝ) := noise.map (fun v => v+(fun i => A s i))

theorem diagnostic_observation_gaussian {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (A : E →L[ℝ] EuclideanSpace ℝ ι) (noise : Measure (ι → ℝ))
    (R : Matrix ι ι ℝ) (hn : GaussianProjections noise id 0 R) (s : E) :
    GaussianProjections (diagnosticObservationLaws A noise s) id (fun i => A s i) R := by
  simpa only [zero_add] using gaussian_translated_law noise 0 (fun i => A s i) R hn

theorem deterministic_control_risk {Ω U F : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    (mu : Measure Ω) (f : Ω → U) (hf : Measurable f) (C : U → F) (hC : Measurable C) (e : F) :
    controlSquareRisk mu (Kernel.deterministic f hf) C e =
      ∫⁻ x, ENNReal.ofReal (‖e-C (f x)‖^2) ∂mu := by
  simp only [controlSquareRisk,Kernel.lintegral_deterministic' hf
    (show Measurable (fun u => ENNReal.ofReal (‖e-C u‖^2)) by fun_prop)]

theorem finite_diagnostic_model_control_risk {E ι U F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (A : E →L[ℝ] EuclideanSpace ℝ ι) (B : E →L[ℝ] F)
    (R : Matrix ι ι ℝ) (hR : R.PosDef) (rho t : ℝ) (N : ℕ)
    (hrho : 0 ≤ rho) (ht : 0 ≤ t) (hN : 1 ≤ N)
    (noise : Measure (ι → ℝ)) [IsProbabilityMeasure noise]
    (hnoise : GaussianProjections noise id 0 ((N : ℝ)⁻¹ • R))
    (K : Kernel (ι → ℝ) U) [IsMarkovKernel K] (C : U →L[ℝ] F) :
    ENNReal.ofReal ((sSup (finiteResponses A B
      (euclideanMatrixMap (covarianceRootWhitening R hR)) rho t (Real.sqrt (N : ℝ))))^2)*
      (2*gaussianReal 0 1 (Iic (-t))) ≤
        worstControlRisk (diagnosticObservationLaws A noise) K C B rho := by
  apply finite_diagnostic_control_risk A B R hR rho t N hrho ht hN
    (diagnosticObservationLaws A noise) _ _ K C
  · intro s _
    exact isProbabilityMeasure_map (show Measurable (fun v : ι → ℝ => v+(fun i => A s i))
      by fun_prop).aemeasurable
  · intro s _
    exact diagnostic_observation_gaussian A noise _ hnoise s

end PRA
