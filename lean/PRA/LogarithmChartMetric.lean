import PRA.UnitaryTangentCurve
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

open Matrix
open scoped Matrix.L2OpNorm
namespace PRA

noncomputable def logChartAmplitude {E n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (F : E → Matrix n n ℂ) (x : E) : EuclideanSpace ℂ (n × n) :=
  (((1/Real.sqrt (Fintype.card n : ℝ) : ℝ) : ℂ)) •
    matrixHilbertEquiv n n (U*NormedSpace.exp ℝ (F x))

noncomputable def logChartChoi {E n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (F : E → Matrix n n ℂ) (x : E) :
    EuclideanSpace ℂ ((n × n) × (n × n)) :=
  matrixHilbertEquiv (n × n) (n × n)
    (matrixRankOne (logChartAmplitude U F x) (logChartAmplitude U F x))

theorem log_chart_amplitude_derivative {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (F : ℝ → Matrix n n ℂ) (X : Matrix n n ℂ)
    (hF0 : F 0 = 0) (hF : HasDerivAt F X 0) :
    HasDerivAt (logChartAmplitude U F)
      ((((1/Real.sqrt (Fintype.card n : ℝ) : ℝ) : ℂ)) • matrixHilbertEquiv n n (U*X)) 0 := by
  have hexp : HasDerivAt (fun t => NormedSpace.exp ℝ (F t)) X 0 := by
    have he : HasFDerivAt (NormedSpace.exp ℝ)
        (1 : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) (F 0) := by
      simpa only [hF0] using (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix n n ℂ))
    have hh := he.comp_hasDerivAt 0 hF
    simpa [hF0] using hh
  have hprod := hexp.const_mul U
  let V : Matrix n n ℂ →L[ℝ] EuclideanSpace ℂ (n × n) :=
    (matrixHilbertEquiv n n).toLinearMap.toContinuousLinearMap
  simpa only [logChartAmplitude, Function.comp_apply] using
    ((V.hasFDerivAt.comp_hasDerivAt 0 hprod).const_smul
      (((1/Real.sqrt (Fintype.card n : ℝ) : ℝ) : ℂ)))

theorem log_chart_choi_differentiable {E n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (F : E → Matrix n n ℂ) (hF0 : F 0 = 0)
    (hF : DifferentiableAt ℝ F 0) : DifferentiableAt ℝ (logChartChoi U F) 0 := by
  have hexp : DifferentiableAt ℝ (fun x => NormedSpace.exp ℝ (F x)) 0 := by
    apply DifferentiableAt.comp 0 _ hF
    rw [hF0]
    exact hasFDerivAt_exp_zero.differentiableAt
  let V : Matrix n n ℂ →L[ℝ] EuclideanSpace ℂ (n × n) :=
    (matrixHilbertEquiv n n).toLinearMap.toContinuousLinearMap
  have ha : DifferentiableAt ℝ (logChartAmplitude U F) 0 := by
    simpa only [logChartAmplitude, Function.comp_apply] using
      ((V.differentiableAt.comp 0 ((differentiableAt_const U).mul hexp)).const_smul
        (((1/Real.sqrt (Fintype.card n : ℝ) : ℝ) : ℂ)))
  have hi (i : n × n) : DifferentiableAt ℝ (fun x => logChartAmplitude U F x i) 0 :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : n × n => ℂ) i).differentiableAt.comp 0 ha
  have hraw : DifferentiableAt ℝ (fun x => fun ij : (n × n) × (n × n) =>
      logChartAmplitude U F x ij.1*star (logChartAmplitude U F x ij.2)) 0 :=
    differentiableAt_pi.2 (fun ij => (hi ij.1).mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp 0 (hi ij.2)))
  let C : EuclideanSpace ℂ ((n × n) × (n × n)) ≃L[ℝ]
      ((n × n) × (n × n) → ℂ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : (n × n) × (n × n) => ℂ)
  exact C.symm.differentiableAt.comp 0 hraw

theorem log_chart_choi_jacobian_metric {E n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n] [Nonempty n]
    (U : Matrix n n ℂ) (F : E → Matrix n n ℂ) (L : E →L[ℝ] Matrix n n ℂ)
    (hU : Uᴴ*U = 1) (hF0 : F 0 = 0) (hF : HasFDerivAt F L 0)
    (htrace : ∀ h, trace (L h) = 0) (h : E) :
    ‖fderiv ℝ (logChartChoi U F) 0 h‖^2 =
      (2/(Fintype.card n : ℝ))*matrixFrobeniusNorm (L h)^2 := by
  have hline : HasDerivAt (fun t : ℝ => t • h) h 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const h
  have hFt : HasDerivAt (fun t : ℝ => F (t • h)) (L h) 0 := by
    have hf' : HasFDerivAt F L ((0 : ℝ) • h) := by simpa only [zero_smul] using hF
    simpa using hf'.comp_hasDerivAt 0 hline
  have ha := log_chart_amplitude_derivative U (fun t : ℝ => F (t • h)) (L h)
    (by simpa using hF0) hFt
  have ha0 : logChartAmplitude U (fun t : ℝ => F (t • h)) 0 =
      (((1/Real.sqrt (Fintype.card n : ℝ) : ℝ) : ℂ)) • matrixHilbertEquiv n n U := by
    simp [logChartAmplitude, hF0]
  obtain ⟨dJ, hdJ, hnorm⟩ := normalized_unitary_curve_metric U (L h) hU (htrace h)
    (logChartAmplitude U (fun t : ℝ => F (t • h))) ha0 ha
  have hactual : HasDerivAt (fun t : ℝ => logChartChoi U F (t • h))
      (fderiv ℝ (logChartChoi U F) 0 h) 0 := by
    have hf' : HasFDerivAt (logChartChoi U F) (fderiv ℝ (logChartChoi U F) 0) ((0 : ℝ) • h) := by
      simpa only [zero_smul] using (log_chart_choi_differentiable U F hF0 hF.differentiableAt).hasFDerivAt
    simpa using hf'.comp_hasDerivAt 0 hline
  have he : dJ = fderiv ℝ (logChartChoi U F) 0 h := hdJ.unique hactual
  rwa [he] at hnorm

theorem log_chart_choi_gram {E n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n] [Nonempty n]
    (U : Matrix n n ℂ) (F : E → Matrix n n ℂ) (L : E →L[ℝ] Matrix n n ℂ)
    (hU : Uᴴ*U = 1) (hF0 : F 0 = 0) (hF : HasFDerivAt F L 0)
    (htrace : ∀ h, trace (L h) = 0) (h k : E) :
    inner (𝕜 := ℝ) (fderiv ℝ (logChartChoi U F) 0 h)
      (fderiv ℝ (logChartChoi U F) 0 k) =
    (2/(Fintype.card n : ℝ))*inner (𝕜 := ℝ)
      (matrixHilbertEquiv n n (L h)) (matrixHilbertEquiv n n (L k)) := by
  exact gram_scale_of_squared_norm
    (fderiv ℝ (logChartChoi U F) 0).toLinearMap
    ((matrixHilbertEquiv n n).toLinearMap.comp L.toLinearMap) _
    (log_chart_choi_jacobian_metric U F L hU hF0 hF htrace) h k

end PRA
