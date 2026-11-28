import PRA.TraceIntegral

open Set Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PRA

theorem matrix_hermitian_integral_ae {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] (mu : Measure Ω) (f : Ω → Matrix n n ℂ)
    (hf : Integrable f mu) (hH : ∀ᵐ t ∂mu, (f t).IsHermitian) :
    (∫ t, f t ∂mu).IsHermitian := by
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    (Matrix.conjTransposeLinearEquiv n n ℝ ℂ).toLinearMap.toContinuousLinearMap
  change L (∫ t, f t ∂mu) = ∫ t, f t ∂mu
  rw [← L.integral_comp_comm hf]
  exact integral_congr_ae hH

theorem matrix_traceless_integral_ae {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] (mu : Measure Ω) (f : Ω → Matrix n n ℂ)
    (hf : Integrable f mu) (hH : ∀ᵐ t ∂mu, trace (f t) = 0) :
    trace (∫ t, f t ∂mu) = 0 := by
  let L : Matrix n n ℂ →L[ℝ] ℂ := (Matrix.traceLinearMap n ℝ ℂ).toContinuousLinearMap
  change L (∫ t, f t ∂mu) = 0
  rw [← L.integral_comp_comm hf]
  calc
    _ = ∫ _ : Ω, (0 : ℂ) ∂mu := integral_congr_ae hH
    _ = 0 := integral_zero _ _

theorem matrix_hermitian_interval_integral {n : Type*} [Fintype n] [DecidableEq n]
    (f : ℝ → Matrix n n ℂ) (a b : ℝ) (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hH : ∀ s ∈ Ioc a b, (f s).IsHermitian) :
    (∫ s in a..b, f s).IsHermitian := by
  rw [intervalIntegral.integral_of_le hab]
  exact matrix_hermitian_integral_ae _ _ hf.1
    ((ae_restrict_mem measurableSet_Ioc).mono (fun s hs => hH s hs))

theorem matrix_traceless_interval_integral {n : Type*} [Fintype n] [DecidableEq n]
    (f : ℝ → Matrix n n ℂ) (a b : ℝ) (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hH : ∀ s ∈ Ioc a b, trace (f s) = 0) :
    trace (∫ s in a..b, f s) = 0 := by
  rw [intervalIntegral.integral_of_le hab]
  exact matrix_traceless_integral_ae _ _ hf.1
    ((ae_restrict_mem measurableSet_Ioc).mono (fun s hs => hH s hs))

end PRA
