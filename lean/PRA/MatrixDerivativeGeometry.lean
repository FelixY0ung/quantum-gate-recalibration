import PRA.TraceIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter Matrix
open scoped Topology Matrix.L2OpNorm ComplexOrder
namespace PRA

theorem iterated_fderiv_eventually_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) (q : ℕ) :
    iteratedFDeriv ℝ q f x = iteratedFDeriv ℝ q g x := by
  have hw : f =ᶠ[𝓝[univ] x] g := by simpa only [nhdsWithin_univ] using h
  simpa only [iteratedFDerivWithin_univ] using hw.iteratedFDerivWithin_eq h.self_of_nhds q

theorem matrix_iterated_derivative_hermitian {E n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n] [DecidableEq n]
    (J : E → Matrix n n ℂ) (x : E) (q : ℕ) (v : Fin q → E)
    (hJ : ContDiffAt ℝ q J x) (hH : ∀ᶠ y in 𝓝 x, (J y).IsHermitian) :
    (iteratedFDeriv ℝ q J x v).IsHermitian := by
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    (Matrix.conjTransposeLinearEquiv n n ℝ ℂ).toLinearMap.toContinuousLinearMap
  have he : L ∘ J =ᶠ[𝓝 x] J := hH.mono (fun _ hh => hh)
  have hd := iterated_fderiv_eventually_eq he q
  have hl := L.iteratedFDeriv_comp_left hJ le_rfl
  exact congrArg (fun f => f v) (hl.symm.trans hd)

theorem matrix_iterated_derivative_traceless {E n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n] [DecidableEq n]
    (J : E → Matrix n n ℂ) (x : E) (q : ℕ) (v : Fin (q + 1) → E)
    (hJ : ContDiffAt ℝ (q + 1) J x) (c : ℂ)
    (htr : ∀ᶠ y in 𝓝 x, trace (J y) = c) :
    trace (iteratedFDeriv ℝ (q + 1) J x v) = 0 := by
  let L : Matrix n n ℂ →L[ℝ] ℂ := (Matrix.traceLinearMap n ℝ ℂ).toContinuousLinearMap
  have he : L ∘ J =ᶠ[𝓝 x] (fun _ => c) := htr
  have hd := iterated_fderiv_eventually_eq he (q + 1)
  rw [iteratedFDeriv_succ_const] at hd
  have hl := L.iteratedFDeriv_comp_left hJ le_rfl
  exact congrArg (fun f => f v) (hl.symm.trans hd)

theorem matrix_iterated_derivative_effect_half {E n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n] [DecidableEq n]
    (J : E → Matrix n n ℂ) (x : E) (q : ℕ) (v : Fin (q + 1) → E)
    (hJ : ContDiffAt ℝ (q + 1) J x)
    (hH : ∀ᶠ y in 𝓝 x, (J y).IsHermitian) (c : ℂ)
    (htr : ∀ᶠ y in 𝓝 x, trace (J y) = c)
    (M : Matrix n n ℂ) (hM : M.PosSemidef) (hI : (1 - M).PosSemidef) :
    |(trace (M * iteratedFDeriv ℝ (q + 1) J x v)).re| ≤
      matrixTraceNorm (iteratedFDeriv ℝ (q + 1) J x v) / 2 :=
  matrix_traceless_effect_half _ M
    (matrix_iterated_derivative_hermitian J x (q + 1) v hJ hH)
    (matrix_iterated_derivative_traceless J x q v hJ c htr) hM hI

theorem effect_expectation_iterated_derivative_half {E n : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n] [DecidableEq n]
    (J : E → Matrix n n ℂ) (x : E) (q : ℕ) (v : Fin (q + 1) → E)
    (hJ : ContDiffAt ℝ (q + 1) J x)
    (hH : ∀ᶠ y in 𝓝 x, (J y).IsHermitian) (c : ℂ)
    (htr : ∀ᶠ y in 𝓝 x, trace (J y) = c)
    (M : Matrix n n ℂ) (hM : M.PosSemidef) (hI : (1 - M).PosSemidef) :
    |iteratedFDeriv ℝ (q + 1) (fun y => (trace (M * J y)).re) x v| ≤
      matrixTraceNorm (iteratedFDeriv ℝ (q + 1) J x v) / 2 := by
  have he := (matrixTracePair M).iteratedFDeriv_comp_left hJ le_rfl
  have hev := congrArg (fun f => f v) he
  change iteratedFDeriv ℝ (q + 1) (fun y => (trace (M * J y)).re) x v =
    (trace (M * iteratedFDeriv ℝ (q + 1) J x v)).re at hev
  rw [hev]
  exact matrix_iterated_derivative_effect_half J x q v hJ hH c htr M hM hI

end PRA
