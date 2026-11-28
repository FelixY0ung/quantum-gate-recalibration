import PRA.ChoiDerivativeBridge

open Matrix Filter
open scoped Topology Matrix.L2OpNorm ComplexOrder
namespace PRA

noncomputable def singletonCompression {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix (n × Fin 1) (n × Fin 1) ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := X.submatrix (fun i => (i, 0)) (fun i => (i, 0))
  map_add' := by intro X Y; rfl
  map_smul' := by intro c X; rfl

theorem singleton_compression_trace {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix (n × Fin 1) (n × Fin 1) ℂ) :
    trace (singletonCompression X) = trace X := by
  simp [singletonCompression, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]

theorem channel_cp_positive {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (hCP : channelCompletelyPositive E)
    (rho : Matrix n n ℂ) (hR : rho.PosSemidef) : (E rho).PosSemidef := by
  have hh := (hCP 1 (rho.submatrix Prod.fst Prod.fst) (hR.submatrix Prod.fst)).submatrix
    (fun i => (i, (0 : Fin 1)))
  exact hh

theorem unamplified_normalized_state_trace_bound {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (hE : DiamondBounded E)
    (rho : Matrix n n ℂ) (hR : rho.PosSemidef) (hRT : trace rho = 1)
    (hH : (E rho).IsHermitian) : matrixTraceNorm (E rho) ≤ allFiniteDiamondNorm E := by
  let X : Matrix (n × Fin 1) (n × Fin 1) ℂ := rho.submatrix Prod.fst Prod.fst
  have hX : X.PosSemidef := hR.submatrix Prod.fst
  have ht : trace X = 1 := by
    simpa [X, Matrix.trace, Matrix.diag, Fintype.sum_prod_type] using hRT
  have hh := full_diamond_action_bound E hE 1 X
  rw [normalized_psd_trace_norm_one X hX ht, mul_one] at hh
  have he : matrixAmplification E X = (E rho).submatrix Prod.fst Prod.fst := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rfl
  have hc := positive_trace_preserving_contraction (singletonCompression (n := n))
    (fun Y hy => hy.submatrix (fun i => (i, (0 : Fin 1)))) singleton_compression_trace
    (matrixAmplification E X) (he ▸ hH.submatrix Prod.fst)
  exact hc.trans hh

noncomputable def inputStateLinearMap {n : Type*} [Fintype n] [DecidableEq n]
    (rho : Matrix n n ℂ) : QuantumOperator n →ₗ[ℝ] Matrix n n ℂ where
  toFun E := E rho
  map_add' := by intro E F; rfl
  map_smul' := by intro c E; rfl

noncomputable def inputStateMap {n : Type*} [Fintype n] [DecidableEq n]
    (rho : Matrix n n ℂ) : QuantumOperator n →L[ℝ] Matrix n n ℂ :=
  { toLinearMap := inputStateLinearMap rho
    cont := by
      exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := QuantumOperator n)
        (F' := Matrix n n ℂ) (inputStateLinearMap rho) }

theorem channel_born_iterated_derivative_half {n E : Type*} [Fintype n] [DecidableEq n]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → QuantumOperator n) (x : E) (q : ℕ) (v : Fin (q + 1) → E)
    (hf : ContDiffAt ℝ (q + 1) f x)
    (hphys : ∀ᶠ y in 𝓝 x, channelCompletelyPositive (f y).toLinearMap ∧
      ∀ X, trace (f y X) = trace X)
    (hb : DiamondBounded (iteratedFDeriv ℝ (q + 1) f x v).toLinearMap)
    (rho M : Matrix n n ℂ) (hR : rho.PosSemidef) (hRT : trace rho = 1)
    (hM : M.PosSemidef) (hI : (1 - M).PosSemidef) :
    |iteratedFDeriv ℝ (q + 1) (fun y => (trace (M * f y rho)).re) x v| ≤
      allFiniteDiamondNorm (iteratedFDeriv ℝ (q + 1) f x v).toLinearMap / 2 := by
  have hj : ContDiffAt ℝ (q + 1) (fun y => f y rho) x :=
    (inputStateMap rho).contDiff.contDiffAt.comp x hf
  have hH : ∀ᶠ y in 𝓝 x, (f y rho).IsHermitian :=
    hphys.mono (fun y hy => (channel_cp_positive (f y).toLinearMap hy.1 rho hR).1)
  have htr : ∀ᶠ y in 𝓝 x, trace (f y rho) = 1 :=
    hphys.mono (fun _ hy => (hy.2 rho).trans hRT)
  have he := effect_expectation_iterated_derivative_half (fun y => f y rho) x q v hj hH 1 htr M hM hI
  have hd := congrArg (fun g => g v) ((inputStateMap rho).iteratedFDeriv_comp_left hf le_rfl)
  change iteratedFDeriv ℝ (q + 1) (fun y => f y rho) x v = iteratedFDeriv ℝ (q + 1) f x v rho at hd
  have hDH := matrix_iterated_derivative_hermitian (fun y => f y rho) x (q + 1) v hj hH
  rw [hd] at he hDH
  exact he.trans (div_le_div_of_nonneg_right
    (unamplified_normalized_state_trace_bound _ hb rho hR hRT hDH) (by norm_num))

end PRA
