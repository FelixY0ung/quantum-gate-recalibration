import PRA.NormalizedBellInput
import PRA.AmplifiedTraceMap
import PRA.MatrixDerivativeGeometry

open Matrix Filter
open scoped Topology Matrix.L2OpNorm ComplexOrder
namespace PRA

noncomputable def normalizedChoiLinearMap {n : Type*} [Fintype n] [DecidableEq n] :
    QuantumOperator n →ₗ[ℝ] Matrix (n × n) (n × n) ℂ where
  toFun E := normalizedChoi E
  map_add' E F := by
    ext i j
    simp [normalizedChoi, ContinuousLinearMap.add_apply, add_div]
  map_smul' c E := by
    ext i j
    simp [normalizedChoi, ContinuousLinearMap.smul_apply, Complex.real_smul, mul_div_assoc]

noncomputable def normalizedChoiMap {n : Type*} [Fintype n] [DecidableEq n] :
    QuantumOperator n →L[ℝ] Matrix (n × n) (n × n) ℂ :=
  { toLinearMap := normalizedChoiLinearMap
    cont := by
      exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := QuantumOperator n)
        (F' := Matrix (n × n) (n × n) ℂ) normalizedChoiLinearMap }

theorem normalized_choi_cptp_psd {n : Type*} [Fintype n] [DecidableEq n]
    (E : QuantumOperator n) (hCP : channelCompletelyPositive E.toLinearMap) :
    (normalizedChoi E).PosSemidef := by
  change (normalizedChoi E.toLinearMap).PosSemidef
  rw [normalized_choi_is_bell_amplification E.toLinearMap]
  exact channel_cp_amplification_positive E.toLinearMap hCP _ normalized_bell_input_psd

theorem normalized_choi_tp_trace {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (E : QuantumOperator n) (hTP : ∀ X, trace (E X) = trace X) :
    trace (normalizedChoi E) = 1 := by
  change trace (normalizedChoi E.toLinearMap) = 1
  rw [normalized_choi_is_bell_amplification E.toLinearMap,
    amplification_trace_preserving E.toLinearMap hTP, normalized_bell_input_trace]

theorem normalized_choi_iterated_derivative {n E : Type*}
    [Fintype n] [DecidableEq n] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → QuantumOperator n) (x : E) (q : ℕ) (v : Fin q → E)
    (hf : ContDiffAt ℝ q f x) :
    iteratedFDeriv ℝ q (fun h => normalizedChoi (f h)) x v =
      normalizedChoi (iteratedFDeriv ℝ q f x v) := by
  have he := (normalizedChoiMap (n := n)).iteratedFDeriv_comp_left hf le_rfl
  exact congrArg (fun g => g v) he

theorem normalized_choi_iterated_derivative_trace_bound {d : ℕ} [NeZero d] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → QuantumOperator (Fin d)) (x : E) (q : ℕ) (v : Fin q → E)
    (hf : ContDiffAt ℝ q f x) (hb : DiamondBounded (iteratedFDeriv ℝ q f x v).toLinearMap) :
    matrixTraceNorm (iteratedFDeriv ℝ q (fun h => normalizedChoi (f h)) x v) ≤
      allFiniteDiamondNorm (iteratedFDeriv ℝ q f x v).toLinearMap := by
  rw [normalized_choi_iterated_derivative f x q v hf]
  exact normalized_choi_trace_norm_bound _ hb

theorem channel_effect_iterated_derivative_half {d : ℕ} [NeZero d] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → QuantumOperator (Fin d)) (x : E) (q : ℕ) (v : Fin (q + 1) → E)
    (hf : ContDiffAt ℝ (q + 1) f x)
    (hphys : ∀ᶠ y in 𝓝 x, channelCompletelyPositive (f y).toLinearMap ∧
      ∀ X, trace (f y X) = trace X)
    (hb : DiamondBounded (iteratedFDeriv ℝ (q + 1) f x v).toLinearMap)
    (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hM : M.PosSemidef) (hI : (1 - M).PosSemidef) :
    |iteratedFDeriv ℝ (q + 1) (fun y => (trace (M * normalizedChoi (f y))).re) x v| ≤
      allFiniteDiamondNorm (iteratedFDeriv ℝ (q + 1) f x v).toLinearMap / 2 := by
  have hj : ContDiffAt ℝ (q + 1) (fun y => normalizedChoi (f y)) x :=
    (normalizedChoiMap (n := Fin d)).contDiff.contDiffAt.comp x hf
  have hh := effect_expectation_iterated_derivative_half (fun y => normalizedChoi (f y)) x q v hj
    (hphys.mono (fun y hy => (normalized_choi_cptp_psd (f y) hy.1).1)) (1 : ℂ)
    (hphys.mono (fun y hy => normalized_choi_tp_trace (f y) hy.2)) M hM hI
  exact hh.trans (div_le_div_of_nonneg_right
    (normalized_choi_iterated_derivative_trace_bound f x (q + 1) v hf hb) (by norm_num))

end PRA
