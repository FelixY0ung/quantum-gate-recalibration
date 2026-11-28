import PRA.PauliChannelBridge
import PRA.PauliDirectionBudget
import PRA.LinearOdeIteratedDeriv
import PRA.ProductDerivativeBudget
import PRA.FiniteOdeSmoothBudget
import PRA.AffinePauliOde
import PRA.FiniteTripleProductBudget

open Matrix
open scoped Matrix.L2OpNorm
namespace PRA
noncomputable section

local instance : SMul ℝ (QuantumOperator (Fin 2)) :=
  ContinuousLinearMap.instSMul (R₁ := ℂ) (R₂ := ℂ) (σ₁₂ := RingHom.id ℂ)
    (M₁ := QubitMatrix) (M₂ := QubitMatrix) (S₂ := ℝ)
local instance : AddCommGroup (QuantumOperator (Fin 2)) :=
  (quantum_operator_normed_group (n := Fin 2)).toAddCommGroup
local instance : UniformSpace (QuantumOperator (Fin 2)) :=
  (quantum_operator_normed_group (n := Fin 2)).toMetricSpace.toUniformSpace
local instance (d : ℕ) : NormedAddCommGroup (AmplifiedTraceOperator (Fin 2) d) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := MatrixTraceImage (Fin 2 × Fin d)) (F := MatrixTraceImage (Fin 2 × Fin d))
local instance (d : ℕ) : NormedSpace ℝ (AmplifiedTraceOperator (Fin 2) d) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := MatrixTraceImage (Fin 2 × Fin d)) (F := MatrixTraceImage (Fin 2 × Fin d))
local instance (d : ℕ) : NormedRing (AmplifiedTraceOperator (Fin 2) d) :=
  ContinuousLinearMap.toNormedRing (𝕜 := ℝ) (E := MatrixTraceImage (Fin 2 × Fin d))
local instance (d : ℕ) : NormedAlgebra ℝ (AmplifiedTraceOperator (Fin 2) d) :=
  ContinuousLinearMap.toNormedAlgebra (𝕜 := ℝ) (E := MatrixTraceImage (Fin 2 × Fin d))

theorem indexed_pauli_rotation_contDiff (j : Fin 3) (r : WithTop ℕ∞) :
    ContDiff ℝ r (indexedPauliRotation j) := by
  rw [funext (indexed_pauli_rotation_formula j)]
  unfold trigonometricRotation
  have hl : ContDiff ℝ r (fun t : ℝ => t / 2) := contDiff_id.div_const 2
  exact (hl.cos.smul contDiff_const).add (hl.sin.smul contDiff_const)

theorem indexed_pauli_channel_contDiff (j : Fin 3) (q : ℕ) :
    ContDiff ℝ q (indexedPauliChannel j) :=
  left_linear_ode_contDiff_nat (A := QuantumOperator (Fin 2)) _ _ (indexed_pauli_channel_ode j) q

noncomputable def amplifiedPauliCurve (d : ℕ) (j : Fin 3) (theta h : ℝ) :
    ℝ → AmplifiedTraceOperator (Fin 2) d :=
  fun t => amplifiedTraceMap d (indexedPauliChannel j (theta + t * h))

theorem amplified_pauli_curve_ode (d : ℕ) (j : Fin 3) (theta h t : ℝ) :
    HasDerivAt (amplifiedPauliCurve d j theta h)
      (amplifiedTraceMap d (hamiltonianDirection ((h / 2) • indexedPauli j)).toContinuousLinearMap *
        amplifiedPauliCurve d j theta h t) t := by
  have hd := affine_pauli_channel_ode j theta h t
  let L : QuantumOperator (Fin 2) →L[ℝ] AmplifiedTraceOperator (Fin 2) d := amplifiedTraceMap d
  have he : HasDerivAt (fun r => L (indexedPauliChannel j (theta + r * h)))
      (L ((hamiltonianDirection ((h / 2) • indexedPauli j)).toContinuousLinearMap *
        indexedPauliChannel j (theta + t * h))) t :=
    (L.hasFDerivAt (𝕜 := ℝ)).comp_hasDerivAt (𝕜 := ℝ) t hd
  dsimp only [L] at he
  rw [amplified_trace_map_mul] at he
  exact he

theorem amplified_pauli_curve_norm (d : ℕ) (j : Fin 3) (theta h t : ℝ) :
    ‖amplifiedPauliCurve d j theta h t‖ ≤ 1 := by
  apply amplified_trace_map_channel_bound
  · exact unitary_conjugation_completely_positive _
  · exact unitary_conjugation_trace _
      ((unitary.mem_iff.mp (indexed_pauli_rotation_unitary j (theta + t * h))).1)

theorem amplified_pauli_generator_norm (d : ℕ) (j : Fin 3) (h : ℝ) :
    ‖amplifiedTraceMap d (hamiltonianDirection ((h / 2) • indexedPauli j)).toContinuousLinearMap‖ ≤ |h| := by
  have hb := pauli_hamiltonian_direction_bound j h
  have ha := amplified_trace_norm_le_diamond (hamiltonianDirection ((h / 2) • indexedPauli j))
    (hamiltonian_diamond_bounded _) d
  exact ha.trans hb

theorem amplified_pauli_iterated_deriv_budget (d : ℕ) (j : Fin 3) (theta h : ℝ) (q : ℕ) (t : ℝ) :
    ‖iteratedDeriv q (amplifiedPauliCurve d j theta h) t‖ ≤ |h| ^ q := by
  have hb := iterated_deriv_left_linear_ode_bound (A := AmplifiedTraceOperator (Fin 2) d) (amplifiedPauliCurve d j theta h)
    (amplifiedTraceMap d (hamiltonianDirection ((h / 2) • indexedPauli j)).toContinuousLinearMap)
    (amplified_pauli_curve_ode d j theta h) q t
  apply hb.trans
  calc
    _ ≤ |h| ^ q * (1 : ℝ) := mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) (amplified_pauli_generator_norm d j h) q)
      (amplified_pauli_curve_norm d j theta h t) (norm_nonneg _) (pow_nonneg (abs_nonneg h) q)
    _ = |h| ^ q := mul_one _

theorem amplified_pauli_curve_contDiff (d : ℕ) (j : Fin 3) (theta h : ℝ) (q : ℕ) :
    ContDiff ℝ q (amplifiedPauliCurve d j theta h) :=
  left_linear_ode_contDiff_nat (A := AmplifiedTraceOperator (Fin 2) d) _ _
    (amplified_pauli_curve_ode d j theta h) q

theorem amplified_three_rotation_curve_budget (d : ℕ) (theta h : Fin 3 → ℝ) (q : ℕ) (t : ℝ) :
    ‖iteratedDeriv q (fun r => amplifiedPauliCurve d 2 (theta 2) (h 2) r *
      amplifiedPauliCurve d 1 (theta 1) (h 1) r * amplifiedPauliCurve d 0 (theta 0) (h 0) r) t‖ ≤
        (|h 0| + |h 1| + |h 2|) ^ q := by
  exact iterated_deriv_triple_product_budget
    (amplifiedPauliCurve d 0 (theta 0) (h 0)) (amplifiedPauliCurve d 1 (theta 1) (h 1))
    (amplifiedPauliCurve d 2 (theta 2) (h 2)) |h 0| |h 1| |h 2| (abs_nonneg _) (abs_nonneg _)
    (amplified_pauli_curve_contDiff _ _ _ _) (amplified_pauli_curve_contDiff _ _ _ _)
    (amplified_pauli_curve_contDiff _ _ _ _)
    (amplified_pauli_iterated_deriv_budget _ _ _ _) (amplified_pauli_iterated_deriv_budget _ _ _ _)
    (amplified_pauli_iterated_deriv_budget _ _ _ _) q t

end
end PRA
