import PRA.CompletePositivity

open Matrix Set
open scoped Matrix.L2OpNorm ComplexOrder
namespace PRA
section
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

noncomputable def amplifiedTraceNorm (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (d : ℕ) : ℝ :=
  ‖traceImageOperator ((matrixAmplification (k := Fin d) E).restrictScalars ℝ)‖

def DiamondBounded (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : Prop :=
  BddAbove (Set.range (amplifiedTraceNorm E))

noncomputable def allFiniteDiamondNorm (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : ℝ :=
  sSup (Set.range (amplifiedTraceNorm E))

theorem diamond_bounded_of_uniform (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (C : ℝ) (h : ∀ d, amplifiedTraceNorm E d ≤ C) : DiamondBounded E := by
  exact ⟨C, by rintro _ ⟨d, rfl⟩; exact h d⟩

theorem amplified_trace_norm_le_diamond (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hE : DiamondBounded E) (d : ℕ) : amplifiedTraceNorm E d ≤ allFiniteDiamondNorm E :=
  le_csSup hE ⟨d, rfl⟩

theorem all_finite_diamond_norm_nonneg (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hE : DiamondBounded E) : 0 ≤ allFiniteDiamondNorm E := by
  have hn : 0 ≤ amplifiedTraceNorm E 1 := by
    unfold amplifiedTraceNorm
    exact norm_nonneg (traceImageOperator ((matrixAmplification (k := Fin 1) E).restrictScalars ℝ))
  exact hn.trans (amplified_trace_norm_le_diamond E hE 1)

theorem all_finite_diamond_norm_le (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (C : ℝ) (h : ∀ d, amplifiedTraceNorm E d ≤ C) : allFiniteDiamondNorm E ≤ C := by
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨d, rfl⟩; exact h d)

theorem channel_cp_diamond_bounded (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hCP : channelCompletelyPositive E) (hTP : ∀ Y, trace (E Y) = trace Y) :
    DiamondBounded E := by
  apply diamond_bounded_of_uniform E 1
  intro d
  exact channel_cp_amplified_norm_le E hCP hTP

theorem channel_cp_diamond_norm_le_one (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hCP : channelCompletelyPositive E) (hTP : ∀ Y, trace (E Y) = trace Y) :
    allFiniteDiamondNorm E ≤ 1 := by
  apply all_finite_diamond_norm_le E 1
  intro d
  exact channel_cp_amplified_norm_le E hCP hTP

theorem normalized_psd_amplified_norm_lower (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hCP : channelCompletelyPositive E) (hTP : ∀ Y, trace (E Y) = trace Y)
    (d : ℕ) (X : Matrix (n × Fin d) (n × Fin d) ℂ)
    (hX : X.PosSemidef) (htr : trace X = 1) : 1 ≤ amplifiedTraceNorm E d := by
  have hi : matrixTraceNorm X = 1 := by rw [positive_matrix_trace_norm X hX, htr]; rfl
  have ho : matrixTraceNorm (matrixAmplification E X) = 1 := by
    rw [positive_matrix_trace_norm _ (hCP d X hX), amplification_trace_preserving E hTP, htr]
    rfl
  have hh := trace_operator_action_bound ((matrixAmplification E).restrictScalars ℝ) X
  change matrixTraceNorm (matrixAmplification E X) ≤ amplifiedTraceNorm E d * matrixTraceNorm X at hh
  simpa only [ho, hi, mul_one] using hh

theorem channel_cp_diamond_norm_eq_one [Nonempty n]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hCP : channelCompletelyPositive E) (hTP : ∀ Y, trace (E Y) = trace Y) :
    allFiniteDiamondNorm E = 1 := by
  classical
  let i : n := Classical.choice inferInstance
  let X : Matrix (n × Fin 1) (n × Fin 1) ℂ := diagonal (Pi.single (i, 0) 1)
  have hX : X.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro j
    by_cases hj : j = (i, 0) <;> simp [hj, Pi.single_apply]
  have ht : trace X = 1 := by simp [X, Matrix.trace_diagonal]
  apply le_antisymm (channel_cp_diamond_norm_le_one E hCP hTP)
  exact (normalized_psd_amplified_norm_lower E hCP hTP 1 X hX ht).trans
    (amplified_trace_norm_le_diamond E (channel_cp_diamond_bounded E hCP hTP) 1)

end
end PRA
