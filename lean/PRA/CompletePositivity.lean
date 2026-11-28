import PRA.AmplificationAssociativity

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
namespace PRA

def channelCompletelyPositive {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : Prop :=
  ∀ d : ℕ, ∀ Y : Matrix (n × Fin d) (n × Fin d) ℂ,
    Y.PosSemidef → (matrixAmplification E Y).PosSemidef

theorem amplification_ancilla_reindex {n m k l : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (e : k ≃ l)
    (X : Matrix (n × k) (n × k) ℂ) :
    matrixAmplification E X =
      (matrixAmplification E (X.submatrix (fun p : n × l => (p.1, e.symm p.2))
        (fun p : n × l => (p.1, e.symm p.2)))).submatrix
          (fun p : m × k => (p.1, e p.2)) (fun p : m × k => (p.1, e p.2)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [matrixAmplification, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.submatrix_apply, Equiv.symm_apply_apply]

theorem channel_cp_amplification_positive {n m k : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hCP : channelCompletelyPositive E)
    (X : Matrix (n × k) (n × k) ℂ) (hX : X.PosSemidef) :
    (matrixAmplification E X).PosSemidef := by
  let e := Fintype.equivFin k
  rw [amplification_ancilla_reindex E e X]
  exact (hCP _ _ (hX.submatrix (fun p : n × Fin (Fintype.card k) =>
    (p.1, e.symm p.2)))).submatrix (fun p : m × k => (p.1, e p.2))

theorem channel_cp_complex_trace_contraction {n m k : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hCP : channelCompletelyPositive E)
    (hTP : ∀ Y, trace (E Y) = trace Y) (X : Matrix (n × k) (n × k) ℂ) :
    matrixTraceNorm (matrixAmplification E X) ≤ matrixTraceNorm X := by
  exact completely_positive_complex_amplified_contraction E
    (channel_cp_amplification_positive E hCP) hTP X

theorem trace_image_operator_norm_le {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E : Matrix n n ℂ →ₗ[ℝ] Matrix m m ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ X, matrixTraceNorm (E X) ≤ C * matrixTraceNorm X) :
    ‖traceImageOperator E‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound (traceImageOperator E) hC
  intro y
  let X := (matrixTraceImageEquiv n).symm y
  have he : y = matrixTraceImageEquiv n X := by simp [X]
  rw [he, trace_image_operator_action]
  exact hb X

theorem channel_cp_amplified_norm_le {n m k : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hCP : channelCompletelyPositive E)
    (hTP : ∀ Y, trace (E Y) = trace Y) :
    ‖traceImageOperator ((matrixAmplification (k := k) E).restrictScalars ℝ)‖ ≤ 1 := by
  apply trace_image_operator_norm_le _ 1 (by norm_num)
  intro X
  simpa only [one_mul] using channel_cp_complex_trace_contraction E hCP hTP X

end PRA
