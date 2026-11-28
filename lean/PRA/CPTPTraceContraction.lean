import PRA.MatrixJordan

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
namespace PRA

theorem positive_trace_preserving_contraction {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hpos : ∀ Y, Y.PosSemidef → (E Y).PosSemidef)
    (htrace : ∀ Y, trace (E Y) = trace Y)
    (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    matrixTraceNorm (E X) ≤ matrixTraceNorm X := by
  have hp := matrix_positive_part_psd X hX
  have hn := matrix_negative_part_psd X hX
  have he : E X = E (matrixPositivePart X hX)-E (matrixNegativePart X hX) :=
    congrArg E (matrix_jordan_difference X hX) |>.trans (E.map_sub _ _)
  calc
    matrixTraceNorm (E X) = matrixTraceNorm (E (matrixPositivePart X hX)+
        -(E (matrixNegativePart X hX))) := by rw [he, sub_eq_add_neg]
    _ ≤ matrixTraceNorm (E (matrixPositivePart X hX))+
        matrixTraceNorm (-(E (matrixNegativePart X hX))) := matrix_trace_norm_triangle _ _
    _ = (trace (matrixPositivePart X hX)).re+(trace (matrixNegativePart X hX)).re := by
      rw [matrix_trace_norm_neg, positive_matrix_trace_norm _ (hpos _ hp),
        positive_matrix_trace_norm _ (hpos _ hn), htrace, htrace]
    _ = matrixTraceNorm X := matrix_jordan_trace_budget X hX

theorem positive_map_hermiticity {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hpos : ∀ Y, Y.PosSemidef → (E Y).PosSemidef)
    (X : Matrix n n ℂ) (hX : X.IsHermitian) : (E X).IsHermitian := by
  have he : E X = E (matrixPositivePart X hX)-E (matrixNegativePart X hX) :=
    congrArg E (matrix_jordan_difference X hX) |>.trans (E.map_sub _ _)
  rw [he]
  exact (hpos _ (matrix_positive_part_psd X hX)).1.sub
    (hpos _ (matrix_negative_part_psd X hX)).1

noncomputable def matrixAmplification {n m k : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    Matrix (n × k) (n × k) ℂ →ₗ[ℂ] Matrix (m × k) (m × k) ℂ where
  toFun X i j := E (fun a b => X (a,i.2) (b,j.2)) i.1 j.1
  map_add' X Y := by
    ext ⟨i,a⟩ ⟨j,b⟩
    change E ((fun p q => X (p,a) (q,b))+(fun p q => Y (p,a) (q,b))) i j = _
    rw [E.map_add]
    rfl
  map_smul' r X := by
    ext ⟨i,a⟩ ⟨j,b⟩
    change E (r • (fun p q => X (p,a) (q,b))) i j = _
    rw [E.map_smul]
    rfl

theorem amplification_trace_preserving {n m k : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (htrace : ∀ Y, trace (E Y) = trace Y)
    (X : Matrix (n × k) (n × k) ℂ) : trace (matrixAmplification E X) = trace X := by
  calc
    _ = ∑ a : k, trace (E (fun i j => X (i,a) (j,a))) := by
      simp only [Matrix.trace, Matrix.diag, matrixAmplification, LinearMap.coe_mk,
        AddHom.coe_mk, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    _ = ∑ a : k, trace (fun i j => X (i,a) (j,a)) :=
      Finset.sum_congr rfl (fun a _ => htrace _)
    _ = trace X := by
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
      rw [Finset.sum_comm]

theorem completely_positive_amplified_contraction {n m k : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hCP : ∀ Y : Matrix (n × k) (n × k) ℂ,
      Y.PosSemidef → (matrixAmplification E Y).PosSemidef)
    (hTP : ∀ Y, trace (E Y) = trace Y)
    (X : Matrix (n × k) (n × k) ℂ) (hX : X.IsHermitian) :
    matrixTraceNorm (matrixAmplification E X) ≤ matrixTraceNorm X :=
  positive_trace_preserving_contraction (matrixAmplification E) hCP
    (amplification_trace_preserving E hTP) X hX

end PRA
