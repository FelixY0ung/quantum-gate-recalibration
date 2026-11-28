import PRA.CPTPTraceContraction

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
namespace PRA

section
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem psd_trace_product_nonneg (X M : Matrix n n ℂ)
    (hX : X.PosSemidef) (hM : M.PosSemidef) : 0 ≤ (trace (X*M)).re := by
  rw [hermitian_trace_pair_spectral X M hX.1]
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (hX.eigenvalues_nonneg i)
  have hh := (hM.conjTranspose_mul_mul_same
    (hX.1.eigenvectorUnitary : Matrix n n ℂ)).re_dotProduct_nonneg (Pi.single i 1)
  rw [Matrix.mulVec_single_one, ← Pi.single_star, star_one, single_dotProduct, one_mul] at hh
  exact hh

theorem effect_psd_trace_interval (M X : Matrix n n ℂ)
    (hM : M.PosSemidef) (hI : (1-M).PosSemidef) (hX : X.PosSemidef) :
    0 ≤ (trace (M*X)).re ∧ (trace (M*X)).re ≤ (trace X).re := by
  refine ⟨psd_trace_product_nonneg M X hM hX, ?_⟩
  have hh := psd_trace_product_nonneg (1-M) X hI hX
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at hh
  linarith

theorem matrix_traceless_effect_half (X M : Matrix n n ℂ)
    (hX : X.IsHermitian) (htrace : trace X = 0)
    (hM : M.PosSemidef) (hI : (1-M).PosSemidef) :
    |(trace (M*X)).re| ≤ matrixTraceNorm X/2 := by
  let P := matrixPositivePart X hX
  let N := matrixNegativePart X hX
  have hP := matrix_positive_part_psd X hX
  have hN := matrix_negative_part_psd X hX
  have hbudget := matrix_jordan_trace_budget X hX
  have hzero : (trace P).re-(trace N).re = 0 := by
    have hh := congrArg (fun A : Matrix n n ℂ => (trace A).re) (matrix_jordan_difference X hX)
    simpa only [htrace, Matrix.trace_sub, Complex.sub_re, Complex.zero_re] using hh.symm
  have hp : (trace P).re = matrixTraceNorm X/2 := by dsimp [P] at *; linarith
  have hn : (trace N).re = matrixTraceNorm X/2 := by dsimp [N] at *; linarith
  have hpr := effect_psd_trace_interval M P hM hI hP
  have hnr := effect_psd_trace_interval M N hM hI hN
  have he : (trace (M*X)).re = (trace (M*P)).re-(trace (M*N)).re := by
    conv_lhs => rw [matrix_jordan_difference X hX]
    simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rfl
  rw [he]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem normalized_psd_trace_norm_one (J : Matrix n n ℂ)
    (hJ : J.PosSemidef) (htrace : trace J = 1) : matrixTraceNorm J = 1 := by
  rw [positive_matrix_trace_norm J hJ, htrace, Complex.one_re]

end
end PRA
