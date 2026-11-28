import Mathlib

namespace PRA

/- For an exact truncated SVD, Vt V = I and BN = (U Sigma) Vt.
   The following more general algebraic statement proves the paper's
   deduction from those factors. No SVD algorithm or numerical rank test
   is assumed to establish the range identity. -/
theorem truncated_factor_response
    {E K R F D : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup K] [Module ℝ K] [AddCommGroup R] [Module ℝ R]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup D] [Module ℝ D]
    (A : E →ₗ[ℝ] D) (B : E →ₗ[ℝ] F)
    (N : K →ₗ[ℝ] E) (Nt : E →ₗ[ℝ] K) (V : R →ₗ[ℝ] K)
    (Vt : K →ₗ[ℝ] R) (USigma : R →ₗ[ℝ] F)
    (hAN : A.comp N = 0) (hNtN : Nt.comp N = LinearMap.id)
    (hVtV : Vt.comp V = LinearMap.id)
    (hfactor : B.comp N = USigma.comp Vt) :
    A.comp (N.comp V) = 0 ∧ B.comp (N.comp V) = USigma ∧
      LinearMap.range (B.comp (N.comp V)) =
        LinearMap.range (B.comp (N.comp Nt)) := by
  have hBQ : B.comp (N.comp V) = USigma := by
    rw [← LinearMap.comp_assoc, hfactor, LinearMap.comp_assoc, hVtV,
      LinearMap.comp_id]
  refine ⟨by rw [← LinearMap.comp_assoc, hAN, LinearMap.zero_comp], hBQ, ?_⟩
  apply le_antisymm
  · rintro _ ⟨r, rfl⟩
    refine ⟨N (V r), ?_⟩
    change B (N (Nt (N (V r)))) = B (N (V r))
    have hh := LinearMap.congr_fun hNtN (V r)
    simpa using congrArg (fun w => B (N w)) hh
  · rintro _ ⟨x, rfl⟩
    refine ⟨Vt (Nt x), ?_⟩
    rw [hBQ]
    exact (LinearMap.congr_fun hfactor (Nt x)).symm

theorem truncated_factor_rank
    {E K R F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup K] [Module ℝ K] [AddCommGroup R] [Module ℝ R]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ R]
    (B : E →ₗ[ℝ] F) (N : K →ₗ[ℝ] E) (V : R →ₗ[ℝ] K)
    (USigma : R →ₗ[ℝ] F) (hBQ : B.comp (N.comp V) = USigma)
    (hinj : Function.Injective USigma) :
    Module.finrank ℝ (LinearMap.range (B.comp (N.comp V))) = Module.finrank ℝ R := by
  rw [hBQ]
  exact LinearMap.finrank_range_of_inj hinj

end PRA
