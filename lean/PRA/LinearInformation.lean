import Mathlib

/-! Exact algebraic statements from V05, sections 3--5.
    Vector spaces are unrestricted; hence these cover the finite real matrices.
    No smoothness, statistical, or quantum-channel claim is inferred here. -/

namespace PRA

section Information
variable {𝕜 E F G : Type*} [Field 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G]

theorem same_diagnostic_iff_kernel (A : E →ₗ[𝕜] F) (B : E →ₗ[𝕜] G) :
    (∀ x y, A x = A y → B x = B y) ↔ LinearMap.ker A ≤ LinearMap.ker B := by
  constructor
  · intro h x hx
    have := h x 0 (by simpa using hx)
    simpa using this
  · intro h x y hxy
    have ha : x - y ∈ LinearMap.ker A := by simp [map_sub, hxy]
    have hb := h ha
    simpa [map_sub, sub_eq_zero] using hb

theorem factorization_iff_kernel (A : E →ₗ[𝕜] F) (B : E →ₗ[𝕜] G) :
    (∃ T : F →ₗ[𝕜] G, B = T.comp A) ↔ LinearMap.ker A ≤ LinearMap.ker B := by
  constructor
  · rintro ⟨T, rfl⟩ x hx
    simp only [LinearMap.mem_ker, LinearMap.comp_apply] at *
    simp [hx]
  · intro h
    let Q := (LinearMap.ker A).liftQ B h
    let T₀ := Q.comp A.quotKerEquivRange.symm.toLinearMap
    obtain ⟨T, hT⟩ := T₀.exists_extend
    refine ⟨T, ?_⟩
    ext x
    have ht := LinearMap.congr_fun hT ⟨A x, LinearMap.mem_range_self A x⟩
    simpa [T₀, Q] using ht.symm

theorem kernel_condition_for_augmented_diagnostic
    {M : E →ₗ[𝕜] F} {B : E →ₗ[𝕜] G} :
    (∀ x, M x = 0 → B x = 0) ↔ LinearMap.ker M ≤ LinearMap.ker B := by
  rfl

end Information

/- A one-row supplemental measurement that has full rank on the chosen
   gate-related coordinate may still alias an unobserved nuisance coordinate.
   This is the explicit two-coordinate counterexample used in section 4. -/
def aliasedMeasurement : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ

def gateResponse : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ

theorem nuisance_aliasing (t : ℝ) (ht : t ≠ 0) :
    aliasedMeasurement (t, 0) = aliasedMeasurement (0, t) ∧
      gateResponse (t, 0) ≠ gateResponse (0, t) := by
  simp [aliasedMeasurement, gateResponse, ht]

end PRA
