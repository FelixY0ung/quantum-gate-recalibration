import PRA.LinearInformation

namespace PRA

section Dimension
variable {𝕜 E F G : Type*} [Field 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

/- Each scalar observation contributes at most one dimension. Here F is the
   entire supplemental observation space on the original diagnostic kernel. -/
theorem supplemental_dimension_lower_bound (M : E →ₗ[𝕜] F) (B : E →ₗ[𝕜] G)
    (h : LinearMap.ker M ≤ LinearMap.ker B) :
    Module.finrank 𝕜 (LinearMap.range B) ≤ Module.finrank 𝕜 F := by
  have hM := M.finrank_range_add_finrank_ker
  have hB := B.finrank_range_add_finrank_ker
  have hker := Submodule.finrank_mono h
  have hrange := (LinearMap.range M).finrank_le
  omega

omit [FiniteDimensional 𝕜 F] in
theorem finite_menu_rank_iff (M : E →ₗ[𝕜] F) (B : E →ₗ[𝕜] G) :
    Module.finrank 𝕜 (LinearMap.range (M.prod B)) =
      Module.finrank 𝕜 (LinearMap.range M) ↔
    LinearMap.ker M ≤ LinearMap.ker B := by
  have hP := (M.prod B).finrank_range_add_finrank_ker
  have hM := M.finrank_range_add_finrank_ker
  rw [LinearMap.ker_prod] at hP
  constructor
  · intro heq
    have hdim : Module.finrank 𝕜 ↥(LinearMap.ker M ⊓ LinearMap.ker B : Submodule 𝕜 E) =
        Module.finrank 𝕜 (LinearMap.ker M) := by omega
    have hinf := Submodule.eq_of_le_of_finrank_eq inf_le_left hdim
    exact inf_eq_left.mp hinf
  · intro h
    rw [inf_eq_left.mpr h] at hP
    omega

end Dimension

section Attainment
variable {𝕜 E F G : Type*} [Field 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G]

/- Ideal arbitrary linear observations attain the lower bound: their codomain
   is exactly the image of the gate map restricted to the diagnostic kernel.
   This does not assert attainability in a physical finite circuit library. -/
theorem ideal_completion_attainable (A : E →ₗ[𝕜] F) (B : E →ₗ[𝕜] G) :
    ∃ M : E →ₗ[𝕜] LinearMap.range (B.comp (LinearMap.ker A).subtype),
      LinearMap.ker (A.prod M) ≤ LinearMap.ker B := by
  let B₀ := B.comp (LinearMap.ker A).subtype
  obtain ⟨M, hM⟩ := B₀.rangeRestrict.exists_extend
  refine ⟨M, ?_⟩
  intro x hx
  have hxA : A x = 0 := congrArg Prod.fst hx
  have hxM : M x = 0 := congrArg Prod.snd hx
  have h := LinearMap.congr_fun hM ⟨x, hxA⟩
  have hval := congrArg Subtype.val h
  simpa [B₀, hxM] using hval.symm

/- Linear local repairability without saturation. E may itself be the
   declared drift subspace, so the statement covers restriction to X. -/
theorem linear_repairability_iff
    {U : Type*} [AddCommGroup U] [Module 𝕜 U]
    (H : E →ₗ[𝕜] F) (B : E →ₗ[𝕜] G) (C : U →ₗ[𝕜] G) :
    (∃ K : F →ₗ[𝕜] U, B = C.comp (K.comp H)) ↔
      LinearMap.ker H ≤ LinearMap.ker B ∧ LinearMap.range B ≤ LinearMap.range C := by
  constructor
  · rintro ⟨K, rfl⟩
    constructor
    · intro x hx
      simp only [LinearMap.mem_ker, LinearMap.comp_apply] at *
      simp [hx]
    · rintro _ ⟨x, rfl⟩
      exact ⟨K (H x), rfl⟩
  · rintro ⟨hker, hrange⟩
    let B' : E →ₗ[𝕜] LinearMap.range C := B.codRestrict (LinearMap.range C)
      (fun x => hrange (LinearMap.mem_range_self B x))
    have hker' : LinearMap.ker H ≤ LinearMap.ker B' := by
      intro x hx
      apply Subtype.ext
      exact hker hx
    obtain ⟨T, hT⟩ := (factorization_iff_kernel H B').2 hker'
    obtain ⟨L, hL⟩ := C.rangeRestrict.exists_rightInverse_of_surjective C.range_rangeRestrict
    refine ⟨L.comp T, ?_⟩
    ext x
    have hl := congrArg Subtype.val (LinearMap.congr_fun hL (T (H x)))
    have ht := congrArg Subtype.val (LinearMap.congr_fun hT x)
    exact ht.trans hl.symm

end Attainment
end PRA
