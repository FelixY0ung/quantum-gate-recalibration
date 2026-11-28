import PRA.HermitianDimension

open Matrix
namespace PRA

noncomputable def matrixPartialTrace (n : Type*) [Fintype n] :
    Matrix (n × n) (n × n) ℂ →ₗ[ℝ] Matrix n n ℂ where
  toFun X i j := ∑ a, X (a,i) (a,j)
  map_add' X Y := by ext i j; simp [Finset.sum_add_distrib]
  map_smul' r X := by ext i j; simp [Finset.smul_sum]

theorem matrix_partial_trace_star (n : Type*) [Fintype n]
    (X : Matrix (n × n) (n × n) ℂ) :
    matrixPartialTrace n (star X) = star (matrixPartialTrace n X) := by
  ext i j
  change (∑ a, star (X (a,j) (a,i))) = star (∑ a, X (a,j) (a,i))
  exact (map_sum (starAddEquiv : ℂ ≃+ ℂ) _ _).symm

noncomputable def hermitianPartialTrace (n : Type*) [Fintype n] :
    selfAdjoint (Matrix (n × n) (n × n) ℂ) →ₗ[ℝ] selfAdjoint (Matrix n n ℂ) where
  toFun X := ⟨matrixPartialTrace n X, by
    change star (matrixPartialTrace n X) = matrixPartialTrace n X
    rw [← matrix_partial_trace_star, X.property]⟩
  map_add' X Y := by apply Subtype.ext; exact (matrixPartialTrace n).map_add _ _
  map_smul' r X := by apply Subtype.ext; exact (matrixPartialTrace n).map_smul _ _

noncomputable def matrixTraceSection (n : Type*) [Fintype n] [DecidableEq n] (e : n) :
    Matrix n n ℂ →ₗ[ℝ] Matrix (n × n) (n × n) ℂ where
  toFun X i j := if i.1=e ∧ j.1=e then X i.2 j.2 else 0
  map_add' X Y := by ext i j; dsimp; split_ifs <;> simp
  map_smul' r X := by ext i j; dsimp; split_ifs <;> simp

theorem matrix_trace_section_star (n : Type*) [Fintype n] [DecidableEq n] (e : n)
    (X : Matrix n n ℂ) :
    matrixTraceSection n e (star X) = star (matrixTraceSection n e X) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  change (if a=e ∧ b=e then star (X j i) else 0) =
    star (if b=e ∧ a=e then X j i else 0)
  by_cases ha : a=e <;> by_cases hb : b=e <;> simp [ha, hb]

theorem partial_trace_section_identity (n : Type*) [Fintype n] [DecidableEq n]
    (e : n) (X : Matrix n n ℂ) :
    matrixPartialTrace n (matrixTraceSection n e X) = X := by
  ext i j
  simp [matrixPartialTrace, matrixTraceSection]

theorem hermitian_partial_trace_surjective (n : Type*) [Fintype n] [Nonempty n] :
    Function.Surjective (hermitianPartialTrace n) := by
  classical
  intro X
  let e : n := Classical.choice inferInstance
  refine ⟨⟨matrixTraceSection n e X, ?_⟩, ?_⟩
  · change star (matrixTraceSection n e X) = matrixTraceSection n e X
    rw [← matrix_trace_section_star, X.property]
  · apply Subtype.ext
    exact partial_trace_section_identity n e X

theorem choi_tangent_real_dimension (n : Type*) [Fintype n] [Nonempty n] :
    Module.finrank ℝ (LinearMap.ker (hermitianPartialTrace n)) =
      (Fintype.card n)^4-(Fintype.card n)^2 := by
  have hr := LinearMap.finrank_range_add_finrank_ker (hermitianPartialTrace n)
  have hs : LinearMap.range (hermitianPartialTrace n) = ⊤ :=
    LinearMap.range_eq_top.2 (hermitian_partial_trace_surjective n)
  rw [hs, finrank_top, hermitian_real_dimension,
    hermitian_real_dimension, Fintype.card_prod] at hr
  have he : (Fintype.card n*Fintype.card n)^2 = (Fintype.card n)^4 := by ring
  rw [he] at hr
  omega

end PRA
