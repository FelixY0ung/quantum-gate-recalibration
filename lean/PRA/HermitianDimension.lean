import Mathlib

namespace PRA

instance hermitian_finite_dimensional (n : Type*) [Fintype n] :
    FiniteDimensional ℝ (selfAdjoint (Matrix n n ℂ)) :=
  inferInstanceAs (FiniteDimensional ℝ (selfAdjoint.submodule ℝ (Matrix n n ℂ)))

instance skew_hermitian_finite_dimensional (n : Type*) [Fintype n] :
    FiniteDimensional ℝ (skewAdjoint (Matrix n n ℂ)) :=
  inferInstanceAs (FiniteDimensional ℝ (skewAdjoint.submodule ℝ (Matrix n n ℂ)))

noncomputable def skewSelfMatrixEquiv (n : Type*) [Fintype n] :
    skewAdjoint (Matrix n n ℂ) ≃ₗ[ℝ] selfAdjoint (Matrix n n ℂ) where
  toFun X := ⟨Complex.I • (X : Matrix n n ℂ), by
    change star (Complex.I • (X : Matrix n n ℂ)) = Complex.I • (X : Matrix n n ℂ)
    rw [star_smul, X.property]
    simp [Complex.star_def]⟩
  invFun X := ⟨(-Complex.I) • (X : Matrix n n ℂ), by
    change star ((-Complex.I) • (X : Matrix n n ℂ)) = -((-Complex.I) • (X : Matrix n n ℂ))
    rw [star_smul, X.property]
    simp [Complex.star_def]⟩
  left_inv X := by
    apply Subtype.ext
    simp [smul_smul, Complex.I_sq]
  right_inv X := by
    apply Subtype.ext
    simp [smul_smul, Complex.I_sq]
  map_add' X Y := by
    apply Subtype.ext
    simp [smul_add]
  map_smul' r X := by
    apply Subtype.ext
    exact smul_comm _ _ _

theorem hermitian_real_dimension (n : Type*) [Fintype n] :
    Module.finrank ℝ (selfAdjoint (Matrix n n ℂ)) = (Fintype.card n)^2 := by
  have hM : Module.finrank ℝ (Matrix n n ℂ) = 2*(Fintype.card n)^2 := by
    rw [Module.finrank_matrix]
    norm_num
    ring
  have hd := (StarModule.decomposeProdAdjoint ℝ (Matrix n n ℂ)).finrank_eq
  have he := (skewSelfMatrixEquiv n).finrank_eq
  rw [Module.finrank_prod, he, hM] at hd
  omega

end PRA
