import PRA.GaussianOrthogonalInformation

open MeasureTheory Matrix
namespace PRA

theorem positive_block_lower_right {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (J : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (hJ : J.PosDef) : J.toBlocks₂₂.PosDef := by
  refine ⟨hJ.isHermitian.submatrix Sum.inr,?_⟩
  intro x hx
  have hpad : Sum.elim (0 : ι → ℝ) x ≠ (0 : ι ⊕ κ → ℝ) := by
    intro hz
    apply hx
    funext i
    exact congrArg (fun v : ι ⊕ κ → ℝ => v (Sum.inr i)) hz
  have hh := hJ.2 (Sum.elim 0 x) hpad
  simpa only [star_trivial,dotProduct,Matrix.mulVec,Matrix.toBlocks₂₂,Matrix.submatrix,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,zero_mul,mul_zero,
    Finset.sum_const_zero,zero_add,add_zero,Finset.mul_sum] using hh

theorem gaussian_precision_schur_marginal {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (mu : Measure Ω) (X : Ω → ι ⊕ κ → ℝ) (m : ι ⊕ κ → ℝ)
    (J : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (hJ : J.PosDef)
    (h : GaussianProjections mu X m J⁻¹) :
    GaussianProjections mu (fun w i => X w (Sum.inl i)) (fun i => m (Sum.inl i))
      (J.toBlocks₁₁-J.toBlocks₁₂*J.toBlocks₂₂⁻¹*J.toBlocks₂₁)⁻¹ := by
  letI := (positive_block_lower_right J hJ).isUnit.invertible
  have hbloc : (Matrix.fromBlocks J.toBlocks₁₁ J.toBlocks₁₂ J.toBlocks₂₁ J.toBlocks₂₂).PosDef := by
    rw [Matrix.fromBlocks_toBlocks]
    exact hJ
  letI := hbloc.isUnit.invertible
  exact gaussian_schur_marginal mu X m J.toBlocks₁₁ J.toBlocks₁₂ J.toBlocks₂₁ J.toBlocks₂₂
    (by simpa only [Matrix.fromBlocks_toBlocks] using h)

theorem gaussian_orthogonal_schur_marginal {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (mu : Measure Ω) (X : Ω → ι ⊕ κ → ℝ) (m : ι ⊕ κ → ℝ)
    (P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (hP : P.PosDef)
    (h : GaussianProjections mu X m P)
    (O : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (hO : Oᵀ*O = 1) :
    let J := Oᵀ*P⁻¹*O
    GaussianProjections mu (fun w i => (Oᵀ*ᵥX w) (Sum.inl i))
      (fun i => (Oᵀ*ᵥm) (Sum.inl i))
      (J.toBlocks₁₁-J.toBlocks₁₂*J.toBlocks₂₂⁻¹*J.toBlocks₂₁)⁻¹ := by
  exact gaussian_precision_schur_marginal mu (fun w => Oᵀ*ᵥX w) (Oᵀ*ᵥm) _
    (orthogonal_precision_posdef P hP O hO) (gaussian_orthogonal_information mu X m P hP h O hO)

end PRA
