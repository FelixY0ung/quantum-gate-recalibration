import PRA.GaussianCoordinateSchur
import PRA.GaussianRegressionLaw

open MeasureTheory ProbabilityTheory Matrix
namespace PRA

theorem joint_gaussian_block_conditioning {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) (hXm : Measurable X) (hYm : Measurable Y)
    (m : ι → ℝ) (n : κ → ℝ) (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (D : Matrix κ κ ℝ) (hD : D.PosDef)
    (h : GaussianProjections mu (fun w => Sum.elim (X w) (Y w)) (Sum.elim m n)
      (Matrix.fromBlocks A B Bᵀ D)) :
    ∀ᵐ y ∂mu.map Y, GaussianProjections (condDistrib X Y mu y) id
      (m+(B*D⁻¹)*ᵥ(y-n)) (A-B*D⁻¹*Bᵀ) := by
  let K := B*D⁻¹
  let Z := fun w => X w-K*ᵥY w
  letI := hD.isUnit.invertible
  have hKV : K*D = B := Matrix.inv_mul_cancel_right_of_invertible D B
  have hDt : Dᵀ = D := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hD.isHermitian
  have hj := gaussian_linear_image mu _ _ _ h
    (Matrix.fromBlocks (1 : Matrix ι ι ℝ) (-K) 0 (1 : Matrix κ κ ℝ))
  rw [regression_decorrelation_blocks A B K D hDt hKV] at hj
  simp only [residual_vector_blocks] at hj
  have hZm : Measurable Z := by dsimp [Z]; fun_prop
  have hmarg := gaussian_diagonal_block_marginals mu Z Y (m-K*ᵥn) n (A-K*Bᵀ) D hj
  have hi := gaussian_diagonal_blocks_independent mu Z Y hZm hYm (m-K*ᵥn) n (A-K*Bᵀ) D hj
  have hc := conditional_shift_of_independence mu X Z Y K hXm hZm hYm hi.symm
    (fun w => by dsimp [Z]; abel)
  haveI : IsProbabilityMeasure (mu.map Z) := isProbabilityMeasure_map hZm.aemeasurable
  filter_upwards [hc] with y hy
  rw [← hy,shifted_residual_kernel_apply]
  have ht := gaussian_translated_law (mu.map Z) (m-K*ᵥn) (K*ᵥy) (A-K*Bᵀ)
    (gaussian_vector_map_law mu Z hZm _ _ hmarg.1)
  have he : m-K*ᵥn+K*ᵥy = m+K*ᵥ(y-n) := by rw [Matrix.mulVec_sub]; abel
  simpa only [he,K] using ht

theorem positive_block_upper_left {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (J : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (hJ : J.PosDef) : J.toBlocks₁₁.PosDef := by
  refine ⟨hJ.isHermitian.submatrix Sum.inl,?_⟩
  intro x hx
  have hpad : Sum.elim x (0 : κ → ℝ) ≠ (0 : ι ⊕ κ → ℝ) := by
    intro hz
    apply hx
    funext i
    exact congrArg (fun v : ι ⊕ κ → ℝ => v (Sum.inl i)) hz
  have hh := hJ.2 (Sum.elim x 0) hpad
  simpa only [star_trivial,dotProduct,Matrix.mulVec,Matrix.toBlocks₁₁,Matrix.submatrix,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,zero_mul,mul_zero,
    Finset.sum_const_zero,zero_add,add_zero,Finset.mul_sum] using hh

theorem inverse_covariance_schur {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (J : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (hJ : J.PosDef) :
    (J⁻¹).toBlocks₁₁-(J⁻¹).toBlocks₁₂*(J⁻¹).toBlocks₂₂⁻¹*(J⁻¹).toBlocks₂₁ = J.toBlocks₁₁⁻¹ := by
  let C := J⁻¹
  let Q := C.toBlocks₁₁-C.toBlocks₁₂*C.toBlocks₂₂⁻¹*C.toBlocks₂₁
  have hC : C.PosDef := hJ.inv
  letI := (positive_block_lower_right C hC).isUnit.invertible
  have hbloc : (Matrix.fromBlocks C.toBlocks₁₁ C.toBlocks₁₂ C.toBlocks₂₁ C.toBlocks₂₂).PosDef := by
    rw [Matrix.fromBlocks_toBlocks]
    exact hC
  letI := hbloc.isUnit.invertible
  have hh := schur_marginal_covariance C.toBlocks₁₁ C.toBlocks₁₂ C.toBlocks₂₁ C.toBlocks₂₂
  rw [Matrix.fromBlocks_toBlocks] at hh
  letI := hJ.isUnit.invertible
  have he : J.toBlocks₁₁ = Q⁻¹ := by
    simpa only [C,Q,Matrix.inv_inv_of_invertible,Matrix.toBlocks₁₁] using hh
  have hQu : IsUnit Q := isUnit_nonsing_inv_iff.1
    (by rw [← he]; exact (positive_block_upper_left J hJ).isUnit)
  letI := hQu.invertible
  change Q = J.toBlocks₁₁⁻¹
  rw [he,Matrix.inv_inv_of_invertible]

theorem gaussian_precision_block_conditional {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (X : Ω → ι ⊕ κ → ℝ) (hXm : Measurable X) (m : ι ⊕ κ → ℝ)
    (J : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (hJ : J.PosDef)
    (h : GaussianProjections mu X m J⁻¹) :
    ∀ᵐ y ∂mu.map (fun w i => X w (Sum.inr i)),
      GaussianProjections
        (condDistrib (fun w i => X w (Sum.inl i)) (fun w i => X w (Sum.inr i)) mu y) id
        ((fun i => m (Sum.inl i))+((J⁻¹).toBlocks₁₂*(J⁻¹).toBlocks₂₂⁻¹)*ᵥ
          (y-(fun i => m (Sum.inr i)))) J.toBlocks₁₁⁻¹ := by
  have hC := hJ.inv
  have hCt : (J⁻¹)ᵀ = J⁻¹ := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian
  have hBt : ((J⁻¹).toBlocks₁₂)ᵀ = (J⁻¹).toBlocks₂₁ := by
    ext i j
    exact congrArg (fun M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ => M (Sum.inr i) (Sum.inl j)) hCt
  have hj : GaussianProjections mu
      (fun w => Sum.elim (fun i => X w (Sum.inl i)) (fun i => X w (Sum.inr i)))
      (Sum.elim (fun i => m (Sum.inl i)) (fun i => m (Sum.inr i)))
      (Matrix.fromBlocks (J⁻¹).toBlocks₁₁ (J⁻¹).toBlocks₁₂ ((J⁻¹).toBlocks₁₂)ᵀ (J⁻¹).toBlocks₂₂) := by
    rw [hBt,Matrix.fromBlocks_toBlocks]
    have hobs : (fun w => Sum.elim (fun i => X w (Sum.inl i))
        (fun i => X w (Sum.inr i))) = X := by
      funext w i
      cases i <;> rfl
    have hmean : Sum.elim (fun i => m (Sum.inl i)) (fun i => m (Sum.inr i)) = m := by
      funext i
      cases i <;> rfl
    rwa [hobs,hmean]
  have hc := joint_gaussian_block_conditioning mu _ _ (by fun_prop) (by fun_prop) _ _
    (J⁻¹).toBlocks₁₁ (J⁻¹).toBlocks₁₂ (J⁻¹).toBlocks₂₂ (positive_block_lower_right _ hC) hj
  simpa only [hBt,inverse_covariance_schur J hJ] using hc

end PRA
