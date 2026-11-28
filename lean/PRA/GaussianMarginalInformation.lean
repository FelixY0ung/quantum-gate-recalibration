import PRA.GaussianPosterior

open MeasureTheory ProbabilityTheory Matrix
namespace PRA

theorem gaussian_marginal_inl {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (mu : Measure Ω) (X : Ω → ι ⊕ κ → ℝ) (m : ι ⊕ κ → ℝ)
    (P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (h : GaussianProjections mu X m P) :
    GaussianProjections mu (fun w i => X w (Sum.inl i)) (fun i => m (Sum.inl i))
      (P.submatrix Sum.inl Sum.inl) := by
  refine ⟨fun i j => h.symmetric _ _, ?_, ?_⟩
  · intro a
    simpa [Fintype.sum_sum_type, Matrix.submatrix] using h.nonnegative (Sum.elim a 0)
  · intro a
    simpa [Fintype.sum_sum_type, Matrix.submatrix] using h.law (Sum.elim a 0)

theorem gaussian_schur_marginal {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (mu : Measure Ω) (X : Ω → ι ⊕ κ → ℝ) (m : ι ⊕ κ → ℝ)
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ)
    [Invertible D] [Invertible (Matrix.fromBlocks A B C D)]
    (h : GaussianProjections mu X m (Matrix.fromBlocks A B C D)⁻¹) :
    GaussianProjections mu (fun w i => X w (Sum.inl i)) (fun i => m (Sum.inl i))
      (A-B*D⁻¹*C)⁻¹ := by
  simpa only [schur_marginal_covariance] using gaussian_marginal_inl mu X m _ h

theorem posterior_precision_posdef {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (H : Matrix κ ι ℝ)
    (hP : P.PosDef) (hR : R.PosDef) : (P⁻¹+Hᵀ*R⁻¹*H).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    hP.inv.add_posSemidef (hR.inv.posSemidef.mul_mul_conjTranspose_same Hᵀ)

theorem posterior_information_mean_update {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (H : Matrix κ ι ℝ)
    (hP : P.PosDef) (hR : R.PosDef) (m : ι → ℝ) (y : κ → ℝ) :
    ((P⁻¹+Hᵀ*R⁻¹*H)⁻¹)⁻¹*ᵥ(m+regressionGain P R H*ᵥ(y-H*ᵥm)) =
      P⁻¹*ᵥm+(Hᵀ*R⁻¹)*ᵥy := by
  let J := P⁻¹+Hᵀ*R⁻¹*H
  letI := (posterior_precision_posdef P R H hP hR).isUnit.invertible
  have hJK : J*regressionGain P R H = Hᵀ*R⁻¹ := by
    rw [regression_gain_information P R H hP hR]
    change J*(J⁻¹*Hᵀ*R⁻¹) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_inv_of_invertible, Matrix.one_mul]
  rw [Matrix.inv_inv_of_invertible, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    hJK, Matrix.mulVec_sub]
  change J*ᵥm+((Hᵀ*R⁻¹)*ᵥy-(Hᵀ*R⁻¹)*ᵥ(H*ᵥm)) = _
  dsimp only [J]
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
  abel

end PRA
