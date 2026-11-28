import PRA.GaussianMatrixUpdates

open Matrix
namespace PRA

theorem observation_covariance_blocks {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (H : Matrix κ ι ℝ) :
    (Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 H (1 : Matrix κ κ ℝ))*
      (Matrix.fromBlocks P 0 0 R)*
      (Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 H (1 : Matrix κ κ ℝ))ᵀ =
    Matrix.fromBlocks P (P*Hᵀ) (H*P) (H*P*Hᵀ+R) := by
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, Matrix.mul_assoc]

theorem regression_decorrelation_blocks {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : Matrix ι ι ℝ) (B K : Matrix ι κ ℝ) (V : Matrix κ κ ℝ)
    (hV : Vᵀ = V) (hKV : K*V = B) :
    (Matrix.fromBlocks (1 : Matrix ι ι ℝ) (-K) 0 (1 : Matrix κ κ ℝ))*
      (Matrix.fromBlocks P B Bᵀ V)*
      (Matrix.fromBlocks (1 : Matrix ι ι ℝ) (-K) 0 (1 : Matrix κ κ ℝ))ᵀ =
    Matrix.fromBlocks (P-K*Bᵀ) 0 0 V := by
  have ht : V*Kᵀ = Bᵀ := by
    have hh := congrArg Matrix.transpose hKV
    simpa only [Matrix.transpose_mul, hV] using hh
  have hfirst :
      (Matrix.fromBlocks (1 : Matrix ι ι ℝ) (-K) 0 (1 : Matrix κ κ ℝ))*
        (Matrix.fromBlocks P B Bᵀ V) =
      Matrix.fromBlocks (P-K*Bᵀ) 0 Bᵀ V := by
    simp [Matrix.fromBlocks_multiply, Matrix.neg_mul, hKV, sub_eq_add_neg]
  rw [hfirst]
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ht,
    Matrix.mul_neg, sub_eq_add_neg]

noncomputable def innovationCovariance {ι κ : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (H : Matrix κ ι ℝ) := H*P*Hᵀ+R

noncomputable def regressionGain {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (H : Matrix κ ι ℝ) :=
  P*Hᵀ*(innovationCovariance P R H)⁻¹

theorem innovation_covariance_posdef {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (H : Matrix κ ι ℝ)
    (hP : P.PosDef) (hR : R.PosDef) : (innovationCovariance P R H).PosDef := by
  simpa only [innovationCovariance, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.posSemidef_add (hP.posSemidef.mul_mul_conjTranspose_same H) hR

theorem regression_gain_innovation {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (H : Matrix κ ι ℝ)
    (hP : P.PosDef) (hR : R.PosDef) :
    regressionGain P R H*innovationCovariance P R H = P*Hᵀ := by
  letI := (innovation_covariance_posdef P R H hP hR).isUnit.invertible
  exact Matrix.inv_mul_cancel_right_of_invertible _ _

theorem regression_covariance_information {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (H : Matrix κ ι ℝ)
    (hP : P.PosDef) (hR : R.PosDef) :
    P-regressionGain P R H*H*P = (P⁻¹+Hᵀ*R⁻¹*H)⁻¹ := by
  have hh := covariance_information_update P R H hP.isUnit hR.isUnit
    (by simpa only [innovationCovariance, add_comm] using
      (innovation_covariance_posdef P R H hP hR).isUnit)
  simpa only [regressionGain, innovationCovariance, add_comm] using hh.symm

end PRA
