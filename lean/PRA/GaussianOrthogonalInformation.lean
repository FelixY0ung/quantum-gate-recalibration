import PRA.GaussianMarginalInformation
import PRA.GaussianLinearImage

open MeasureTheory Matrix
namespace PRA

theorem orthogonal_covariance_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hP : P.PosDef) (O : Matrix ι ι ℝ) (hO : Oᵀ*O = 1) :
    (Oᵀ*P⁻¹*O)⁻¹ = Oᵀ*P*O := by
  letI := hP.isUnit.invertible
  have hOO : O*Oᵀ = 1 := Matrix.mul_eq_one_comm.1 hO
  apply Matrix.inv_eq_right_inv
  calc
    _ = Oᵀ*P⁻¹*(O*Oᵀ)*P*O := by noncomm_ring
    _ = 1 := by
      rw [hOO,Matrix.mul_one]
      simpa only [Matrix.mul_assoc,Matrix.inv_mul_cancel_left_of_invertible,Matrix.mul_one] using hO

theorem orthogonal_precision_posdef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hP : P.PosDef) (O : Matrix ι ι ℝ) (hO : Oᵀ*O = 1) :
    (Oᵀ*P⁻¹*O).PosDef := by
  letI := Matrix.invertibleOfLeftInverse O Oᵀ hO
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hP.inv.conjTranspose_mul_mul_same (B := O) (Matrix.mulVec_injective_of_invertible O)

theorem gaussian_orthogonal_information {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι]
    (mu : Measure Ω) (X : Ω → ι → ℝ) (m : ι → ℝ) (P : Matrix ι ι ℝ)
    (hP : P.PosDef) (h : GaussianProjections mu X m P)
    (O : Matrix ι ι ℝ) (hO : Oᵀ*O = 1) :
    GaussianProjections mu (fun w => Oᵀ*ᵥX w) (Oᵀ*ᵥm) (Oᵀ*P⁻¹*O)⁻¹ := by
  rw [orthogonal_covariance_inverse P hP O hO]
  simpa only [Matrix.transpose_transpose] using gaussian_linear_image mu X m P h Oᵀ

end PRA
