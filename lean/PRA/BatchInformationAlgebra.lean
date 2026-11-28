import PRA.BlockGaussianFamily
import PRA.GaussianMarginalInformation

open Matrix
namespace PRA

def stackedResponse {J ι : Type*} {κ : J → Type*}
    (H : ∀ j, Matrix (κ j) ι ℝ) : Matrix (Σ j, κ j) ι ℝ := fun p i => H p.1 p.2 i

def stackedData {J : Type*} {κ : J → Type*}
    (d : ∀ j, κ j → ℝ) : (Σ j, κ j) → ℝ := fun p => d p.1 p.2

theorem block_diagonal_stacked_mul {J ι : Type*} [Fintype J] [DecidableEq J]
    {κ : J → Type*} [∀ j, Fintype (κ j)]
    (R : ∀ j, Matrix (κ j) (κ j) ℝ) (H : ∀ j, Matrix (κ j) ι ℝ) :
    Matrix.blockDiagonal' R*stackedResponse H = stackedResponse (fun j => R j*H j) := by
  ext ⟨j,i⟩ k
  simp only [Matrix.mul_apply,Fintype.sum_sigma]
  rw [Fintype.sum_eq_single j]
  · simp only [Matrix.blockDiagonal'_apply_eq,stackedResponse]
    rfl
  · intro l hl
    apply Finset.sum_eq_zero
    intro n _
    rw [Matrix.blockDiagonal'_apply_ne R i n hl.symm,zero_mul]

theorem block_diagonal_stacked_mulVec {J : Type*} [Fintype J] [DecidableEq J]
    {κ : J → Type*} [∀ j, Fintype (κ j)]
    (R : ∀ j, Matrix (κ j) (κ j) ℝ) (d : ∀ j, κ j → ℝ) :
    Matrix.blockDiagonal' R*ᵥstackedData d = stackedData (fun j => R j*ᵥd j) := by
  ext ⟨j,i⟩
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sigma]
  rw [Fintype.sum_eq_single j]
  · simp only [Matrix.blockDiagonal'_apply_eq,stackedData]
    rfl
  · intro l hl
    apply Finset.sum_eq_zero
    intro n _
    rw [Matrix.blockDiagonal'_apply_ne R i n hl.symm,zero_mul]

theorem stacked_transpose_mulVec {J ι : Type*} [Fintype J]
    {κ : J → Type*} [∀ j, Fintype (κ j)]
    (H : ∀ j, Matrix (κ j) ι ℝ) (d : ∀ j, κ j → ℝ) :
    (stackedResponse H)ᵀ*ᵥstackedData d = ∑ j, (H j)ᵀ*ᵥd j := by
  ext i
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sigma,Matrix.transpose_apply,
    stackedResponse,stackedData,Finset.sum_apply]

theorem block_diagonal_posdef {J : Type*} [Fintype J] [DecidableEq J]
    {κ : J → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    (R : ∀ j, Matrix (κ j) (κ j) ℝ) (hR : ∀ j, (R j).PosDef) :
    (Matrix.blockDiagonal' R).PosDef := by
  refine ⟨?_,?_⟩
  · change (Matrix.blockDiagonal' R)ᴴ = Matrix.blockDiagonal' R
    rw [Matrix.blockDiagonal'_conjTranspose]
    exact congrArg Matrix.blockDiagonal' (funext (fun j => (hR j).isHermitian))
  · intro x hx
    rw [star_trivial,← covariance_quadratic_dot,block_diagonal_quadratic]
    apply Finset.sum_pos'
    · intro j _
      simpa only [star_trivial,← covariance_quadratic_dot] using
        (hR j).posSemidef.2 (fun i => x ⟨j,i⟩)
    · obtain ⟨⟨j,i⟩,hi⟩ := Function.ne_iff.mp hx
      refine ⟨j,Finset.mem_univ j,?_⟩
      have hn : (fun k => x ⟨j,k⟩) ≠ 0 := by
        intro hz
        exact hi (congrArg (fun f : κ j → ℝ => f i) hz)
      simpa only [star_trivial,← covariance_quadratic_dot] using (hR j).2 _ hn

theorem block_diagonal_inverse {J : Type*} [Fintype J] [DecidableEq J]
    {κ : J → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    (R : ∀ j, Matrix (κ j) (κ j) ℝ) (hR : ∀ j, (R j).PosDef) :
    (Matrix.blockDiagonal' R)⁻¹ = Matrix.blockDiagonal' (fun j => (R j)⁻¹) := by
  letI : ∀ j, Invertible (R j) := fun j => (hR j).isUnit.invertible
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.blockDiagonal'_mul]
  simp only [Matrix.mul_inv_of_invertible]
  exact Matrix.blockDiagonal'_one

theorem stacked_information_precision {J ι : Type*} [Fintype J] [DecidableEq J]
    {κ : J → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    (R : ∀ j, Matrix (κ j) (κ j) ℝ) (hR : ∀ j, (R j).PosDef)
    (H : ∀ j, Matrix (κ j) ι ℝ) :
    (stackedResponse H)ᵀ*(Matrix.blockDiagonal' R)⁻¹*stackedResponse H =
      ∑ j, (H j)ᵀ*(R j)⁻¹*H j := by
  rw [block_diagonal_inverse R hR,Matrix.mul_assoc,block_diagonal_stacked_mul]
  ext i k
  simp only [Matrix.mul_apply,Matrix.transpose_apply,stackedResponse,Fintype.sum_sigma,
    Finset.sum_apply,Matrix.sum_apply,Matrix.mul_assoc]

theorem stacked_information_vector {J ι : Type*} [Fintype J] [DecidableEq J]
    {κ : J → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    (R : ∀ j, Matrix (κ j) (κ j) ℝ) (hR : ∀ j, (R j).PosDef)
    (H : ∀ j, Matrix (κ j) ι ℝ) (d : ∀ j, κ j → ℝ) :
    ((stackedResponse H)ᵀ*(Matrix.blockDiagonal' R)⁻¹)*ᵥstackedData d =
      ∑ j, ((H j)ᵀ*(R j)⁻¹)*ᵥd j := by
  rw [block_diagonal_inverse R hR,← Matrix.mulVec_mulVec,
    block_diagonal_stacked_mulVec,stacked_transpose_mulVec]
  simp only [Matrix.mulVec_mulVec]

end PRA
