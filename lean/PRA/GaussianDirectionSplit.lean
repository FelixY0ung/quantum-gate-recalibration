import PRA.GaussianLinearImage
import PRA.GaussianDiagonalBlocks

open MeasureTheory ProbabilityTheory Matrix
namespace PRA

def directionRow {ι : Type*} (q : ι → ℝ) : Matrix Unit ι ℝ := fun _ i => q i

noncomputable def directionResidual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) : Matrix ι ι ℝ := 1-(directionRow q)ᵀ*directionRow q

theorem direction_row_unit {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (hq : dotProduct q q = 1) : directionRow q*(directionRow q)ᵀ = 1 := by
  ext i j
  cases i
  cases j
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, directionRow,
    Matrix.one_apply_eq, dotProduct] using hq

theorem direction_residual_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) : (directionResidual q)ᵀ = directionResidual q := by
  simp [directionResidual, Matrix.transpose_mul]

theorem direction_row_residual_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq : dotProduct q q = 1) :
    directionRow q*directionResidual q = 0 := by
  simp only [directionResidual, Matrix.mul_sub, Matrix.mul_one]
  rw [← Matrix.mul_assoc, direction_row_unit q hq, Matrix.one_mul, sub_self]

theorem direction_residual_row_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq : dotProduct q q = 1) :
    directionResidual q*(directionRow q)ᵀ = 0 := by
  have hh := congrArg Matrix.transpose (direction_row_residual_zero q hq)
  simpa only [Matrix.transpose_mul, direction_residual_transpose, Matrix.transpose_zero] using hh

theorem direction_residual_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq : dotProduct q q = 1) :
    directionResidual q*(directionResidual q)ᵀ = directionResidual q := by
  rw [direction_residual_transpose]
  calc
    _ = directionResidual q*(1-(directionRow q)ᵀ*directionRow q) := rfl
    _ = directionResidual q := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        direction_residual_row_zero q hq, Matrix.zero_mul, sub_zero]

theorem direction_row_mulVec {ι : Type*} [Fintype ι] (q x : ι → ℝ) :
    directionRow q*ᵥx = fun _ => dotProduct q x := rfl

theorem direction_transpose_scalar {ι : Type*} [Fintype ι] (q : ι → ℝ) (a : ℝ) :
    (directionRow q)ᵀ*ᵥ(fun _ => a) = a • q := by
  ext i
  simp [Matrix.mulVec, dotProduct, directionRow, mul_comm]

theorem direction_residual_q {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq : dotProduct q q = 1) : directionResidual q*ᵥq = 0 := by
  rw [directionResidual, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    direction_row_mulVec, hq, direction_transpose_scalar, one_smul, sub_self]

theorem direction_reconstruction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q x : ι → ℝ) : x = directionResidual q*ᵥx+(dotProduct q x) • q := by
  rw [directionResidual, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    direction_row_mulVec, direction_transpose_scalar]
  abel

theorem gaussian_direction_joint {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι]
    (mu : Measure Ω) (X : Ω → ι → ℝ) (q : ι → ℝ) (a : ℝ)
    (hq : dotProduct q q = 1) (h : GaussianProjections mu X (a • q) 1) :
    GaussianProjections mu
      (fun w => Sum.elim (fun _ : Unit => dotProduct q (X w)) (directionResidual q*ᵥX w))
      (Sum.elim (fun _ : Unit => a) 0)
      (Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 (directionResidual q)) := by
  let A := Matrix.fromRows (directionRow q) (directionResidual q)
  have hc : A*(1 : Matrix ι ι ℝ)*Aᵀ =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 (directionResidual q) := by
    simp only [A, Matrix.mul_one, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols]
    rw [direction_row_unit q hq, direction_residual_transpose,
      direction_row_residual_zero q hq, direction_residual_row_zero q hq]
    have hidem : directionResidual q*directionResidual q = directionResidual q := by
      simpa only [direction_residual_transpose] using direction_residual_idempotent q hq
    rw [hidem]
  have hm : A*ᵥ(a • q) = Sum.elim (fun _ : Unit => a) 0 := by
    simp only [A, Matrix.fromRows_mulVec, Matrix.mulVec_smul, direction_row_mulVec,
      hq, direction_residual_q q hq, smul_zero]
    ext i
    cases i <;> simp
  have hl := gaussian_linear_image mu X (a • q) 1 h A
  rw [hm,hc] at hl
  simpa only [A, Matrix.fromRows_mulVec, direction_row_mulVec] using hl

theorem gaussian_direction_decomposition {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι]
    (mu : Measure Ω) [IsProbabilityMeasure mu] (X : Ω → ι → ℝ) (hXm : Measurable X)
    (q : ι → ℝ) (a : ℝ) (hq : dotProduct q q = 1)
    (h : GaussianProjections mu X (a • q) 1) :
    mu.map (fun w => dotProduct q (X w)) = gaussianReal a 1 ∧
    GaussianProjections mu (fun w => directionResidual q*ᵥX w) 0 (directionResidual q) ∧
    IndepFun (fun w => dotProduct q (X w)) (fun w => directionResidual q*ᵥX w) mu := by
  have hj := gaussian_direction_joint mu X q a hq h
  have hm := gaussian_diagonal_block_marginals mu _ _ _ _ _ _ hj
  have hi := gaussian_diagonal_blocks_independent mu _ _
    (by fun_prop) (by fun_prop) _ _ _ _ hj
  refine ⟨?_,hm.2,?_⟩
  · have hh := hm.1.law (fun _ => 1)
    simpa [Fintype.sum_unique] using hh
  · exact hi.comp (measurable_pi_apply ()) measurable_id

end PRA
