import PRA.ToyDerivatives
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

open Matrix
namespace PRA

abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

def pauliX : QubitMatrix := !![0,1;1,0]
def pauliY : QubitMatrix := !![0,-Complex.I;Complex.I,0]
def pauliZ : QubitMatrix := !![1,0;0,-1]

noncomputable def rotateX (t : ℝ) : QubitMatrix :=
  !![(Real.cos (t/2) : ℂ), -Complex.I*(Real.sin (t/2) : ℂ);
    -Complex.I*(Real.sin (t/2) : ℂ), (Real.cos (t/2) : ℂ)]
noncomputable def rotateY (t : ℝ) : QubitMatrix :=
  !![(Real.cos (t/2) : ℂ), -(Real.sin (t/2) : ℂ);
    (Real.sin (t/2) : ℂ), (Real.cos (t/2) : ℂ)]
noncomputable def rotateZ (t : ℝ) : QubitMatrix :=
  !![(Real.cos (t/2) : ℂ)-Complex.I*(Real.sin (t/2) : ℂ),0;
    0,(Real.cos (t/2) : ℂ)+Complex.I*(Real.sin (t/2) : ℂ)]

noncomputable def eigenX : QubitMatrixˣ where
  val := !![1,1;1,-1]
  inv := !![1/2,1/2;1/2,-1/2]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def eigenY : QubitMatrixˣ where
  val := !![1,1;Complex.I,-Complex.I]
  inv := !![1/2,-Complex.I/2;1/2,Complex.I/2]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring_nf
    all_goals norm_num [Complex.I_sq]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring_nf
    all_goals norm_num [Complex.I_sq]

theorem pauliX_diagonalization :
    (eigenX : QubitMatrix)*pauliZ*(↑eigenX⁻¹ : QubitMatrix) = pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [eigenX, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliY_diagonalization :
    (eigenY : QubitMatrix)*pauliZ*(↑eigenY⁻¹ : QubitMatrix) = pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [eigenY, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring_nf

theorem rotateZ_exponential (t : ℝ) :
    NormedSpace.exp ℂ ((-Complex.I*(t/2 : ℝ)) • pauliZ) = rotateZ t := by
  have he : ((-Complex.I*(t/2 : ℝ)) • pauliZ) =
      diagonal ![-Complex.I*(t/2 : ℝ),Complex.I*(t/2 : ℝ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliZ]
  have hp (r : ℝ) : NormedSpace.exp ℂ (Complex.I*(r/2 : ℝ)) =
      (Real.cos (r/2) : ℂ)+Complex.I*(Real.sin (r/2) : ℂ) := by
    rw [← Complex.exp_eq_exp_ℂ, mul_comm, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hm : NormedSpace.exp ℂ (-Complex.I*(t/2 : ℝ)) =
      (Real.cos (t/2) : ℂ)-Complex.I*(Real.sin (t/2) : ℂ) := by
    simpa [neg_div, sub_eq_add_neg] using hp (-t)
  rw [he, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.diagonal, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eq_one_iff,
      Fin.reduceEq, ↓reduceIte, Pi.coe_exp, rotateZ]
  all_goals first | exact hp t | exact hm | rfl

theorem rotateX_exponential (t : ℝ) :
    NormedSpace.exp ℂ ((-Complex.I*(t/2 : ℝ)) • pauliX) = rotateX t := by
  have he : ((-Complex.I*(t/2 : ℝ)) • pauliX) =
      (eigenX : QubitMatrix)*((-Complex.I*(t/2 : ℝ)) • pauliZ)*(↑eigenX⁻¹ : QubitMatrix) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, pauliX_diagonalization]
  rw [he, Matrix.exp_units_conj, rotateZ_exponential]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eigenX, rotateX, rotateZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem rotateY_exponential (t : ℝ) :
    NormedSpace.exp ℂ ((-Complex.I*(t/2 : ℝ)) • pauliY) = rotateY t := by
  have he : ((-Complex.I*(t/2 : ℝ)) • pauliY) =
      (eigenY : QubitMatrix)*((-Complex.I*(t/2 : ℝ)) • pauliZ)*(↑eigenY⁻¹ : QubitMatrix) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, pauliY_diagonalization]
  rw [he, Matrix.exp_units_conj, rotateZ_exponential]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eigenY, rotateY, rotateZ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq]

theorem three_rotation_normalized_trace (x y z : ℝ) :
    trace (rotateZ z * rotateY y * rotateX x)/2 = (rotationTrace x y z : ℂ) := by
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, rotateX, rotateY,
    rotateZ, rotationTrace, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div]
  ring_nf
  simp [Complex.I_sq]

end PRA
