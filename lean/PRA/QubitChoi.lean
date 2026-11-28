import PRA.PauliModel

open Matrix
namespace PRA

abbrev QubitChoiMatrix := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

noncomputable def normalizedQubitChoi (channel : QubitMatrix → QubitMatrix) :
    QubitChoiMatrix := fun i j => channel (stdBasisMatrix i.2 j.2 1) i.1 j.1/2

noncomputable def unitaryQubitChoi (U : QubitMatrix) : QubitChoiMatrix :=
  fun i j => U i.1 i.2 * star (U j.1 j.2)/2

noncomputable def depolarizedUnitaryChannel (eta : ℝ) (U rho : QubitMatrix) :
    QubitMatrix := (eta : ℂ) • (U*rho*Uᴴ)+
      (((1-eta : ℝ) : ℂ)*trace rho/2) • (1 : QubitMatrix)

theorem unitary_choi_formula (U : QubitMatrix) :
    normalizedQubitChoi (fun rho => U*rho*Uᴴ) = unitaryQubitChoi U := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [normalizedQubitChoi, unitaryQubitChoi, Matrix.mul_apply,
      Fin.sum_univ_two, stdBasisMatrix, Matrix.conjTranspose_apply]

theorem depolarized_choi_formula (eta : ℝ) (U : QubitMatrix) :
    normalizedQubitChoi (depolarizedUnitaryChannel eta U) =
      (eta : ℂ) • unitaryQubitChoi U +
        (((1-eta : ℝ) : ℂ)/4) • (1 : QubitChoiMatrix) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [normalizedQubitChoi, depolarizedUnitaryChannel, unitaryQubitChoi,
      Matrix.mul_apply, Fin.sum_univ_two, stdBasisMatrix, Matrix.conjTranspose_apply,
      Matrix.trace, Matrix.diag, Matrix.one_apply, Finset.univ_fin2,
      Prod.ext_iff, Finset.filter_insert, Finset.filter_singleton] <;> ring

theorem qubit_choi_target_fidelity (eta : ℝ) (U : QubitMatrix) :
    trace (unitaryQubitChoi (1 : QubitMatrix) *
      normalizedQubitChoi (depolarizedUnitaryChannel eta U)) =
      (eta : ℂ)*(Complex.normSq (trace U) : ℂ)/4+((1-eta : ℝ) : ℂ)/4 := by
  rw [depolarized_choi_formula]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, unitaryQubitChoi, Complex.normSq_apply,
    Complex.star_def, Complex.mul_re, Complex.mul_im]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
      Complex.normSq] <;> ring

theorem rotation_process_loss (eta x y z : ℝ) :
    1-trace (unitaryQubitChoi (1 : QubitMatrix) *
      normalizedQubitChoi (depolarizedUnitaryChannel eta
        (rotateZ z*rotateY y*rotateX x))) = (rotationLoss eta x y z : ℂ) := by
  rw [qubit_choi_target_fidelity]
  have ht : trace (rotateZ z*rotateY y*rotateX x) = (2*rotationTrace x y z : ℝ) := by
    have h := three_rotation_normalized_trace x y z
    exact (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).1 h |>.trans (by push_cast; ring)
  rw [ht]
  simp [rotationLoss, Complex.normSq_ofReal]
  ring

end PRA
