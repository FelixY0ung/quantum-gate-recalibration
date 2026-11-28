import PRA.ChoiChannel
import PRA.TrigonometricWitness
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

open Matrix
namespace PRA

abbrev ThreeQubitIndex := Fin 2 × Fin 4
abbrev ThreeQubitMatrix := Matrix ThreeQubitIndex ThreeQubitIndex ℂ

def cczSign (i : ThreeQubitIndex) : ℂ := if i = (1,3) then -1 else 1
def firstZSign (i : ThreeQubitIndex) : ℂ := if i.1 = 0 then 1 else -1
noncomputable def cczMatrix : ThreeQubitMatrix := diagonal cczSign
noncomputable def firstZMatrix : ThreeQubitMatrix := diagonal firstZSign
noncomputable def firstPhase (theta : ℝ) (i : ThreeQubitIndex) : ℂ :=
  (Real.cos theta : ℂ)-Complex.I*(Real.sin theta : ℂ)*firstZSign i
noncomputable def cczErrorUnitary (theta : ℝ) : ThreeQubitMatrix :=
  diagonal (fun i => cczSign i*firstPhase theta i)
noncomputable def cczDephasedChannel (lam theta : ℝ) (rho : ThreeQubitMatrix) :
    ThreeQubitMatrix :=
  (((1+lam)/2 : ℝ) : ℂ) • (cczErrorUnitary theta*rho*(cczErrorUnitary theta)ᴴ)+
  (((1-lam)/2 : ℝ) : ℂ) •
    ((firstZMatrix*cczErrorUnitary theta)*rho*(firstZMatrix*cczErrorUnitary theta)ᴴ)

theorem ccz_error_exponential (theta : ℝ) :
    cczMatrix*NormedSpace.exp ℂ ((-Complex.I*(theta : ℂ)) • firstZMatrix) =
      cczErrorUnitary theta := by
  have he : (-Complex.I*(theta : ℂ)) • firstZMatrix =
      diagonal (fun i => -Complex.I*(theta : ℂ)*firstZSign i) := by
    rw [firstZMatrix, ← diagonal_smul]
    rfl
  rw [he, Matrix.exp_diagonal, cczMatrix, cczErrorUnitary, diagonal_mul_diagonal]
  rw [diagonal_eq_diagonal_iff]
  intro ⟨b,k⟩
  simp only [Pi.mul_apply, Pi.coe_exp]
  have hp (r : ℝ) : NormedSpace.exp ℂ (Complex.I*(r : ℂ)) =
      (Real.cos r : ℂ)+Complex.I*(Real.sin r : ℂ) := by
    rw [← Complex.exp_eq_exp_ℂ, mul_comm, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hm : NormedSpace.exp ℂ (-Complex.I*(theta : ℂ)) =
      (Real.cos theta : ℂ)-Complex.I*(Real.sin theta : ℂ) := by
    simpa [sub_eq_add_neg] using hp (-theta)
  have hm' : NormedSpace.exp ℂ (-(Complex.I*(theta : ℂ))) =
      Complex.cos (theta : ℂ)-Complex.I*Complex.sin (theta : ℂ) := by
    simpa only [neg_mul, Complex.ofReal_cos, Complex.ofReal_sin] using hm
  fin_cases b <;> simp [firstZSign, firstPhase, hp, hm']

theorem ccz_relative_traces (theta : ℝ) :
    trace (cczMatrixᴴ*cczErrorUnitary theta) = (8*Real.cos theta : ℝ) ∧
    trace (cczMatrixᴴ*(firstZMatrix*cczErrorUnitary theta)) =
      -8*Complex.I*(Real.sin theta : ℂ) := by
  simp [cczMatrix, firstZMatrix, cczErrorUnitary, Matrix.diagonal_conjTranspose,
    diagonal_mul_diagonal, Matrix.trace_diagonal, Fintype.sum_prod_type,
    Fin.sum_univ_succ, cczSign, firstZSign, firstPhase]
  constructor <;> ring

theorem ccz_dephased_target_loss (lam theta : ℝ) :
    1-(trace (unitaryChoi cczMatrix*normalizedChoi (cczDephasedChannel lam theta))).re =
      dephasingLoss lam theta := by
  unfold cczDephasedChannel
  rw [choi_channel_linear_combination, unitary_channel_choi, unitary_channel_choi,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, unitary_choi_overlap, unitary_choi_overlap,
    (ccz_relative_traces theta).1, (ccz_relative_traces theta).2]
  norm_num [ThreeQubitIndex, Fintype.card_prod, Complex.normSq_mul,
    Complex.normSq_ofReal, dephasingLoss, Real.cos_two_mul, Complex.normSq_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hs : Real.sin theta*Real.sin theta = 1-Real.cos theta*Real.cos theta := by
    nlinarith [Real.sin_sq_add_cos_sq theta]
  rw [hs]
  ring

end PRA
