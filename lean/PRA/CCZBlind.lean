import PRA.CCZBorn

open Matrix
namespace PRA

noncomputable def firstBlock (b : Fin 2) (rho : Matrix (Fin 4) (Fin 4) ℂ) :
    ThreeQubitMatrix := fun i j => if i.1 = b ∧ j.1 = b then rho i.2 j.2 else 0

noncomputable def cczBlockAction (b : Fin 2) (rho : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => cczSign (b,i)*rho i j*star (cczSign (b,j))

theorem first_phase_product (theta : ℝ) (b : Fin 2) (i j : Fin 4) :
    firstPhase theta (b,i)*star (firstPhase theta (b,j)) = 1 := by
  fin_cases b <;> apply Complex.ext <;>
    norm_num [firstPhase, firstZSign, Complex.mul_re, Complex.mul_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  all_goals nlinarith [Real.sin_sq_add_cos_sq theta]

theorem same_first_bit_channel_entry (lam theta : ℝ) (rho : ThreeQubitMatrix)
    (b : Fin 2) (i j : Fin 4) :
    cczDephasedChannel lam theta rho (b,i) (b,j) =
      cczSign (b,i)*rho (b,i) (b,j)*star (cczSign (b,j)) := by
  rw [ccz_channel_entry]
  have hz : firstZSign (b,i)*star (firstZSign (b,j)) = 1 := by
    fin_cases b <;> norm_num [firstZSign]
  have he :
      (((1+lam)/2 : ℝ) : ℂ)*(cczSign (b,i)*firstPhase theta (b,i))*rho (b,i) (b,j)*
          (star (cczSign (b,j))*star (firstPhase theta (b,j)))+
      (((1-lam)/2 : ℝ) : ℂ)*(firstZSign (b,i)*(cczSign (b,i)*firstPhase theta (b,i)))*
          rho (b,i) (b,j)*(star (firstZSign (b,j))*
            (star (cczSign (b,j))*star (firstPhase theta (b,j)))) =
      (cczSign (b,i)*rho (b,i) (b,j)*star (cczSign (b,j)))*
        (firstPhase theta (b,i)*star (firstPhase theta (b,j)))*
        ((((1+lam)/2 : ℝ) : ℂ)+(((1-lam)/2 : ℝ) : ℂ)*
          (firstZSign (b,i)*star (firstZSign (b,j)))) := by ring
  have hmain : cczDephasedChannel lam theta rho (b,i) (b,j) =
      (cczSign (b,i)*rho (b,i) (b,j)*star (cczSign (b,j)))*
        (firstPhase theta (b,i)*star (firstPhase theta (b,j)))*
        ((((1+lam)/2 : ℝ) : ℂ)+(((1-lam)/2 : ℝ) : ℂ)*
          (firstZSign (b,i)*star (firstZSign (b,j)))) := by
    rw [ccz_channel_entry]
    simp only [StarMul.star_mul]
    linear_combination he
  rw [← ccz_channel_entry, hmain, first_phase_product, hz]
  push_cast
  ring

theorem ccz_block_evolution (lam theta : ℝ) (b : Fin 2)
    (rho : Matrix (Fin 4) (Fin 4) ℂ) :
    cczDephasedChannel lam theta (firstBlock b rho) = firstBlock b (cczBlockAction b rho) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases hi : i = b
  · subst i
    by_cases hj : j = b
    · subst j
      rw [same_first_bit_channel_entry]
      simp [firstBlock, cczBlockAction]
    · simp [ccz_channel_entry, firstBlock, hj]
  · simp [ccz_channel_entry, firstBlock, hi]

theorem ccz_repeated_block_evolution (lam theta : ℝ) (b : Fin 2)
    (rho : Matrix (Fin 4) (Fin 4) ℂ) (n : ℕ) :
    (cczDephasedChannel lam theta)^[n] (firstBlock b rho) =
      firstBlock b ((cczBlockAction b)^[n] rho) := by
  induction n with
  | zero => rfl
  | succ n hn =>
    rw [Function.iterate_succ_apply', hn, ccz_block_evolution, Function.iterate_succ_apply']

theorem ccz_repeated_diagnosis_blind (lam theta theta' : ℝ) (b : Fin 2)
    (rho : Matrix (Fin 4) (Fin 4) ℂ) (n : ℕ) :
    (cczDephasedChannel lam theta)^[n] (firstBlock b rho) =
      (cczDephasedChannel lam theta')^[n] (firstBlock b rho) := by
  rw [ccz_repeated_block_evolution, ccz_repeated_block_evolution]

end PRA
