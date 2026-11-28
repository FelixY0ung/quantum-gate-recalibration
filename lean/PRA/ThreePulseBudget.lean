import PRA.PauliDirectionBudget
import PRA.ToyCoefficients

open Set Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PRA

theorem interval_constant_on_Ioc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℝ → F) (c : F) (a b : ℝ) (hab : a ≤ b) (he : ∀ s ∈ Ioc a b, f s = c) :
    IntervalIntegrable f volume a b ∧ ∫ s in a..b, f s = (b - a) • c := by
  have hae : f =ᵐ[volume.restrict (Ioc a b)] (fun _ => c) :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun s hs => he s hs)
  have hi : IntervalIntegrable (fun _ : ℝ => c) volume a b := intervalIntegrable_const
  have hf : IntervalIntegrable f volume a b :=
    hi.congr (by simpa only [uIoc_of_le hab] using hae.symm)
  refine ⟨hf, ?_⟩
  have hI : (∫ s in a..b, f s) = ∫ _ in a..b, c :=
    intervalIntegral.integral_congr_ae_restrict (by simpa only [uIoc_of_le hab] using hae)
  rw [hI]
  exact intervalIntegral.integral_const c

noncomputable def threePulseHamiltonian (v : Fin 3 → ℝ) (t : ℝ) : QubitMatrix :=
  if t ≤ 1 then (v 0 / 2) • pauliX else if t ≤ 2 then (v 1 / 2) • pauliY else (v 2 / 2) • pauliZ

noncomputable def threePulseDirectionalBudget (v : Fin 3 → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..3, allFiniteDiamondNorm (hamiltonianDirection (threePulseHamiltonian v t))

theorem three_pulse_budget_decomposition (v : Fin 3 → ℝ) :
    threePulseDirectionalBudget v =
      allFiniteDiamondNorm (hamiltonianDirection ((v 0 / 2) • pauliX)) +
      allFiniteDiamondNorm (hamiltonianDirection ((v 1 / 2) • pauliY)) +
      allFiniteDiamondNorm (hamiltonianDirection ((v 2 / 2) • pauliZ)) := by
  let f := fun t => allFiniteDiamondNorm (hamiltonianDirection (threePulseHamiltonian v t))
  have h01 := interval_constant_on_Ioc f
    (allFiniteDiamondNorm (hamiltonianDirection ((v 0 / 2) • pauliX))) 0 1 (by norm_num)
    (fun s hs => by simp only [f, threePulseHamiltonian, if_pos hs.2])
  have h12 := interval_constant_on_Ioc f
    (allFiniteDiamondNorm (hamiltonianDirection ((v 1 / 2) • pauliY))) 1 2 (by norm_num)
    (fun s hs => by simp only [f, threePulseHamiltonian, if_neg (not_le.mpr hs.1), if_pos hs.2])
  have h23 := interval_constant_on_Ioc f
    (allFiniteDiamondNorm (hamiltonianDirection ((v 2 / 2) • pauliZ))) 2 3 (by norm_num)
    (fun s hs => by
      have hs1 : ¬s ≤ 1 := by linarith [hs.1]
      simp only [f, threePulseHamiltonian, if_neg hs1, if_neg (not_le.mpr hs.1)])
  change (∫ t in (0 : ℝ)..3, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (h01.1.trans h12.1) h23.1,
    ← intervalIntegral.integral_add_adjacent_intervals h01.1 h12.1, h01.2, h12.2, h23.2]
  norm_num

theorem three_pulse_budget_l1 (v : Fin 3 → ℝ) :
    threePulseDirectionalBudget v ≤ |v 0| + |v 1| + |v 2| := by
  rw [three_pulse_budget_decomposition]
  exact add_le_add (add_le_add (pauli_hamiltonian_direction_bound 0 (v 0))
    (pauli_hamiltonian_direction_bound 1 (v 1))) (pauli_hamiltonian_direction_bound 2 (v 2))

theorem three_pulse_z_budget_exact (s : ℝ) : threePulseDirectionalBudget (zCorrection s) = |s| := by
  rw [three_pulse_budget_decomposition]
  simpa only [zCorrection, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_div, zero_smul, hamiltonian_diamond_norm_zero, zero_add] using z_hamiltonian_direction_diamond_scaled s

theorem three_pulse_ball_budget (v : Fin 3 → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hball : (v 0)^2 + (v 1)^2 + (v 2)^2 ≤ R^2) :
    threePulseDirectionalBudget v ≤ Real.sqrt 3 * R := by
  have hs : (|v 0| + |v 1| + |v 2|)^2 ≤ 3 * R^2 := by
    nlinarith [sq_abs (v 0), sq_abs (v 1), sq_abs (v 2),
      sq_nonneg (|v 0| - |v 1|), sq_nonneg (|v 0| - |v 2|), sq_nonneg (|v 1| - |v 2|)]
  have hr : (Real.sqrt 3 * R)^2 = 3 * R^2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  apply (three_pulse_budget_l1 v).trans
  nlinarith [Real.sqrt_nonneg (3 : ℝ), mul_nonneg (Real.sqrt_nonneg (3 : ℝ)) hR,
    add_nonneg (add_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))) (abs_nonneg (v 2))]

end PRA
