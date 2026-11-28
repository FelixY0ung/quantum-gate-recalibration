import PRA.ChoiChannel
import PRA.MatrixEffectTraceBound
import PRA.DiamondAlgebra

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
namespace PRA

theorem matrix_psd_nonnegative_real_smul {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (hX : X.PosSemidef) (a : ℝ) (ha : 0 ≤ a) :
    (a • X).PosSemidef := by
  constructor
  · change (a • X)ᴴ = a • X
    rw [Matrix.conjTranspose_smul, hX.1, star_trivial]
  · intro v
    rw [Matrix.smul_mulVec_assoc, dotProduct_smul]
    exact smul_nonneg ha (hX.2 v)

noncomputable def bellRow (n : Type*) [DecidableEq n] : Matrix Unit (n × n) ℂ :=
  fun _ i => if i.1 = i.2 then 1 else 0

noncomputable def normalizedBellInput (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix (n × n) (n × n) ℂ :=
  (Fintype.card n : ℝ)⁻¹ • ((bellRow n)ᴴ * bellRow n)

theorem normalized_bell_input_entry {n : Type*} [Fintype n] [DecidableEq n]
    (i j : n × n) :
    normalizedBellInput n i j =
      if i.1 = i.2 ∧ j.1 = j.2 then (Fintype.card n : ℂ)⁻¹ else 0 := by
  by_cases hi : i.1 = i.2 <;> by_cases hj : j.1 = j.2 <;>
    simp [normalizedBellInput, bellRow, Matrix.mul_apply, Matrix.conjTranspose_apply,
      hi, hj, Complex.real_smul]

theorem normalized_bell_input_psd {n : Type*} [Fintype n] [DecidableEq n] :
    (normalizedBellInput n).PosSemidef :=
  matrix_psd_nonnegative_real_smul _ (Matrix.posSemidef_conjTranspose_mul_self (bellRow n)) _
    (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem normalized_bell_input_trace {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    trace (normalizedBellInput n) = 1 := by
  simp only [Matrix.trace, Matrix.diag, normalized_bell_input_entry, Fintype.sum_prod_type]
  simp [and_self, inv_mul_cancel₀ (show (Fintype.card n : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)]

theorem normalized_choi_is_bell_amplification {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    normalizedChoi E = matrixAmplification E (normalizedBellInput n) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have he : (fun p q => normalizedBellInput n (p, a) (q, b)) =
      (Fintype.card n : ℂ)⁻¹ • stdBasisMatrix a b 1 := by
    ext p q
    rw [normalized_bell_input_entry]
    change (if p = a ∧ q = b then (Fintype.card n : ℂ)⁻¹ else 0) =
      (Fintype.card n : ℂ)⁻¹ * (if a = p ∧ b = q then 1 else 0)
    by_cases hp : p = a
    · subst p
      by_cases hq : q = b
      · subst q; simp
      · simp [hq, Ne.symm hq]
    · by_cases hq : q = b
      · subst q; simp [hp, Ne.symm hp]
      · simp [hp, Ne.symm hp, hq, Ne.symm hq]
  change E (stdBasisMatrix a b 1) i j / (Fintype.card n : ℂ) =
    E (fun p q => normalizedBellInput n (p, a) (q, b)) i j
  rw [he, E.map_smul]
  change _ = (Fintype.card n : ℂ)⁻¹ * E (stdBasisMatrix a b 1) i j
  ring

theorem normalized_choi_trace_norm_bound {d : ℕ} [NeZero d]
    (E : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) (hE : DiamondBounded E) :
    matrixTraceNorm (normalizedChoi E) ≤ allFiniteDiamondNorm E := by
  rw [normalized_choi_is_bell_amplification]
  have hh := full_diamond_action_bound E hE d (normalizedBellInput (Fin d))
  rw [normalized_psd_trace_norm_one _ normalized_bell_input_psd normalized_bell_input_trace, mul_one] at hh
  exact hh

end PRA
