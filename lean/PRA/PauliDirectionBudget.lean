import PRA.TrigonometricRotation
import PRA.PauliBorn
import PRA.BornDerivativeBridge
import PRA.HamiltonianQuantumMap

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
namespace PRA

theorem pauli_hamiltonian_direction_bound (j : Fin 3) (v : ℝ) :
    allFiniteDiamondNorm (hamiltonianDirection ((v / 2) • indexedPauli j)) ≤ |v| := by
  have hb := hamiltonian_diamond_norm_bound ((v / 2) • indexedPauli j)
  rw [norm_smul, indexed_pauli_norm, mul_one, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb
  linarith

theorem plus_x_density_psd : plusXDensity.PosSemidef := by
  let V : QubitMatrix := !![1,0;1,0]
  have he : plusXDensity = (1 / 2 : ℝ) • (V * Vᴴ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [plusXDensity, V, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, Matrix.conjTranspose_apply]
  rw [he]
  exact matrix_psd_nonnegative_real_smul _ (Matrix.posSemidef_self_mul_conjTranspose V) _ (by norm_num)

theorem plus_x_density_trace : trace plusXDensity = 1 := by
  norm_num [plusXDensity, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

theorem z_hamiltonian_direction_diamond_exact :
    allFiniteDiamondNorm (hamiltonianDirection ((1 / 2 : ℝ) • pauliZ)) = 1 := by
  let H : QubitMatrix := (1 / 2 : ℝ) • pauliZ
  let X := hamiltonianDirection H plusXDensity
  have hX : X = (1 / 2 : ℝ) • pauliY := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [X, H, hamiltonianDirection, plusXDensity, pauliZ, pauliY,
        Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hHerm : X.IsHermitian := by
    rw [hX]
    change ((1 / 2 : ℝ) • indexedPauli 1)ᴴ = (1 / 2 : ℝ) • indexedPauli 1
    rw [Matrix.conjTranspose_smul, indexed_pauli_hermitian]
    simp
  have hact := unamplified_normalized_state_trace_bound (hamiltonianDirection H)
    (hamiltonian_diamond_bounded H) plusXDensity plus_x_density_psd plus_x_density_trace hHerm
  have hev : matrixTracePair X pauliY = 1 := by
    rw [matrix_trace_pair_apply, hX]
    norm_num [pauliY, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hPY : ‖pauliY‖ = 1 := indexed_pauli_norm 1
  have hlo := (matrixTracePair X).le_opNorm pauliY
  rw [hev, norm_one, hPY, mul_one] at hlo
  apply le_antisymm
  · simpa only [abs_one] using pauli_hamiltonian_direction_bound 2 1
  · exact hlo.trans hact

theorem z_hamiltonian_direction_diamond_scaled (v : ℝ) :
    allFiniteDiamondNorm (hamiltonianDirection ((v / 2) • pauliZ)) = |v| := by
  have he : (v / 2) • pauliZ = v • ((1 / 2 : ℝ) • pauliZ) := by module
  rw [he, hamiltonian_direction_real_smul, diamond_smul_norm _ (hamiltonian_diamond_bounded _) v,
    z_hamiltonian_direction_diamond_exact, mul_one]

end PRA
