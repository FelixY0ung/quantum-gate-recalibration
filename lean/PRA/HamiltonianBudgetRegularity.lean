import PRA.HamiltonianLift
import PRA.DiamondLinear

open Matrix MeasureTheory
open scoped Matrix.L2OpNorm
namespace PRA

theorem hamiltonian_direction_add {n : Type*} [Fintype n] [DecidableEq n]
    (H G : Matrix n n ℂ) :
    hamiltonianDirection (H + G) = hamiltonianDirection H + hamiltonianDirection G := by
  apply LinearMap.ext
  intro X
  change (-Complex.I) • ((H + G) * X - X * (H + G)) =
    (-Complex.I) • (H * X - X * H) + (-Complex.I) • (G * X - X * G)
  rw [Matrix.add_mul, Matrix.mul_add]
  module

theorem hamiltonian_direction_real_smul {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (c : ℝ) :
    hamiltonianDirection (c • H) = c • hamiltonianDirection H := by
  apply LinearMap.ext
  intro X
  change (-Complex.I) • ((c • H) * X - X * (c • H)) = c • ((-Complex.I) • (H * X - X * H))
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  exact smul_comm _ _ _

theorem hamiltonian_diamond_norm_zero {n : Type*} [Fintype n] [DecidableEq n] :
    allFiniteDiamondNorm (hamiltonianDirection (0 : Matrix n n ℂ)) = 0 := by
  apply le_antisymm
  · simpa only [norm_zero, mul_zero] using hamiltonian_diamond_norm_bound (0 : Matrix n n ℂ)
  · exact all_finite_diamond_norm_nonneg _ (hamiltonian_diamond_bounded _)

theorem hamiltonian_diamond_norm_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    (H G : Matrix n n ℂ) :
    allFiniteDiamondNorm (hamiltonianDirection H) - allFiniteDiamondNorm (hamiltonianDirection G) ≤
      2 * ‖H - G‖ := by
  have he : hamiltonianDirection G + hamiltonianDirection (H - G) = hamiltonianDirection H := by
    rw [← hamiltonian_direction_add]
    congr 1
    abel
  have ha := diamond_add_norm_le (hamiltonianDirection G) (hamiltonianDirection (H - G))
    (hamiltonian_diamond_bounded G) (hamiltonian_diamond_bounded (H - G))
  rw [he] at ha
  have hb := hamiltonian_diamond_norm_bound (H - G)
  linarith

theorem hamiltonian_diamond_norm_difference {n : Type*} [Fintype n] [DecidableEq n]
    (H G : Matrix n n ℂ) :
    |allFiniteDiamondNorm (hamiltonianDirection H) - allFiniteDiamondNorm (hamiltonianDirection G)| ≤
      2 * ‖H - G‖ := by
  have ha := hamiltonian_diamond_norm_sub_le H G
  have hb := hamiltonian_diamond_norm_sub_le G H
  rw [norm_sub_rev G H] at hb
  exact abs_le.mpr ⟨by linarith, ha⟩

theorem hamiltonian_diamond_norm_lipschitz {n : Type*} [Fintype n] [DecidableEq n] :
    LipschitzWith 2 (fun H : Matrix n n ℂ => allFiniteDiamondNorm (hamiltonianDirection H)) := by
  apply LipschitzWith.of_dist_le_mul
  intro H G
  simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_ofNat] using
    hamiltonian_diamond_norm_difference H G

end PRA
