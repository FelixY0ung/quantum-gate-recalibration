import PRA.FixedPulseBornRemainder
import PRA.ObservationFromBudgets

open Set Matrix
open scoped BigOperators Matrix.L2OpNorm ComplexOrder
namespace PRA

/- Complete deterministic chain for the fixed-time affine Hamiltonian model:
   actual coefficient data -> constructed evolution -> mixed derivatives ->
   paired/Born remainders -> the observation-constrained supremum bound.
   Each measurement pulse is the whole protocol, including its boundaries.
   Confidence coverage and numerical error bookkeeping remain separate. -/
theorem observation_bound_from_fixed_pulses
    {d : ℕ} [NeZero d] {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι]
    (S : E →L[ℝ] F) (xe c : F)
    (gate : FixedHamiltonianPulse (Fin d) F) (tg : EvolutionTime gate.partition.duration)
    (Ustar : Matrix (Fin d) (Fin d) ℂ) (hUstar : Ustarᴴ * Ustar = 1)
    (protocol : ι → FixedHamiltonianPulse (Fin d) F)
    (tm : ∀ i, EvolutionTime (protocol i).partition.duration)
    (rho M : ι → Matrix (Fin d) (Fin d) ℂ)
    (hR : ∀ i, (rho i).PosSemidef) (hRT : ∀ i, trace (rho i) = 1)
    (hM : ∀ i, (M i).PosSemidef) (hI : ∀ i, (1 - M i).PosSemidef)
    (hHg : ∀ a s, (gate.directions s a).IsHermitian)
    (hHm : ∀ i a s, ((protocol i).directions s a).IsHermitian)
    (lo hi kappai : ι → ℝ) (kappa : ℝ) (lam : ι → ℝ) (K : Set F)
    (houter : ∀ x ∈ K, ∃ u : E, ‖u‖ ≤ 1 ∧ x = xe + S u)
    (hgphys : ∀ u : E, ‖u‖ ≤ 1 → ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      gate.PhysicalAt (xe + a • S u - b • c))
    (hmphys : ∀ i, ∀ u : E, ‖u‖ ≤ 1 → ∀ a ∈ Icc (0 : ℝ) 1,
      (protocol i).PhysicalAt (xe + a • S u))
    (hkg : ∀ u : E, ‖u‖ ≤ 1 →
      quantumDirectionalBudget (hamiltonianFamilyGenerator gate.directions) (S u) tg ≤ kappa)
    (hkm : ∀ i, ∀ u : E, ‖u‖ ≤ 1 →
      quantumDirectionalBudget (hamiltonianFamilyGenerator (protocol i).directions) (S u) (tm i) ≤ kappai i)
    (hlo : ∀ x ∈ K, ∀ i, lo i ≤ (protocol i).bornProbability (rho i) (M i) (tm i) x)
    (hhi : ∀ x ∈ K, ∀ i, (protocol i).bornProbability (rho i) (M i) (tm i) x ≤ hi i) :
    sSup ((fun x => ((gate.targetLoss Ustar tg (x - c) - gate.targetLoss Ustar tg x : ℝ) : EReal)) '' K) ≤
      (((gate.targetLoss Ustar tg (xe - c) - gate.targetLoss Ustar tg xe) +
        boxSupport (fun i => (lo i + hi i) / 2 - (protocol i).bornProbability (rho i) (M i) (tm i) xe)
          (fun i => (hi i - lo i) / 2 + kappai i ^ 3 / 12) lam +
        quantumDirectionalBudget (hamiltonianFamilyGenerator gate.directions) c tg * kappa ^ 3 / 12 +
        functionSupport (Metric.closedBall (0 : E) 1)
          (fun v => quadraticEval (S v) (pairedLossCoefficients (gate.targetLoss Ustar tg) xe c -
            ∑ i, lam i • probabilityCoefficients ((protocol i).bornProbability (rho i) (M i) (tm i)) xe)) : ℝ) : EReal) := by
  apply observation_bound_from_derivative_budgets S xe c (gate.targetLoss Ustar tg)
    (fun i => (protocol i).bornProbability (rho i) (M i) (tm i)) lo hi kappai
    (quantumDirectionalBudget (hamiltonianFamilyGenerator gate.directions) c tg) kappa lam K houter
  · intro u hu a ha b hb
    exact gate.target_loss_contDiffAt _ (hgphys u hu a ha b hb) Ustar tg 4
  · intro u hu a ha b hb
    have hn (v : F) : 0 ≤ quantumDirectionalBudget (hamiltonianFamilyGenerator gate.directions) v tg :=
      quantum_directional_budget_nonneg _ v tg tg.property.1 (fun s => hamiltonian_family_generator_bounded _ v s)
    exact (gate.target_loss_fourth_mixed_budget _ (hgphys u hu a ha b hb) hHg Ustar hUstar tg c (S u)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hn (S u)) (hkg u hu) 3) (hn c)) (by norm_num))
  · intro i u hu a ha
    exact (protocol i).born_probability_contDiffAt _ (hmphys i u hu a ha) (rho i) (M i) (tm i) 3
  · intro i u hu a ha
    have hn : 0 ≤ quantumDirectionalBudget (hamiltonianFamilyGenerator (protocol i).directions) (S u) (tm i) :=
      quantum_directional_budget_nonneg _ (S u) (tm i) (tm i).property.1
        (fun s => hamiltonian_family_generator_bounded _ (S u) s)
    exact ((protocol i).born_probability_third_budget _ (hmphys i u hu a ha) (hHm i)
      (rho i) (M i) (hR i) (hRT i) (hM i) (hI i) (tm i) (S u)).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hn (hkm i u hu) 3) (by norm_num))
  · exact hlo
  · exact hhi

end PRA
