import PRA.FixedPulseQuantumBudget
import PRA.ChoiDerivativeBridge
import PRA.BornDerivativeBridge
import PRA.LossDerivativeBridge
import PRA.UnitaryTargetEffect

open Set MeasureTheory Filter Matrix
open scoped Topology BigOperators Matrix.L2OpNorm ComplexOrder
namespace PRA
namespace FixedHamiltonianPulse
variable {d : ℕ} [NeZero d] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (p : FixedHamiltonianPulse (Fin d) E)

noncomputable def targetLoss (Ustar : Matrix (Fin d) (Fin d) ℂ)
    (t : EvolutionTime p.partition.duration) (x : E) : ℝ :=
  1 - (trace (unitaryChoi Ustar * normalizedChoi (p.path x t))).re

noncomputable def bornProbability (rho M : Matrix (Fin d) (Fin d) ℂ)
    (t : EvolutionTime p.partition.duration) (x : E) : ℝ :=
  (trace (M * p.path x t rho)).re

theorem target_loss_derivative_budget (x : E)
    (hcp : ∀ t s : EvolutionTime p.partition.duration, (s : ℝ) ≤ t →
      channelCompletelyPositive (p.propagator x (t, s)).toLinearMap)
    (htp : ∀ t s : EvolutionTime p.partition.duration, (s : ℝ) ≤ t →
      ∀ X, trace (p.propagator x (t, s) X) = trace X)
    (q : ℕ) (v : Fin (q + 1) → E) (t : EvolutionTime p.partition.duration)
    (hphys : ∀ᶠ h in 𝓝 x, channelCompletelyPositive (p.path h t).toLinearMap ∧
      ∀ X, trace (p.path h t X) = trace X)
    (Ustar : Matrix (Fin d) (Fin d) ℂ) (hUstar : Ustarᴴ * Ustar = 1) :
    |iteratedFDeriv ℝ (q + 1) (p.targetLoss Ustar t) x v| ≤
      (∏ i, quantumDirectionalBudget (hamiltonianFamilyGenerator p.directions) (v i) t) / 2 := by
  have hb := p.path_quantum_derivative_budget x hcp htp (q + 1) v t
  have hM := unitary_choi_effect Ustar hUstar
  exact (channel_target_loss_iterated_derivative_half (fun h => p.path h t) x q v
    hb.1.contDiffAt hphys hb.2.1 (unitaryChoi Ustar) hM.1 hM.2).trans
      (div_le_div_of_nonneg_right hb.2.2 (by norm_num))

/- The pulse in this statement is the entire measurement protocol, including
   repeated gates and unknown boundary rotations in its direction coefficients.
   rho and M are fixed before/after that entire protocol, not at the gate boundary. -/
omit [NeZero d] in
theorem born_probability_derivative_budget (x : E)
    (hcp : ∀ t s : EvolutionTime p.partition.duration, (s : ℝ) ≤ t →
      channelCompletelyPositive (p.propagator x (t, s)).toLinearMap)
    (htp : ∀ t s : EvolutionTime p.partition.duration, (s : ℝ) ≤ t →
      ∀ X, trace (p.propagator x (t, s) X) = trace X)
    (q : ℕ) (v : Fin (q + 1) → E) (t : EvolutionTime p.partition.duration)
    (hphys : ∀ᶠ h in 𝓝 x, channelCompletelyPositive (p.path h t).toLinearMap ∧
      ∀ X, trace (p.path h t X) = trace X)
    (rho M : Matrix (Fin d) (Fin d) ℂ) (hR : rho.PosSemidef) (hRT : trace rho = 1)
    (hM : M.PosSemidef) (hI : (1 - M).PosSemidef) :
    |iteratedFDeriv ℝ (q + 1) (p.bornProbability rho M t) x v| ≤
      (∏ i, quantumDirectionalBudget (hamiltonianFamilyGenerator p.directions) (v i) t) / 2 := by
  have hb := p.path_quantum_derivative_budget x hcp htp (q + 1) v t
  exact (channel_born_iterated_derivative_half (fun h => p.path h t) x q v
    hb.1.contDiffAt hphys hb.2.1 rho M hR hRT hM hI).trans
      (div_le_div_of_nonneg_right hb.2.2 (by norm_num))

end FixedHamiltonianPulse
end PRA
