import PRA.FixedPulseDerivativeGeometry
import PRA.FixedPulseObservableBudgets

open Set MeasureTheory Filter Matrix
open scoped Topology BigOperators Matrix.L2OpNorm ComplexOrder
namespace PRA
namespace FixedHamiltonianPulse
variable {n E : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem path_nonzero_choi_geometry
    (p : FixedHamiltonianPulse n E) (x : E)
    (hcp : ∀ t s : EvolutionTime p.partition.duration, (s : ℝ) ≤ t →
      channelCompletelyPositive (p.propagator x (t, s)).toLinearMap)
    (htp : ∀ t s : EvolutionTime p.partition.duration, (s : ℝ) ≤ t →
      ∀ X, trace (p.propagator x (t, s) X) = trace X)
    (hHerm : ∀ a s, (p.directions s a).IsHermitian)
    (q : ℕ) (v : Fin (q + 1) → E) (t : EvolutionTime p.partition.duration) :
    (normalizedChoi (iteratedFDeriv ℝ (q + 1) (fun h => p.path h t) x v)).IsHermitian ∧
      trace (normalizedChoi (iteratedFDeriv ℝ (q + 1) (fun h => p.path h t) x v)) = 0 := by
  have hg := p.path_amplified_nonzero_derivative_geometry x hcp htp hHerm q v t
    (normalizedBellInput (n := n)) normalized_bell_input_psd.1
  let D := iteratedFDeriv ℝ (q + 1) (fun h => p.path h t) x v
  change (normalizedChoi D.toLinearMap).IsHermitian ∧ trace (normalizedChoi D.toLinearMap) = 0
  simp only [normalized_choi_is_bell_amplification]
  exact hg

theorem path_nonzero_input_geometry
    (p : FixedHamiltonianPulse n E) (x : E)
    (hcp : ∀ t s : EvolutionTime p.partition.duration, (s : ℝ) ≤ t →
      channelCompletelyPositive (p.propagator x (t, s)).toLinearMap)
    (htp : ∀ t s : EvolutionTime p.partition.duration, (s : ℝ) ≤ t →
      ∀ X, trace (p.propagator x (t, s) X) = trace X)
    (hHerm : ∀ a s, (p.directions s a).IsHermitian)
    (q : ℕ) (v : Fin (q + 1) → E) (t : EvolutionTime p.partition.duration)
    (rho : Matrix n n ℂ) (hR : rho.IsHermitian) :
    (iteratedFDeriv ℝ (q + 1) (fun h => p.path h t) x v rho).IsHermitian ∧
      trace (iteratedFDeriv ℝ (q + 1) (fun h => p.path h t) x v rho) = 0 := by
  let X : Matrix (n × Fin 1) (n × Fin 1) ℂ := rho.submatrix Prod.fst Prod.fst
  have hg := p.path_amplified_nonzero_derivative_geometry x hcp htp hHerm q v t X (hR.submatrix Prod.fst)
  have hh := hg.1.submatrix (fun i => (i, (0 : Fin 1)))
  have ht := (singleton_compression_trace (amplifiedInputMap X
    (iteratedFDeriv ℝ (q + 1) (fun h => p.path h t) x v))).trans hg.2
  exact ⟨hh, ht⟩

theorem born_probability_budget_from_insertions
    (p : FixedHamiltonianPulse n E) (x : E)
    (hcp : ∀ t s : EvolutionTime p.partition.duration, (s : ℝ) ≤ t →
      channelCompletelyPositive (p.propagator x (t, s)).toLinearMap)
    (htp : ∀ t s : EvolutionTime p.partition.duration, (s : ℝ) ≤ t →
      ∀ X, trace (p.propagator x (t, s) X) = trace X)
    (hHerm : ∀ a s, (p.directions s a).IsHermitian)
    (q : ℕ) (v : Fin (q + 1) → E) (t : EvolutionTime p.partition.duration)
    (rho M : Matrix n n ℂ) (hR : rho.PosSemidef) (hRT : trace rho = 1)
    (hM : M.PosSemidef) (hI : (1 - M).PosSemidef) :
    |iteratedFDeriv ℝ (q + 1) (fun h => (trace (M * p.path h t rho)).re) x v| ≤
      (∏ i, quantumDirectionalBudget (hamiltonianFamilyGenerator p.directions) (v i) t) / 2 := by
  have hb := p.path_quantum_derivative_budget x hcp htp (q + 1) v t
  have hj : ContDiffAt ℝ (q + 1) (fun h => p.path h t rho) x :=
    (inputStateMap rho).contDiff.contDiffAt.comp x hb.1.contDiffAt
  have hd := congrArg (fun f => f v) ((inputStateMap rho).iteratedFDeriv_comp_left hb.1.contDiffAt le_rfl)
  have he := congrArg (fun f => f v) ((matrixTracePair M).iteratedFDeriv_comp_left hj le_rfl)
  change iteratedFDeriv ℝ (q + 1) (fun h => p.path h t rho) x v =
    iteratedFDeriv ℝ (q + 1) (fun h => p.path h t) x v rho at hd
  change iteratedFDeriv ℝ (q + 1) (fun h => (trace (M * p.path h t rho)).re) x v =
    (trace (M * iteratedFDeriv ℝ (q + 1) (fun h => p.path h t rho) x v)).re at he
  rw [he, hd]
  have hg := p.path_nonzero_input_geometry x hcp htp hHerm q v t rho hR.1
  exact (matrix_traceless_effect_half _ M hg.1 hg.2 hM hI).trans
    ((div_le_div_of_nonneg_right
      (unamplified_normalized_state_trace_bound _ hb.2.1 rho hR hRT hg.1) (by norm_num)).trans
      (div_le_div_of_nonneg_right hb.2.2 (by norm_num)))

theorem target_loss_budget_from_insertions {d : ℕ} [NeZero d]
    (p : FixedHamiltonianPulse (Fin d) E) (x : E)
    (hcp : ∀ t s : EvolutionTime p.partition.duration, (s : ℝ) ≤ t →
      channelCompletelyPositive (p.propagator x (t, s)).toLinearMap)
    (htp : ∀ t s : EvolutionTime p.partition.duration, (s : ℝ) ≤ t →
      ∀ X, trace (p.propagator x (t, s) X) = trace X)
    (hHerm : ∀ a s, (p.directions s a).IsHermitian)
    (q : ℕ) (v : Fin (q + 1) → E) (t : EvolutionTime p.partition.duration)
    (Ustar : Matrix (Fin d) (Fin d) ℂ) (hUstar : Ustarᴴ * Ustar = 1) :
    |iteratedFDeriv ℝ (q + 1) (p.targetLoss Ustar t) x v| ≤
      (∏ i, quantumDirectionalBudget (hamiltonianFamilyGenerator p.directions) (v i) t) / 2 := by
  have hb := p.path_quantum_derivative_budget x hcp htp (q + 1) v t
  have hj : ContDiffAt ℝ (q + 1) (fun h => normalizedChoi (p.path h t)) x :=
    (normalizedChoiMap (n := Fin d)).contDiff.contDiffAt.comp x hb.1.contDiffAt
  have hpair : ContDiffAt ℝ (q + 1) (fun h => (trace (unitaryChoi Ustar * normalizedChoi (p.path h t))).re) x :=
    (matrixTracePair (unitaryChoi Ustar)).contDiff.contDiffAt.comp x hj
  have he := congrArg (fun f => f v) ((matrixTracePair (unitaryChoi Ustar)).iteratedFDeriv_comp_left hj le_rfl)
  change iteratedFDeriv ℝ (q + 1) (fun h => (trace (unitaryChoi Ustar * normalizedChoi (p.path h t))).re) x v =
    (trace (unitaryChoi Ustar * iteratedFDeriv ℝ (q + 1) (fun h => normalizedChoi (p.path h t)) x v)).re at he
  change |iteratedFDeriv ℝ (q + 1) (fun h => 1 - (trace (unitaryChoi Ustar * normalizedChoi (p.path h t))).re) x v| ≤ _
  rw [iterated_derivative_const_sub _ x q v hpair 1, abs_neg, he,
    normalized_choi_iterated_derivative _ x (q + 1) v hb.1.contDiffAt]
  have hg := p.path_nonzero_choi_geometry x hcp htp hHerm q v t
  have hM := unitary_choi_effect Ustar hUstar
  exact (matrix_traceless_effect_half _ (unitaryChoi Ustar) hg.1 hg.2 hM.1 hM.2).trans
    ((div_le_div_of_nonneg_right (normalized_choi_trace_norm_bound _ hb.2.1) (by norm_num)).trans
      (div_le_div_of_nonneg_right hb.2.2 (by norm_num)))

end FixedHamiltonianPulse
end PRA
