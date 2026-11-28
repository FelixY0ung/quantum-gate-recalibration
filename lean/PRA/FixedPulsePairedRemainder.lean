import PRA.FixedPulseDerivativeHalf
import PRA.AnalyticCoefficients

open Set MeasureTheory Filter Matrix
open scoped Topology BigOperators Matrix.L2OpNorm
namespace PRA
namespace FixedHamiltonianPulse
variable {d : ℕ} [NeZero d] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (p : FixedHamiltonianPulse (Fin d) E)

structure PhysicalAt (x : E) : Prop where
  cp : ∀ t s : EvolutionTime p.partition.duration, (s : ℝ) ≤ t →
    channelCompletelyPositive (p.propagator x (t, s)).toLinearMap
  tp : ∀ t s : EvolutionTime p.partition.duration, (s : ℝ) ≤ t →
    ∀ X, trace (p.propagator x (t, s) X) = trace X

omit [NeZero d] in
theorem target_loss_contDiffAt (x : E) (hx : p.PhysicalAt x)
    (Ustar : Matrix (Fin d) (Fin d) ℂ) (t : EvolutionTime p.partition.duration) (q : ℕ) :
    ContDiffAt ℝ q (p.targetLoss Ustar t) x := by
  have hb := p.path_quantum_derivative_budget x hx.cp hx.tp 0 (fun i => Fin.elim0 i) t
  have hj : ContDiffAt ℝ q (fun h => normalizedChoi (p.path h t)) x :=
    (normalizedChoiMap (n := Fin d)).contDiff.contDiffAt.comp x hb.1.contDiffAt
  exact contDiffAt_const.sub ((matrixTracePair (unitaryChoi Ustar)).contDiff.contDiffAt.comp x hj)

theorem target_loss_fourth_mixed_budget (x : E) (hx : p.PhysicalAt x)
    (hHerm : ∀ a s, (p.directions s a).IsHermitian)
    (Ustar : Matrix (Fin d) (Fin d) ℂ) (hUstar : Ustarᴴ * Ustar = 1)
    (t : EvolutionTime p.partition.duration) (c h : E) :
    |fourthDirection (p.targetLoss Ustar t) c h x| ≤
      quantumDirectionalBudget (hamiltonianFamilyGenerator p.directions) c t *
        quantumDirectionalBudget (hamiltonianFamilyGenerator p.directions) h t ^ 3 / 2 := by
  have hb := p.target_loss_budget_from_insertions x hx.cp hx.tp hHerm 3
    (Fin.cons c (fun _ : Fin 3 => h)) t Ustar hUstar
  simpa only [fourthDirection, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hb

theorem target_loss_paired_remainder
    (hHerm : ∀ a s, (p.directions s a).IsHermitian)
    (Ustar : Matrix (Fin d) (Fin d) ℂ) (hUstar : Ustarᴴ * Ustar = 1)
    (t : EvolutionTime p.partition.duration) (xe c h : E) (kappa : ℝ)
    (hkap : quantumDirectionalBudget (hamiltonianFamilyGenerator p.directions) h t ≤ kappa)
    (hphys : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      p.PhysicalAt (xe + a • h - b • c)) :
    |(p.targetLoss Ustar t (xe + h - c) - p.targetLoss Ustar t (xe + h)) -
        (p.targetLoss Ustar t (xe - c) - p.targetLoss Ustar t xe) -
        quadraticEval h (pairedLossCoefficients (p.targetLoss Ustar t) xe c)| ≤
      quantumDirectionalBudget (hamiltonianFamilyGenerator p.directions) c t * kappa ^ 3 / 12 := by
  have hK (v : E) : 0 ≤ quantumDirectionalBudget (hamiltonianFamilyGenerator p.directions) v t :=
    quantum_directional_budget_nonneg _ v t t.property.1 (fun s => hamiltonian_family_generator_bounded _ v s)
  apply paired_analytic_remainder
  · intro a ha b hb
    exact p.target_loss_contDiffAt _ (hphys a ha b hb) Ustar t 4
  · intro a ha b hb
    exact (p.target_loss_fourth_mixed_budget _ (hphys a ha b hb) hHerm Ustar hUstar t c h).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hK h) hkap 3) (hK c)) (by norm_num))

end FixedHamiltonianPulse
end PRA
