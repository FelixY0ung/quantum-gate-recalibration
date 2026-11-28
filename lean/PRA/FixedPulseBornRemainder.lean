import PRA.FixedPulsePairedRemainder
import PRA.BornTaylor

open Set MeasureTheory Filter Matrix
open scoped Topology BigOperators Matrix.L2OpNorm ComplexOrder
namespace PRA
namespace FixedHamiltonianPulse
variable {d : ℕ} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (p : FixedHamiltonianPulse (Fin d) E)

theorem born_probability_contDiffAt (x : E) (hx : p.PhysicalAt x)
    (rho M : Matrix (Fin d) (Fin d) ℂ) (t : EvolutionTime p.partition.duration) (q : ℕ) :
    ContDiffAt ℝ q (p.bornProbability rho M t) x := by
  have hb := p.path_quantum_derivative_budget x hx.cp hx.tp 0 (fun i => Fin.elim0 i) t
  have hj : ContDiffAt ℝ q (fun h => p.path h t rho) x :=
    (inputStateMap rho).contDiff.contDiffAt.comp x hb.1.contDiffAt
  exact (matrixTracePair M).contDiff.contDiffAt.comp x hj

theorem born_probability_third_budget (x : E) (hx : p.PhysicalAt x)
    (hHerm : ∀ a s, (p.directions s a).IsHermitian)
    (rho M : Matrix (Fin d) (Fin d) ℂ) (hR : rho.PosSemidef) (hRT : trace rho = 1)
    (hM : M.PosSemidef) (hI : (1 - M).PosSemidef)
    (t : EvolutionTime p.partition.duration) (h : E) :
    |directionalJet 3 (p.bornProbability rho M t) h x| ≤
      quantumDirectionalBudget (hamiltonianFamilyGenerator p.directions) h t ^ 3 / 2 := by
  have hb := p.born_probability_budget_from_insertions x hx.cp hx.tp hHerm 2 (fun _ => h)
    t rho M hR hRT hM hI
  simpa only [directionalJet, bornProbability, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hb

theorem born_probability_remainder
    (hHerm : ∀ a s, (p.directions s a).IsHermitian)
    (rho M : Matrix (Fin d) (Fin d) ℂ) (hR : rho.PosSemidef) (hRT : trace rho = 1)
    (hM : M.PosSemidef) (hI : (1 - M).PosSemidef)
    (t : EvolutionTime p.partition.duration) (xe h : E) (kappa : ℝ)
    (hkap : quantumDirectionalBudget (hamiltonianFamilyGenerator p.directions) h t ≤ kappa)
    (hphys : ∀ a ∈ Icc (0 : ℝ) 1, p.PhysicalAt (xe + a • h)) :
    |p.bornProbability rho M t (xe + h) - p.bornProbability rho M t xe -
        quadraticEval h (probabilityCoefficients (p.bornProbability rho M t) xe)| ≤ kappa ^ 3 / 12 := by
  have hK : 0 ≤ quantumDirectionalBudget (hamiltonianFamilyGenerator p.directions) h t :=
    quantum_directional_budget_nonneg _ h t t.property.1 (fun s => hamiltonian_family_generator_bounded _ h s)
  apply probability_analytic_remainder
  · intro a ha
    exact p.born_probability_contDiffAt _ (hphys a ha) rho M t 3
  · intro a ha
    exact (p.born_probability_third_budget _ (hphys a ha) hHerm rho M hR hRT hM hI t h).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hK hkap 3) (by norm_num))

end FixedHamiltonianPulse
end PRA
