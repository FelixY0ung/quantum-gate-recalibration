import PRA.BornTaylor

open Set
namespace PRA
section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/- Full analytic dependency chain of Proposition 2: derivative differences,
   paired cancellation, Taylor factors, probability interval relaxation,
   quadratic pullback, and weak duality. The unclosed physical bridge is
   exactly the derivation of the displayed mixed-derivative budgets from
   the original GKSL evolution; it is not hidden in a Taylor assumption. -/
theorem observation_bound_from_derivative_budgets
    (S : E →L[ℝ] F) (xe c : F) (L : F → ℝ) (p : ι → F → ℝ)
    (lo hi : ι → ℝ) (kappai : ι → ℝ) (Kc kappa : ℝ) (lam : ι → ℝ) (K : Set F)
    (houter : ∀ x ∈ K, ∃ u : E, ‖u‖ ≤ 1 ∧ x = xe+S u)
    (hL : ∀ u : E, ‖u‖ ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 4 L (xe+t • S u-v • c))
    (hLbudget : ∀ u : E, ‖u‖ ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |fourthDirection L c (S u) (xe+t • S u-v • c)| ≤ Kc*kappa^3/2)
    (hp : ∀ i, ∀ u : E, ‖u‖ ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 (p i) (xe+t • S u))
    (hpbudget : ∀ i, ∀ u : E, ‖u‖ ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1,
      |directionalJet 3 (p i) (S u) (xe+t • S u)| ≤ kappai i^3/2)
    (hlo : ∀ x ∈ K, ∀ i, lo i ≤ p i x)
    (hhi : ∀ x ∈ K, ∀ i, p i x ≤ hi i) :
    sSup ((fun x => ((L (x-c)-L x : ℝ) : EReal)) '' K) ≤
      (((L (xe-c)-L xe)+boxSupport (fun i => (lo i+hi i)/2-p i xe)
        (fun i => (hi i-lo i)/2+kappai i^3/12) lam+Kc*kappa^3/12+
        functionSupport (Metric.closedBall (0 : E) 1)
          (fun v => quadraticEval (S v)
            (pairedLossCoefficients L xe c-∑ i, lam i • probabilityCoefficients (p i) xe)) : ℝ) : EReal) := by
  apply observation_constrained_quadratic_sup S xe (fun x => L (x-c)-L x) p
    (pairedLossCoefficients L xe c) (fun i => probabilityCoefficients (p i) xe)
    (fun i => p i xe) lo hi (fun i => kappai i^3/12) (L (xe-c)-L xe)
    (Kc*kappa^3/12) lam K houter
  · intro u hu
    exact paired_analytic_remainder L xe c (S u) Kc kappa (hL u hu) (hLbudget u hu)
  · intro u hu i
    exact probability_analytic_remainder (p i) xe (S u) (kappai i) (hp i u hu) (hpbudget i u hu)
  · exact hlo
  · exact hhi

end
end PRA
