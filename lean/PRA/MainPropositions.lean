import PRA.NonlinearHiddenWitness
import PRA.QuadraticCertificate
import PRA.ClosedStep

open Set Asymptotics
open scoped Topology
namespace PRA

/- Proposition 1, including both the exact diameter and the nonlinear C²
   witness. The response norm can be any norm, including Frobenius. -/
theorem maximum_hidden_endpoint_variation
    {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E →L[ℝ] F) (B : E →L[ℝ] G) (D : F →L[ℝ] E)
    (hADA : A.comp (D.comp A) = A)
    (hsym : ∀ x y, inner (𝕜 := ℝ) (D (A x)) y = inner (𝕜 := ℝ) x (D (A y)))
    (rho : ℝ) (hrho : 0 ≤ rho)
    (y : E → F) (J : E → G)
    (hy : ContDiffAt ℝ 2 y 0) (hJ : ContDiffAt ℝ 2 J 0)
    (hDy : HasFDerivAt y A 0) (hDJ : HasFDerivAt J B 0) :
    sSup (equalDiagnosticResponses A B rho) =
        2*rho*‖B.comp (ContinuousLinearMap.id ℝ E-D.comp A)‖ ∧
    (0 < ‖B.comp (ContinuousLinearMap.id ℝ E-D.comp A)‖ →
      ∃ h : E, A h = 0 ∧ ‖h‖ = 1 ∧
        ‖B h‖ = ‖B.comp (ContinuousLinearMap.id ℝ E-D.comp A)‖ ∧
        (fun t : ℝ => y (t • h)-y 0) =O[𝓝 0] (fun t => t^2) ∧
        (fun t : ℝ => (1/2 : ℝ)*‖J (t • h)-J 0‖^2-
          (1/2 : ℝ)*‖B.comp (ContinuousLinearMap.id ℝ E-D.comp A)‖^2*t^2)
            =O[𝓝 0] (fun t => |t|^3)) := by
  exact ⟨hidden_diameter_penrose A B D hADA hsym rho hrho,
    fun hχ => nonlinear_hidden_witness A B D hADA hsym y J hy hJ hDy hDJ hχ⟩

theorem clipped_step_feasible (a b q sbar : ℝ) (hbar : 0 ≤ sbar) :
    max 0 (min sbar (stationaryStep a b q)) ∈ Icc (0 : ℝ) sbar :=
  ⟨le_max_left _ _, max_le hbar (min_le_left _ _)⟩

theorem zero_repair_minimizes_when_condition_fails (a b q sbar : ℝ)
    (ha : 0 < a) (hq : 0 ≤ q) (hb : b ≤ q) (hpi : sbar < Real.pi/2) :
    IsMinOn (stepBound a b q) (Icc (0 : ℝ) sbar) 0 := by
  intro s hs
  rw [stepBound_zero]
  rcases hs.1.eq_or_lt with heq | hpos
  · simp [← heq, stepBound_zero]
  · exact (stepBound_positive_if_b_le_q a b q s ha hq hb hpos (hs.2.trans_lt hpi)).le

/- Proposition 3: one statement packages existence, convexity, feasible
   minimization, and the proportional control range. -/
theorem nonzero_repair_and_proportion (a b q sbar : ℝ)
    (ha : 0 < a) (hq : 0 ≤ q) (hbar : 0 < sbar) (hpi : sbar < Real.pi/2) :
    ((∃ s ∈ Ioc (0 : ℝ) sbar, stepBound a b q s < 0) ↔ q < b) ∧
    (q < b → StrictConvexOn ℝ (Icc (0 : ℝ) sbar) (stepBound a b q) ∧
      IsMinOn (stepBound a b q) (Icc (0 : ℝ) sbar)
        (max 0 (min sbar (stationaryStep a b q))) ∧
      max 0 (min sbar (stationaryStep a b q))/sbar ∈ Icc (0 : ℝ) 1) := by
  refine ⟨stepBound_negative_exists_iff a b q sbar ha hq hbar hpi, ?_⟩
  intro hb
  refine ⟨stepBound_strictConvex a b q sbar ha hq hb hpi,
    clipped_stationaryStep_minimizes a b q sbar ha hq hb hbar hpi, ?_⟩
  have hs := clipped_step_feasible a b q sbar hbar.le
  exact ⟨div_nonneg hs.1 hbar.le, (div_le_one hbar).2 hs.2⟩

end PRA
