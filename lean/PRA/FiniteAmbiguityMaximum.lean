import PRA.FiniteAmbiguity

namespace PRA
section
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem finite_ambiguity_maximum_exists
    (A : E →L[ℝ] F) (B : E →L[ℝ] G) (W : F →L[ℝ] F)
    (rho t scale : ℝ) (hrho : 0 ≤ rho) (ht : 0 ≤ t) :
    ∃ x : E, ‖x‖ ≤ rho ∧ scale*‖W (A x)‖ ≤ t ∧
      sSup (finiteResponses A B W rho t scale) = ‖B x‖ := by
  let K := Metric.closedBall (0 : E) rho ∩ {x : E | scale*‖W (A x)‖ ≤ t}
  have hclosed : IsClosed {x : E | scale*‖W (A x)‖ ≤ t} :=
    isClosed_le (by fun_prop) continuous_const
  have hcompact : IsCompact K := (isCompact_closedBall (0 : E) rho).inter_right hclosed
  have hne : K.Nonempty := ⟨0, by simp [K, hrho, ht]⟩
  obtain ⟨x, hx, hmax⟩ := hcompact.exists_isMaxOn hne B.continuous.norm.continuousOn
  have hxr : ‖x‖ ≤ rho := by simpa using hx.1
  have hxn : scale*‖W (A x)‖ ≤ t := hx.2
  have hupper : ∀ z ∈ finiteResponses A B W rho t scale, z ≤ ‖B x‖ := by
    rintro z ⟨y, hy, hn, rfl⟩
    exact hmax ⟨by simpa using hy, hn⟩
  have hmem : ‖B x‖ ∈ finiteResponses A B W rho t scale := ⟨x, hxr, hxn, rfl⟩
  refine ⟨x, hxr, hxn, le_antisymm (csSup_le ⟨_, hmem⟩ hupper) ?_⟩
  exact le_csSup ⟨_, hupper⟩ hmem

end
end PRA
