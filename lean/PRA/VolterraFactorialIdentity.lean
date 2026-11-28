import PRA.VolterraSymmetry

open Set MeasureTheory
namespace PRA
section
variable {A E : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (T : ℝ) (hT : 0 ≤ T)

theorem symmetric_volterra_repeated_direction
    (U : C(EvolutionTime T × EvolutionTime T, A))
    (B : ℝ → E →L[ℝ] A) (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A)) (q : ℕ) (h : E) :
    symmetricVolterraPath T hT U B hB y0 (fun _ : Fin q => h) =
      q.factorial • orderedVolterraPath T hT U B hB y0 (List.replicate q h) := by
  simp [symmetricVolterraPath, List.ofFn_const, Fintype.card_perm]

theorem symmetric_volterra_repeated_norm
    (U : C(EvolutionTime T × EvolutionTime T, A))
    (B : ℝ → E →L[ℝ] A) (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A)) (q : ℕ) (h : E) (t : EvolutionTime T) :
    ‖symmetricVolterraPath T hT U B hB y0 (fun _ : Fin q => h) t‖ =
      (q.factorial : ℝ) * ‖orderedVolterraPath T hT U B hB y0 (List.replicate q h) t‖ := by
  rw [symmetric_volterra_repeated_direction]
  change ‖q.factorial • orderedVolterraPath T hT U B hB y0 (List.replicate q h) t‖ = _
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul]
  simp

theorem ordered_volterra_factorial_from_symmetric_bound
    (U : C(EvolutionTime T × EvolutionTime T, A))
    (B : ℝ → E →L[ℝ] A) (hB : Integrable B (evolutionTimeMeasure T))
    (y0 : C(EvolutionTime T, A)) (q : ℕ) (h : E) (t : EvolutionTime T) (M : ℝ)
    (hb : ‖symmetricVolterraPath T hT U B hB y0 (fun _ : Fin q => h) t‖ ≤ M) :
    ‖orderedVolterraPath T hT U B hB y0 (List.replicate q h) t‖ ≤ M / (q.factorial : ℝ) := by
  rw [symmetric_volterra_repeated_norm] at hb
  exact (le_div_iff₀ (show (0 : ℝ) < q.factorial by exact_mod_cast Nat.factorial_pos q)).mpr
    (by simpa only [mul_comm] using hb)

end
end PRA
