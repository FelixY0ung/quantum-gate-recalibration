import Mathlib

namespace PRA
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- The Hilbert--Schmidt identity behind the pure-target Choi loss formula.
   Instantiation by normalized Hermitian Choi matrices is separately tracked. -/
theorem pure_target_loss_identity (J target : E) (ht : ‖target‖ = 1) :
    1-inner (𝕜 := ℝ) target J = ‖J-target‖^2/2+(1-‖J‖^2)/2 := by
  have hn := norm_sub_sq_real J target
  have hi := real_inner_comm J target
  rw [ht] at hn
  linarith

/- Centering the pure target by the trace direction gives the sharper
   sqrt(1-1/D²) factor. htrace is trace preservation in Hilbert coordinates;
   hsize/hpair are the identity and pure-target normalization identities. -/
theorem centered_target_bound (target identity delta : E) (d : ℝ)
    (ht : ‖target‖ = 1) (hsize : ‖identity‖^2 = d)
    (hpair : inner (𝕜 := ℝ) target identity = d)
    (htrace : inner (𝕜 := ℝ) identity delta = 0) :
    |inner (𝕜 := ℝ) target delta| ≤ Real.sqrt (1-d)*‖delta‖ := by
  have hn : ‖target-identity‖^2 = 1-d := by
    rw [norm_sub_sq_real, ht, hsize, hpair]
    ring
  have hroot : ‖target-identity‖ = Real.sqrt (1-d) := by
    rw [← hn, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hcenter : inner (𝕜 := ℝ) (target-identity) delta = inner (𝕜 := ℝ) target delta := by
    simp [inner_sub_left, htrace]
  rw [← hcenter]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hroot])

theorem quadratic_loss_change_operator (W : E →L[ℝ] E)
    (hsym : ∀ u v, inner (𝕜 := ℝ) (W u) v = inner (𝕜 := ℝ) u (W v))
    (x c : E) :
    inner (𝕜 := ℝ) (x-c) (W (x-c))-inner (𝕜 := ℝ) x (W x) =
      inner (𝕜 := ℝ) c (W c)-2*inner (𝕜 := ℝ) x (W c) := by
  have hc : inner (𝕜 := ℝ) c (W x) = inner (𝕜 := ℝ) x (W c) := by
    rw [← hsym, real_inner_comm]
  simp only [map_sub, inner_sub_left, inner_sub_right, hc]
  ring

/- General-dimensional algebra of the standard covariance rank-one update.
   The Gaussian conditioning theorem which supplies this update is separate. -/
theorem c_opt_rank_one_identity (P : E →L[ℝ] E)
    (hsym : ∀ u v, inner (𝕜 := ℝ) (P u) v = inner (𝕜 := ℝ) u (P v))
    (h w : E) (variance : ℝ) :
    4*inner (𝕜 := ℝ) w (P w)-
      4*inner (𝕜 := ℝ) w
        (P w-(inner (𝕜 := ℝ) (P h) w/(variance+inner (𝕜 := ℝ) h (P h))) • P h) =
    4*(inner (𝕜 := ℝ) h (P w))^2/(variance+inner (𝕜 := ℝ) h (P h)) := by
  have hc : inner (𝕜 := ℝ) w (P h) = inner (𝕜 := ℝ) h (P w) := by
    rw [real_inner_comm, hsym]
  simp only [inner_sub_right, inner_smul_right, hc, hsym]
  ring

theorem c_opt_rank_one_nonnegative (P : E →L[ℝ] E) (h w : E) (variance : ℝ)
    (hden : 0 < variance+inner (𝕜 := ℝ) h (P h)) :
    0 ≤ 4*(inner (𝕜 := ℝ) h (P w))^2/(variance+inner (𝕜 := ℝ) h (P h)) := by
  positivity

end
end PRA
