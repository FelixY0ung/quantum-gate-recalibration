import PRA.ToySmoothness

open Set
namespace PRA
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fourth_direction_partial_third (L : E → ℝ) (c h x : E) (hL : ContDiff ℝ ⊤ L) :
    fourthDirection L c h x = directionalJet 3 (fun y => fderiv ℝ L y c) h x := by
  let v : Fin 4 → E := Fin.snoc (fun _ : Fin 3 => h) c
  have he : v ∘ Fin.revPerm = Fin.cons c (fun _ : Fin 3 => h) := by
    funext i
    fin_cases i <;> rfl
  have hs : iteratedFDeriv ℝ 4 L x (v ∘ Fin.revPerm) = iteratedFDeriv ℝ 4 L x v :=
    hL.contDiffAt.iteratedFDeriv_comp_perm v Fin.revPerm
  rw [he] at hs
  change fourthDirection L c h x = iteratedFDeriv ℝ 4 L x v at hs
  rw [iteratedFDeriv_succ_apply_right] at hs
  have hinit : Fin.init v = (fun _ : Fin 3 => h) := by funext i; fin_cases i <;> rfl
  have hlast : v (Fin.last 3) = c := rfl
  rw [hinit, hlast] at hs
  have hg : ContDiffAt ℝ 3 (fderiv ℝ L) x := hL.contDiffAt.fderiv_right (by norm_num)
  have hv := congrArg (fun f => f (fun _ : Fin 3 => h))
    ((ContinuousLinearMap.apply ℝ ℝ c).iteratedFDeriv_comp_left hg le_rfl)
  change directionalJet 3 (fun y => fderiv ℝ L y c) h x =
    iteratedFDeriv ℝ 3 (fderiv ℝ L) x (fun _ => h) c at hv
  exact hs.trans hv.symm

theorem iterated_deriv_affine_line (L : E → ℝ) (b h : E) (N : ℕ) (hL : ContDiff ℝ N L)
    (n : ℕ) (hn : n ≤ N) (t : ℝ) :
    iteratedDeriv n (fun r => L (b + r • h)) t = directionalJet n L h (b + t • h) := by
  induction n generalizing t with
  | zero => simp [directionalJet]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (fun r => L (b + r • h)) =
        fun r => directionalJet n L h (b + r • h) := funext (ih (by omega))
    rw [he]
    exact (directional_jet_derivative n L b h t
      ((hL.of_le (show ((n + 1 : ℕ) : WithTop ℕ∞) ≤ N by exact_mod_cast hn)).contDiffAt)).deriv

theorem fourth_direction_partial_curve (L : E → ℝ) (c h x : E) (hL : ContDiff ℝ ⊤ L) :
    fourthDirection L c h x =
      iteratedDeriv 3 (fun t : ℝ => fderiv ℝ L (x + t • h) c) (0 : ℝ) := by
  rw [fourth_direction_partial_third L c h x hL]
  have hg : ContDiff ℝ 3 (fun y => fderiv ℝ L y c) :=
    (ContinuousLinearMap.apply ℝ ℝ c).contDiff.comp (hL.fderiv_right (by norm_num))
  simpa only [zero_smul, add_zero] using (iterated_deriv_affine_line _ x h 3 hg 3 (le_refl _) 0).symm

end
end PRA
