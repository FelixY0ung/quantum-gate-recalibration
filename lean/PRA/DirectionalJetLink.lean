import PRA.AnalyticCoefficients

namespace PRA
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem line_first_derivative (L : E → ℝ) (hs : ContDiff ℝ 2 L) (b h : E) (t : ℝ) :
    HasDerivAt (fun r => L (b+r • h)) (directionalJet 1 L h (b+t • h)) t := by
  simpa [directionalJet] using directional_jet_derivative 0 L b h t
    ((hs.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)).contDiffAt)

theorem line_second_derivative (L : E → ℝ) (hs : ContDiff ℝ 2 L) (b h : E) (t : ℝ) :
    HasDerivAt (deriv (fun r => L (b+r • h)))
      (directionalJet 2 L h (b+t • h)) t := by
  have heq : deriv (fun r : ℝ => L (b+r • h)) =
      fun r : ℝ => directionalJet 1 L h (b+r • h) := by
    funext r
    exact (line_first_derivative L hs b h r).deriv
  rw [heq]
  exact directional_jet_derivative 1 L b h t hs.contDiffAt

theorem paired_curve_first_second (L : E → ℝ) (hs : ContDiff ℝ 2 L) (b0 b1 h : E) (t : ℝ) :
    deriv (pairedCurve L b0 b1 h) t = pairedJet 1 L b0 b1 h t ∧
    deriv (deriv (pairedCurve L b0 b1 h)) t = pairedJet 2 L b0 b1 h t := by
  have hfirst (r : ℝ) : HasDerivAt (pairedCurve L b0 b1 h)
      (pairedJet 1 L b0 b1 h r) r :=
    (line_first_derivative L hs b0 h r).sub (line_first_derivative L hs b1 h r)
  refine ⟨(hfirst t).deriv, ?_⟩
  have heq : deriv (pairedCurve L b0 b1 h) = pairedJet 1 L b0 b1 h :=
    funext (fun r => (hfirst r).deriv)
  rw [heq]
  exact (paired_jet_derivative 1 L b0 b1 h t hs.contDiffAt hs.contDiffAt).deriv

end
end PRA
