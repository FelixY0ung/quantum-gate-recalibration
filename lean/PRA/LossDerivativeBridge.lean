import PRA.ChoiDerivativeBridge

open Matrix Filter
open scoped Topology Matrix.L2OpNorm ComplexOrder
namespace PRA

theorem iterated_derivative_const_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) (q : ℕ) (v : Fin (q + 1) → E)
    (hf : ContDiffAt ℝ (q + 1) f x) (c : ℝ) :
    iteratedFDeriv ℝ (q + 1) (fun y => c - f y) x v = -iteratedFDeriv ℝ (q + 1) f x v := by
  have he : (fun y => c - f y) = (fun _ => c) + (-f) := rfl
  have ha := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := q + 1) (x := x)
    (f := fun _ : E => c) (g := -f) contDiffAt_const hf.neg
  rw [he, ha, iteratedFDeriv_succ_const,
    iteratedFDeriv_neg_apply]
  simp

theorem channel_target_loss_iterated_derivative_half {d : ℕ} [NeZero d] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → QuantumOperator (Fin d)) (x : E) (q : ℕ) (v : Fin (q + 1) → E)
    (hf : ContDiffAt ℝ (q + 1) f x)
    (hphys : ∀ᶠ y in 𝓝 x, channelCompletelyPositive (f y).toLinearMap ∧
      ∀ X, trace (f y X) = trace X)
    (hb : DiamondBounded (iteratedFDeriv ℝ (q + 1) f x v).toLinearMap)
    (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hM : M.PosSemidef) (hI : (1 - M).PosSemidef) :
    |iteratedFDeriv ℝ (q + 1) (fun y => 1 - (trace (M * normalizedChoi (f y))).re) x v| ≤
      allFiniteDiamondNorm (iteratedFDeriv ℝ (q + 1) f x v).toLinearMap / 2 := by
  have hj : ContDiffAt ℝ (q + 1) (fun y => normalizedChoi (f y)) x :=
    (normalizedChoiMap (n := Fin d)).contDiff.contDiffAt.comp x hf
  have hp : ContDiffAt ℝ (q + 1) (fun y => (trace (M * normalizedChoi (f y))).re) x :=
    (matrixTracePair M).contDiff.contDiffAt.comp x hj
  rw [iterated_derivative_const_sub _ x q v hp 1, abs_neg]
  exact channel_effect_iterated_derivative_half f x q v hf hphys hb M hM hI

end PRA
