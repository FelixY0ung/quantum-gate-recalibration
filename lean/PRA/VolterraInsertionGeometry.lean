import PRA.AmplifiedInputMap
import PRA.MatrixIntervalGeometry
import PRA.VolterraPiecewiseModel
import PRA.VolterraHigherDerivatives

open Set MeasureTheory Matrix
open scoped Matrix.L2OpNorm
namespace PRA
section
variable {n k E : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (T : ℝ) (hT : 0 ≤ T)
  (U : C(EvolutionTime T × EvolutionTime T, QuantumOperator n))
  (B : ℝ → E →L[ℝ] QuantumOperator n) (hB : Integrable B (evolutionTimeMeasure T))
  (y0 : C(EvolutionTime T, QuantumOperator n))

theorem ordered_volterra_amplified_hermitian
    (hUcp : ∀ t s : EvolutionTime T, (s : ℝ) ≤ t → channelCompletelyPositive (U (t, s)).toLinearMap)
    (hBstar : ∀ a s X, B s a Xᴴ = (B s a X)ᴴ)
    (hycp : ∀ t : EvolutionTime T, channelCompletelyPositive (y0 t).toLinearMap)
    (directions : List E) (t : EvolutionTime T)
    (X : Matrix (n × k) (n × k) ℂ) (hX : X.IsHermitian) :
    (amplifiedInputMap X (orderedVolterraPath T hT U B hB y0 directions t)).IsHermitian := by
  induction directions generalizing t with
  | nil =>
    exact positive_map_hermiticity (matrixAmplification (y0 t).toLinearMap)
      (channel_cp_amplification_positive _ (hycp t)) X hX
  | cons a rest ih =>
    let g : ℝ → QuantumOperator n := fun s => U (t, Set.projIcc 0 T hT s) * B s a *
      orderedVolterraPath T hT U B hB y0 rest (Set.projIcc 0 T hT s)
    have hi : IntervalIntegrable g volume 0 t :=
      volterra_kernel_interval_integrable T hT U _ (hB.apply_continuousLinearMap a)
        (orderedVolterraPath T hT U B hB y0 rest) t 0 t (le_refl _) t.property.1 t.property.2
    have hIm : IntervalIntegrable (fun s => amplifiedInputMap X (g s)) volume 0 t :=
      ⟨(amplifiedInputMap X).integrable_comp hi.1, (amplifiedInputMap X).integrable_comp hi.2⟩
    rw [ordered_volterra_path_cons, ← (amplifiedInputMap X).intervalIntegral_comp_comm hi]
    apply matrix_hermitian_interval_integral _ 0 t t.property.1 hIm
    intro s hs
    have hst : ((Set.projIcc 0 T hT s : EvolutionTime T) : ℝ) ≤ t := by
      simpa only [Set.projIcc_of_mem hT ⟨hs.1.le, hs.2.trans t.property.2⟩] using hs.2
    change (amplifiedInputMap X (g s)).IsHermitian
    dsimp only [g]
    rw [mul_assoc, amplified_input_product, amplified_input_product]
    apply positive_map_hermiticity _ (channel_cp_amplification_positive _ (hUcp t _ hst))
    change (matrixAmplification (B s a).toLinearMap (amplifiedInputMap X
      (orderedVolterraPath T hT U B hB y0 rest (Set.projIcc 0 T hT s)))).IsHermitian
    change (matrixAmplification (B s a).toLinearMap _ )ᴴ = _
    rw [← amplification_star_preserving _ (hBstar a s), ih]

theorem ordered_volterra_amplified_traceless
    (hUtp : ∀ t s : EvolutionTime T, (s : ℝ) ≤ t → ∀ Y, trace (U (t, s) Y) = trace Y)
    (hBtrace : ∀ a s Y, trace (B s a Y) = 0)
    (a : E) (rest : List E) (t : EvolutionTime T) (X : Matrix (n × k) (n × k) ℂ) :
    trace (amplifiedInputMap X (orderedVolterraPath T hT U B hB y0 (a :: rest) t)) = 0 := by
  let g : ℝ → QuantumOperator n := fun s => U (t, Set.projIcc 0 T hT s) * B s a *
    orderedVolterraPath T hT U B hB y0 rest (Set.projIcc 0 T hT s)
  have hi : IntervalIntegrable g volume 0 t :=
    volterra_kernel_interval_integrable T hT U _ (hB.apply_continuousLinearMap a)
      (orderedVolterraPath T hT U B hB y0 rest) t 0 t (le_refl _) t.property.1 t.property.2
  have hIm : IntervalIntegrable (fun s => amplifiedInputMap X (g s)) volume 0 t :=
    ⟨(amplifiedInputMap X).integrable_comp hi.1, (amplifiedInputMap X).integrable_comp hi.2⟩
  rw [ordered_volterra_path_cons, ← (amplifiedInputMap X).intervalIntegral_comp_comm hi]
  apply matrix_traceless_interval_integral _ 0 t t.property.1 hIm
  intro s hs
  have hst : ((Set.projIcc 0 T hT s : EvolutionTime T) : ℝ) ≤ t := by
    simpa only [Set.projIcc_of_mem hT ⟨hs.1.le, hs.2.trans t.property.2⟩] using hs.2
  change trace (amplifiedInputMap X (g s)) = 0
  dsimp only [g]
  rw [mul_assoc, amplified_input_product, amplified_input_product,
    amplification_trace_preserving _ (hUtp t _ hst),
    amplification_trace_annihilating _ (hBtrace a s)]

end
end PRA
