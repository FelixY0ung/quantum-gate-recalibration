import PRA.RankOneMetric

namespace PRA

theorem rank_one_curve_derivative {n : Type*} [Fintype n]
    (f : ℝ → EuclideanSpace ℂ n) (v : EuclideanSpace ℂ n) (t : ℝ)
    (hf : HasDerivAt f v t) :
    HasDerivAt (fun r => matrixHilbertEquiv n n (matrixRankOne (f r) (f r)))
      (matrixHilbertEquiv n n (matrixRankOne v (f t)+matrixRankOne (f t) v)) t := by
  have hcoord (i : n) : HasDerivAt (fun r => f r i) (v i) t :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : n => ℂ) i).hasFDerivAt.comp_hasDerivAt t hf
  have hraw : HasDerivAt (fun r => fun ij : n × n => f r ij.1*star (f r ij.2))
      (fun ij : n × n => v ij.1*star (f t ij.2)+f t ij.1*star (v ij.2)) t := by
    apply hasDerivAt_pi.2
    rintro ⟨i,j⟩
    have hc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hcoord j)
    simpa only [matrixRankOne, Matrix.add_apply, Complex.star_def] using (hcoord i).mul hc
  let e : EuclideanSpace ℂ (n × n) ≃L[ℝ] (n × n → ℂ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : n × n => ℂ)
  exact e.symm.hasFDerivAt.comp_hasDerivAt t hraw

end PRA
