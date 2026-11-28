import PRA.GaussianRiskLaw

open MeasureTheory ProbabilityTheory
namespace PRA

theorem gaussian_vector_map_law {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (mu : Measure Ω) (X : Ω → ι → ℝ) (hXm : Measurable X)
    (m : ι → ℝ) (P : Matrix ι ι ℝ) (h : GaussianProjections mu X m P) :
    GaussianProjections (mu.map X) id m P := by
  refine ⟨h.symmetric, h.nonnegative, ?_⟩
  intro a
  change (mu.map X).map (fun x => ∑ i, a i*x i) = _
  rw [Measure.map_map (show Measurable (fun x : ι → ℝ => ∑ i, a i*x i) by fun_prop) hXm]
  exact h.law a

theorem gaussian_vector_translation {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (mu : Measure Ω) (X : Ω → ι → ℝ) (m c : ι → ℝ) (P : Matrix ι ι ℝ)
    (h : GaussianProjections mu X m P) :
    GaussianProjections mu (fun w => X w+c) (m+c) P := by
  refine ⟨h.symmetric, h.nonnegative, ?_⟩
  intro a
  have hh := gaussian_affine_projection_law mu X m P h a (∑ i, a i*c i)
  simpa only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_comm] using hh

theorem gaussian_translated_law {ι : Type*} [Fintype ι]
    (rLaw : Measure (ι → ℝ)) (m c : ι → ℝ) (P : Matrix ι ι ℝ)
    (h : GaussianProjections rLaw id m P) :
    GaussianProjections (rLaw.map (fun r => r+c)) id (m+c) P :=
  gaussian_vector_map_law rLaw (fun r => r+c) (by fun_prop) _ P
    (gaussian_vector_translation rLaw id m c P h)

end PRA
