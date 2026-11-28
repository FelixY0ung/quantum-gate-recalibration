import PRA.GaussianDirectionSplit
import PRA.GaussianTranslation

open MeasureTheory ProbabilityTheory Matrix
namespace PRA

def directionRebuild {ι : Type*} (q : ι → ℝ) (p : ℝ × (ι → ℝ)) : ι → ℝ :=
  p.2+p.1 • q

theorem gaussian_direction_model {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu : Measure (ι → ℝ)) [IsProbabilityMeasure mu] (q : ι → ℝ) (a : ℝ)
    (hq : dotProduct q q = 1) (h : GaussianProjections mu id (a • q) 1) :
    mu = ((gaussianReal a 1).prod (mu.map (fun x => directionResidual q*ᵥx))).map
      (directionRebuild q) := by
  have hd := gaussian_direction_decomposition mu id measurable_id q a hq h
  have hm : Measurable (fun x : ι → ℝ =>
      (dotProduct q x,directionResidual q*ᵥx)) := by fun_prop
  have hj := (indepFun_iff_map_prod_eq_prod_map_map
    (show Measurable (fun x : ι → ℝ => dotProduct q x) by fun_prop).aemeasurable
    (show Measurable (fun x : ι → ℝ => directionResidual q*ᵥx) by fun_prop).aemeasurable).1 hd.2.2
  have hz : mu.map (fun x => dotProduct q x) = gaussianReal a 1 := hd.1
  rw [hz] at hj
  have hr : Measurable (directionRebuild q) := by unfold directionRebuild; fun_prop
  have hh := Measure.map_map hr hm (μ := mu)
  have he : directionRebuild q ∘ (fun x => (dotProduct q x,directionResidual q*ᵥx)) = id := by
    funext x
    exact (direction_reconstruction q x).symm
  rw [he,Measure.map_id,hj] at hh
  exact hh.symm

theorem gaussian_direction_residual_common {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu nu : Measure (ι → ℝ)) [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (q : ι → ℝ) (a b : ℝ) (hq : dotProduct q q = 1)
    (hm : GaussianProjections mu id (a • q) 1)
    (hn : GaussianProjections nu id (b • q) 1) :
    mu.map (fun x => directionResidual q*ᵥx) = nu.map (fun x => directionResidual q*ᵥx) := by
  have hmR := (gaussian_direction_decomposition mu id measurable_id q a hq hm).2.1
  have hnR := (gaussian_direction_decomposition nu id measurable_id q b hq hn).2.1
  have hmeas : Measurable (fun x : ι → ℝ => directionResidual q*ᵥx) := by fun_prop
  have hml := gaussian_vector_map_law mu _ hmeas 0 _ hmR
  have hnl := gaussian_vector_map_law nu _ hmeas 0 _ hnR
  haveI : IsProbabilityMeasure (mu.map (fun x => directionResidual q*ᵥx)) :=
    isProbabilityMeasure_map hmeas.aemeasurable
  haveI : IsProbabilityMeasure (nu.map (fun x => directionResidual q*ᵥx)) :=
    isProbabilityMeasure_map hmeas.aemeasurable
  apply finite_vector_measure_ext
  intro c
  exact (hml.law c).trans (hnl.law c).symm

end PRA
