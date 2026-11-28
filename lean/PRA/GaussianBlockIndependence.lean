import PRA.FiniteProjectionExt
import PRA.GaussianIndependentSum

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace PRA

theorem gaussian_block_independence {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (mu : Measure Ω) [IsProbabilityMeasure mu] (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ)
    (hXm : Measurable X) (hYm : Measurable Y)
    (mx : ι → ℝ) (my : κ → ℝ) (P : Matrix ι ι ℝ) (Q : Matrix κ κ ℝ)
    (hX : GaussianProjections mu X mx P) (hY : GaussianProjections mu Y my Q)
    (hjoint : ∀ (a : ι → ℝ) (b : κ → ℝ),
      mu.map (fun w => (∑ i, a i*X w i)+(∑ j, b j*Y w j)) =
        gaussianReal ((∑ i, a i*mx i)+(∑ j, b j*my j))
          ((⟨∑ i, ∑ j, a i*P i j*a j, hX.nonnegative a⟩ : ℝ≥0)+
           (⟨∑ i, ∑ j, b i*Q i j*b j, hY.nonnegative b⟩ : ℝ≥0))) :
    IndepFun X Y mu := by
  let px := mu.map X
  let py := mu.map Y
  haveI : IsProbabilityMeasure px := isProbabilityMeasure_map hXm.aemeasurable
  haveI : IsProbabilityMeasure py := isProbabilityMeasure_map hYm.aemeasurable
  let nu := px.prod py
  haveI : IsProbabilityMeasure nu := inferInstanceAs (IsProbabilityMeasure (px.prod py))
  have hfst : IndepFun (Prod.fst : (ι → ℝ) × (κ → ℝ) → ι → ℝ)
      (Prod.snd : (ι → ℝ) × (κ → ℝ) → κ → ℝ) nu := by
    apply (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable).2
    simp [nu]
  apply (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).2
  apply pair_vector_measure_ext
  intro a b
  have ham : Measurable (fun x : ι → ℝ => ∑ i, a i*x i) := by fun_prop
  have hbm : Measurable (fun y : κ → ℝ => ∑ i, b i*y i) := by fun_prop
  have hax : nu.map (fun p => ∑ i, a i*p.1 i) =
      gaussianReal (∑ i, a i*mx i) ⟨∑ i, ∑ j, a i*P i j*a j, hX.nonnegative a⟩ := by
    calc
      _ = (nu.map Prod.fst).map (fun x => ∑ i, a i*x i) := (Measure.map_map ham measurable_fst).symm
      _ = px.map (fun x => ∑ i, a i*x i) := by simp [nu]
      _ = _ := by
        change (mu.map X).map (fun x => ∑ i, a i*x i) = _
        rw [Measure.map_map ham hXm]
        exact hX.law a
  have hby : nu.map (fun p => ∑ i, b i*p.2 i) =
      gaussianReal (∑ i, b i*my i) ⟨∑ i, ∑ j, b i*Q i j*b j, hY.nonnegative b⟩ := by
    calc
      _ = (nu.map Prod.snd).map (fun y => ∑ i, b i*y i) := (Measure.map_map hbm measurable_snd).symm
      _ = py.map (fun y => ∑ i, b i*y i) := by simp [nu]
      _ = _ := by
        change (mu.map Y).map (fun y => ∑ i, b i*y i) = _
        rw [Measure.map_map hbm hYm]
        exact hY.law b
  have hprod := gaussian_independent_sum nu
    (fun p => ∑ i, a i*p.1 i) (fun p => ∑ j, b j*p.2 j)
    _ _ _ _ hax hby (hfst.comp ham hbm)
  have hm : Measurable (fun p : (ι → ℝ) × (κ → ℝ) =>
      (∑ i, a i*p.1 i)+(∑ j, b j*p.2 j)) := by fun_prop
  rw [Measure.map_map hm (hXm.prodMk hYm)]
  exact (hjoint a b).trans hprod.symm

end PRA
