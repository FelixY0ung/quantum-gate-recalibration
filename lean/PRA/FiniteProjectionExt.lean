import Mathlib

open MeasureTheory
namespace PRA

theorem finite_vector_measure_ext {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu nu : Measure (ι → ℝ)) [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (h : ∀ a : ι → ℝ,
      mu.map (fun x => ∑ i, a i*x i) = nu.map (fun x => ∑ i, a i*x i)) : mu = nu := by
  let B := Matrix.toBilin' (1 : Matrix ι ι ℝ)
  have hc : Continuous (fun p : (ι → ℝ) × (ι → ℝ) => B p.1 p.2) := by
    simp only [B, Matrix.toBilin'_apply', Matrix.one_mulVec, dotProduct]
    fun_prop
  have hn : ∀ v : ι → ℝ, v ≠ 0 → B v ≠ 0 := by
    intro v hv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    apply DFunLike.ne_iff.2
    refine ⟨Pi.single i 1, ?_⟩
    simpa only [B, Matrix.toBilin'_apply', Matrix.one_mulVec,
      dotProduct_single, mul_one, LinearMap.zero_apply, Pi.zero_apply] using hi
  apply ext_of_integral_char_eq Real.continuous_probChar Real.probChar_ne_one
    (L := B) hn hc
  intro a
  have hh := congrArg (fun m : Measure ℝ => ∫ z, Complex.exp ((z : ℂ)*Complex.I) ∂m) (h a)
  dsimp only at hh
  rw [integral_map ((show Measurable (fun x : ι → ℝ => ∑ i, a i*x i) by fun_prop).aemeasurable)
    ((show Measurable (fun z : ℝ =>
    Complex.exp ((z : ℂ)*Complex.I)) by fun_prop).aestronglyMeasurable),
    integral_map ((show Measurable (fun x : ι → ℝ => ∑ i, a i*x i) by fun_prop).aemeasurable)
      ((show Measurable (fun z : ℝ =>
      Complex.exp ((z : ℂ)*Complex.I)) by fun_prop).aestronglyMeasurable)] at hh
  simpa only [BoundedContinuousFunction.char_apply, Real.probChar_apply,
    B, Matrix.toBilin'_apply', Matrix.one_mulVec, dotProduct, mul_comm] using hh

noncomputable def sumVectorEquiv (ι κ : Type*) :
    ((ι → ℝ) × (κ → ℝ)) ≃ᵐ ((ι ⊕ κ) → ℝ) where
  toEquiv := (Equiv.sumArrowEquivProdArrow ι κ ℝ).symm
  measurable_toFun := by
    apply measurable_pi_lambda
    intro i
    cases i with
    | inl i =>
      change Measurable (fun p : (ι → ℝ) × (κ → ℝ) => p.1 i)
      exact (measurable_pi_apply i).comp measurable_fst
    | inr i =>
      change Measurable (fun p : (ι → ℝ) × (κ → ℝ) => p.2 i)
      exact (measurable_pi_apply i).comp measurable_snd
  measurable_invFun := by
    apply Measurable.prodMk
    · exact measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
    · exact measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

theorem pair_vector_measure_ext {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (mu nu : Measure ((ι → ℝ) × (κ → ℝ))) [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (h : ∀ (a : ι → ℝ) (b : κ → ℝ),
      mu.map (fun p => (∑ i, a i*p.1 i)+(∑ j, b j*p.2 j)) =
        nu.map (fun p => (∑ i, a i*p.1 i)+(∑ j, b j*p.2 j))) : mu = nu := by
  apply MeasurableEquiv.map_measurableEquiv_injective (sumVectorEquiv ι κ)
  apply finite_vector_measure_ext
  intro c
  rw [Measure.map_map (by fun_prop) (sumVectorEquiv ι κ).measurable,
    Measure.map_map (by fun_prop) (sumVectorEquiv ι κ).measurable]
  simpa only [Function.comp_apply, Fintype.sum_sum_type, sumVectorEquiv,
    MeasurableEquiv.coe_mk, Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr] using
      h (fun i => c (Sum.inl i)) (fun j => c (Sum.inr j))

end PRA
