import Mathlib

namespace PRA

/-! The weak-duality argument in prop:mc-observation-bound is valid for
arbitrary functions admitting the stated remainder bounds. Thus we prove the
more general function-level statement, and also its supremum version. The
GKSL derivative bounds which justify those remainders are a separate task. -/

section Box
variable {ι : Type*} [Fintype ι]

noncomputable def boxSupport (mid rad lam : ι → ℝ) : ℝ :=
  ∑ i, (lam i * mid i + |lam i| * rad i)

theorem coordinate_box_bound (t mid rad lam : ℝ) (ht : |t-mid| ≤ rad) :
    lam*t ≤ lam*mid+|lam| * rad := by
  have h := (abs_mul lam (t-mid))
  have hupper := le_abs_self (lam*(t-mid))
  have hmul := mul_le_mul_of_nonneg_left ht (abs_nonneg lam)
  nlinarith

theorem box_support_bound (t mid rad lam : ι → ℝ)
    (ht : ∀ i, |t i-mid i| ≤ rad i) :
    (∑ i, lam i*t i) ≤ boxSupport mid rad lam := by
  exact Finset.sum_le_sum (fun i _ => coordinate_box_bound _ _ _ _ (ht i))

theorem expanded_interval (p p₀ t r lo hi ρ : ℝ)
    (hp : p = p₀+t+r) (hlo : lo ≤ p) (hhi : p ≤ hi) (hr : |r| ≤ ρ) :
    lo-p₀-ρ ≤ t ∧ t ≤ hi-p₀+ρ := by
  have hrs := abs_le.mp hr
  constructor <;> linarith [hrs.1, hrs.2]

theorem expanded_interval_midrad (p p₀ t r lo hi ρ : ℝ)
    (hp : p = p₀+t+r) (hlo : lo ≤ p) (hhi : p ≤ hi) (hr : |r| ≤ ρ) :
    |t-((lo+hi)/2-p₀)| ≤ (hi-lo)/2+ρ := by
  have h := expanded_interval p p₀ t r lo hi ρ hp hlo hhi hr
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

theorem box_support_zero (mid rad : ι → ℝ) :
    boxSupport mid rad 0 = 0 := by simp [boxSupport]

end Box

section WeakDuality
variable {E ι : Type*} [Fintype ι]

noncomputable def functionSupport (K : Set E) (f : E → ℝ) : ℝ := sSup (f '' K)

theorem le_functionSupport {K : Set E} {f : E → ℝ}
    (hb : BddAbove (f '' K)) {x : E} (hx : x ∈ K) :
    f x ≤ functionSupport K f :=
  le_csSup hb ⟨x, hx, rfl⟩

theorem exact_box_support (mid rad lam : ι → ℝ) (hr : ∀ i, 0 ≤ rad i) :
    functionSupport {t : ι → ℝ | ∀ i, |t i-mid i| ≤ rad i}
      (fun t => ∑ i, lam i*t i) = boxSupport mid rad lam := by
  classical
  let corner := fun i => mid i+(if 0 ≤ lam i then rad i else -rad i)
  have hc : ∀ i, |corner i-mid i| ≤ rad i := by
    intro i
    by_cases h : 0 ≤ lam i <;> simp [corner, h, abs_of_nonneg (hr i)]
  have hvalue : (∑ i, lam i*corner i) = boxSupport mid rad lam := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 ≤ lam i
    · simp [corner, h, abs_of_nonneg h, mul_add]
    · simp only [corner, if_neg h, abs_of_neg (lt_of_not_ge h)]
      ring
  have hb : BddAbove ((fun t => ∑ i, lam i*t i) ''
      {t : ι → ℝ | ∀ i, |t i-mid i| ≤ rad i}) := by
    refine ⟨boxSupport mid rad lam, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact box_support_bound t mid rad lam ht
  unfold functionSupport
  have hne : ((fun t => ∑ i, lam i*t i) ''
      {t : ι → ℝ | ∀ i, |t i-mid i| ≤ rad i}).Nonempty := by
    refine ⟨∑ i, lam i*corner i, ?_⟩
    exact ⟨corner, hc, rfl⟩
  apply le_antisymm
  · apply csSup_le hne
    rintro _ ⟨t, ht, rfl⟩
    exact box_support_bound t mid rad lam ht
  · rw [← hvalue]
    exact le_csSup hb ⟨corner, hc, rfl⟩

theorem observation_bound_pointwise
    (Ω : Set E) (F q r : E → ℝ) (t : E → ι → ℝ)
    (mid rad lam : ι → ℝ) (Δ ρ : ℝ) (x : E)
    (hΩ : x ∈ Ω)
    (hexpansion : F x = Δ+q x+r x)
    (hremainder : |r x| ≤ ρ)
    (hobs : ∀ i, |t x i-mid i| ≤ rad i)
    (hbounded : BddAbove ((fun u => q u-∑ i, lam i*t u i) '' Ω)) :
    F x ≤ Δ+boxSupport mid rad lam+ρ+
      functionSupport Ω (fun u => q u-∑ i, lam i*t u i) := by
  have hbox := box_support_bound (t x) mid rad lam hobs
  have hquad := le_functionSupport hbounded hΩ
  have hrem := le_trans (le_abs_self (r x)) hremainder
  linarith

theorem observation_bound_supremum
    (K Ω : Set E) (F q r : E → ℝ) (t : E → ι → ℝ)
    (mid rad lam : ι → ℝ) (Δ ρ : ℝ)
    (hK : K.Nonempty) (houter : K ⊆ Ω)
    (hexpansion : ∀ x ∈ K, F x = Δ+q x+r x)
    (hremainder : ∀ x ∈ K, |r x| ≤ ρ)
    (hobs : ∀ x ∈ K, ∀ i, |t x i-mid i| ≤ rad i)
    (hbounded : BddAbove ((fun u => q u-∑ i, lam i*t u i) '' Ω)) :
    functionSupport K F ≤ Δ+boxSupport mid rad lam+ρ+
      functionSupport Ω (fun u => q u-∑ i, lam i*t u i) := by
  apply csSup_le (hK.image F)
  rintro _ ⟨x, hx, rfl⟩
  exact observation_bound_pointwise Ω F q r t mid rad lam Δ ρ x
    (houter hx) (hexpansion x hx) (hremainder x hx) (hobs x hx) hbounded

theorem zero_multiplier_recovers_pair
    (Ω : Set E) (q : E → ℝ) (t : E → ι → ℝ)
    (mid rad : ι → ℝ) (Δ ρ : ℝ) :
    Δ+boxSupport mid rad 0+ρ+
      functionSupport Ω (fun u => q u-∑ i, (0 : ι → ℝ) i*t u i) =
      Δ+ρ+functionSupport Ω q := by simp [boxSupport]

end WeakDuality

/- The confidence statement is about a joint event. No independence of a
   data-dependent action from the data is required or assumed. -/
theorem harmful_deployment_subset_failure
    {Ω : Type*} (good deploy : Set Ω) (loss upper : Ω → ℝ)
    (hvalid : ∀ ω ∈ good, loss ω ≤ upper ω)
    (hdeploy : ∀ ω ∈ deploy, upper ω < 0) :
    {ω | ω ∈ deploy ∧ 0 ≤ loss ω} ⊆ goodᶜ := by
  intro ω hbad hgood
  have h1 := hvalid ω hgood
  have h2 := hdeploy ω hbad.1
  linarith [hbad.2]

theorem joint_risk_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (good deploy : Set Ω) (loss upper : Ω → ℝ) (δ : ENNReal)
    (hcoverage : μ goodᶜ ≤ δ)
    (hvalid : ∀ ω ∈ good, loss ω ≤ upper ω)
    (hdeploy : ∀ ω ∈ deploy, upper ω < 0) :
    μ {ω | ω ∈ deploy ∧ 0 ≤ loss ω} ≤ δ := by
  exact (MeasureTheory.measure_mono
    (harmful_deployment_subset_failure good deploy loss upper hvalid hdeploy)).trans hcoverage

end PRA
