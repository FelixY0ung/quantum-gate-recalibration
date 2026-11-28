import PRA.BatchInformationAlgebra

open MeasureTheory ProbabilityTheory Matrix
namespace PRA

noncomputable def batchPrecision {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq ι]
    {κ : J → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    (P : Matrix ι ι ℝ) (R : ∀ j, Matrix (κ j) (κ j) ℝ) (H : ∀ j, Matrix (κ j) ι ℝ) :=
  P⁻¹+∑ j, (H j)ᵀ*(R j)⁻¹*H j

noncomputable def batchInformation {J ι : Type*} [Fintype J]
    {κ : J → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    (R : ∀ j, Matrix (κ j) (κ j) ℝ) (H : ∀ j, Matrix (κ j) ι ℝ)
    (y : (Σ j, κ j) → ℝ) : ι → ℝ :=
  ∑ j, ((H j)ᵀ*(R j)⁻¹)*ᵥ(fun k => y ⟨j,k⟩)

theorem batch_precision_posdef {J ι : Type*}
    [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    {κ : J → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    (P : Matrix ι ι ℝ) (R : ∀ j, Matrix (κ j) (κ j) ℝ) (H : ∀ j, Matrix (κ j) ι ℝ)
    (hP : P.PosDef) (hR : ∀ j, (R j).PosDef) : (batchPrecision P R H).PosDef := by
  simpa only [stacked_information_precision R hR H] using
    posterior_precision_posdef P (Matrix.blockDiagonal' R) (stackedResponse H) hP
      (block_diagonal_posdef R hR)

theorem independent_batch_gaussian_posterior {Ω J ι : Type*} [MeasurableSpace Ω]
    [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    {κ : J → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (X : Ω → ι → ℝ) (E : ∀ j, Ω → κ j → ℝ)
    (hXm : Measurable X) (hEm : ∀ j, Measurable (E j))
    (P : Matrix ι ι ℝ) (R : ∀ j, Matrix (κ j) (κ j) ℝ) (H : ∀ j, Matrix (κ j) ι ℝ)
    (hP : P.PosDef) (hR : ∀ j, (R j).PosDef)
    (hX : GaussianProjections mu X 0 P) (hE : ∀ j, GaussianProjections mu (E j) 0 (R j))
    (hEI : iIndepFun E mu)
    (hXI : IndepFun X (fun w (p : Σ j, κ j) => E p.1 w p.2) mu) :
    ∀ᵐ y ∂mu.map (fun w => stackedResponse H*ᵥX w+stackedData (fun j => E j w)),
      GaussianProjections
        (condDistrib X (fun w => stackedResponse H*ᵥX w+stackedData (fun j => E j w)) mu y)
        id ((batchPrecision P R H)⁻¹*ᵥbatchInformation R H y) (batchPrecision P R H)⁻¹ := by
  have hEM : Measurable (fun w => stackedData (fun j => E j w)) := by
    exact measurable_pi_lambda _ (fun p => (measurable_pi_apply p.2).comp (hEm p.1))
  have hEG : GaussianProjections mu (fun w => stackedData (fun j => E j w)) 0
      (Matrix.blockDiagonal' R) := by
    exact independent_gaussian_block_family mu E hEm hEI (fun _ => 0) R hE
  have hp := gaussian_posterior_information mu X _ hXm hEM P (Matrix.blockDiagonal' R)
    (stackedResponse H) hP (block_diagonal_posdef R hR) hX hEG hXI
  rw [stacked_information_precision R hR H] at hp
  filter_upwards [hp] with y hy
  have hv := stacked_information_vector R hR H (fun j k => y ⟨j,k⟩)
  have hstack : stackedData (fun j k => y ⟨j,k⟩) = y := by ext ⟨j,k⟩; rfl
  rw [hstack] at hv
  have he : (((batchPrecision P R H)⁻¹*(stackedResponse H)ᵀ)*
      (Matrix.blockDiagonal' R)⁻¹)*ᵥy = (batchPrecision P R H)⁻¹*ᵥbatchInformation R H y := by
    rw [Matrix.mul_assoc,← Matrix.mulVec_mulVec,hv]
    rfl
  dsimp only [batchPrecision] at he
  rw [he] at hy
  exact hy

end PRA
