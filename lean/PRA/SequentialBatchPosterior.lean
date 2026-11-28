import PRA.BatchGaussianPosterior
import PRA.OrderedInformation

open MeasureTheory ProbabilityTheory Matrix
namespace PRA

section State
variable {J ι : Type*} [Fintype ι] [DecidableEq ι]
  {κ : J → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]

noncomputable def sequentialPrecision (P : Matrix ι ι ℝ)
    (R : ∀ j, Matrix (κ j) (κ j) ℝ) (H : ∀ j, Matrix (κ j) ι ℝ) (order : List J) :=
  foldInformation P⁻¹ (fun j => (H j)ᵀ*(R j)⁻¹*H j) order

noncomputable def sequentialInformation
    (R : ∀ j, Matrix (κ j) (κ j) ℝ) (H : ∀ j, Matrix (κ j) ι ℝ)
    (order : List J) (y : (Σ j, κ j) → ℝ) : ι → ℝ :=
  foldInformation 0 (fun j => ((H j)ᵀ*(R j)⁻¹)*ᵥ(fun k => y ⟨j,k⟩)) order

noncomputable def sequentialCovariance (P : Matrix ι ι ℝ)
    (R : ∀ j, Matrix (κ j) (κ j) ℝ) (H : ∀ j, Matrix (κ j) ι ℝ) (order : List J) :=
  (sequentialPrecision P R H order)⁻¹

noncomputable def sequentialMean (P : Matrix ι ι ℝ)
    (R : ∀ j, Matrix (κ j) (κ j) ℝ) (H : ∀ j, Matrix (κ j) ι ℝ)
    (order : List J) (y : (Σ j, κ j) → ℝ) : ι → ℝ :=
  sequentialCovariance P R H order*ᵥsequentialInformation R H order y

omit [DecidableEq ι] in
theorem fold_precision_posdef (J0 : Matrix ι ι ℝ) (hJ0 : J0.PosDef)
    (R : ∀ j, Matrix (κ j) (κ j) ℝ) (H : ∀ j, Matrix (κ j) ι ℝ)
    (hR : ∀ j, (R j).PosDef) (order : List J) :
    (foldInformation J0 (fun j => (H j)ᵀ*(R j)⁻¹*H j) order).PosDef := by
  induction order generalizing J0 with
  | nil => exact hJ0
  | cons j rest ih =>
    apply ih
    apply hJ0.add_posSemidef
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose] using
      (hR j).inv.posSemidef.mul_mul_conjTranspose_same (H j)ᵀ

theorem sequential_precision_posdef (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (R : ∀ j, Matrix (κ j) (κ j) ℝ) (H : ∀ j, Matrix (κ j) ι ℝ)
    (hR : ∀ j, (R j).PosDef) (order : List J) :
    (sequentialPrecision P R H order).PosDef := fold_precision_posdef P⁻¹ hP.inv R H hR order

theorem sequential_covariance_inverse (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (R : ∀ j, Matrix (κ j) (κ j) ℝ) (H : ∀ j, Matrix (κ j) ι ℝ)
    (hR : ∀ j, (R j).PosDef) (order : List J) :
    (sequentialCovariance P R H order)⁻¹ = sequentialPrecision P R H order := by
  letI := (sequential_precision_posdef P hP R H hR order).isUnit.invertible
  exact Matrix.inv_inv_of_invertible (sequentialPrecision P R H order)

theorem sequential_mean_information (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (R : ∀ j, Matrix (κ j) (κ j) ℝ) (H : ∀ j, Matrix (κ j) ι ℝ)
    (hR : ∀ j, (R j).PosDef) (order : List J) (y : (Σ j, κ j) → ℝ) :
    (sequentialCovariance P R H order)⁻¹*ᵥsequentialMean P R H order y =
      sequentialInformation R H order y := by
  rw [sequential_covariance_inverse P hP R H hR order]
  letI := (sequential_precision_posdef P hP R H hR order).isUnit.invertible
  simp only [sequentialMean,sequentialCovariance,Matrix.mulVec_mulVec,
    Matrix.mul_inv_of_invertible,Matrix.one_mulVec]

theorem sequential_covariance_update (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (R : ∀ j, Matrix (κ j) (κ j) ℝ) (H : ∀ j, Matrix (κ j) ι ℝ)
    (hR : ∀ j, (R j).PosDef) (order : List J) (j : J) :
    (sequentialCovariance P R H (order++[j]))⁻¹ =
      (sequentialCovariance P R H order)⁻¹+(H j)ᵀ*(R j)⁻¹*H j := by
  rw [sequential_covariance_inverse P hP R H hR (order++[j]),
    sequential_covariance_inverse P hP R H hR order]
  simp only [sequentialPrecision,fold_information_append,foldInformation]

theorem sequential_information_update (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (R : ∀ j, Matrix (κ j) (κ j) ℝ) (H : ∀ j, Matrix (κ j) ι ℝ)
    (hR : ∀ j, (R j).PosDef) (order : List J) (j : J) (y : (Σ j, κ j) → ℝ) :
    (sequentialCovariance P R H (order++[j]))⁻¹*ᵥsequentialMean P R H (order++[j]) y =
      (sequentialCovariance P R H order)⁻¹*ᵥsequentialMean P R H order y+
        ((H j)ᵀ*(R j)⁻¹)*ᵥ(fun k => y ⟨j,k⟩) := by
  rw [sequential_mean_information P hP R H hR (order++[j]) y,
    sequential_mean_information P hP R H hR order y]
  simp only [sequentialInformation,fold_information_append,foldInformation]

end State

theorem sequential_batch_actual_posterior {Ω J ι : Type*} [MeasurableSpace Ω]
    [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    {κ : J → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (X : Ω → ι → ℝ) (E : ∀ j, Ω → κ j → ℝ)
    (hXm : Measurable X) (hEm : ∀ j, Measurable (E j))
    (P : Matrix ι ι ℝ) (R : ∀ j, Matrix (κ j) (κ j) ℝ) (H : ∀ j, Matrix (κ j) ι ℝ)
    (hP : P.PosDef) (hR : ∀ j, (R j).PosDef)
    (hX : GaussianProjections mu X 0 P) (hE : ∀ j, GaussianProjections mu (E j) 0 (R j))
    (hEI : iIndepFun E mu)
    (hXI : IndepFun X (fun w (p : Σ j, κ j) => E p.1 w p.2) mu)
    (order : List J) (horder : order.Perm Finset.univ.toList) :
    ∀ᵐ y ∂mu.map (fun w => stackedResponse H*ᵥX w+stackedData (fun j => E j w)),
      GaussianProjections
        (condDistrib X (fun w => stackedResponse H*ᵥX w+stackedData (fun j => E j w)) mu y)
        id (sequentialMean P R H order y) (sequentialCovariance P R H order) := by
  have hprec : sequentialPrecision P R H order = batchPrecision P R H :=
    fold_information_enumeration P⁻¹ _ order horder
  have hinfo (y : (Σ j, κ j) → ℝ) : sequentialInformation R H order y =
      batchInformation R H y := by
    simpa only [zero_add] using fold_information_enumeration
      (0 : ι → ℝ) (fun j => ((H j)ᵀ*(R j)⁻¹)*ᵥ(fun k => y ⟨j,k⟩)) order horder
  filter_upwards [independent_batch_gaussian_posterior mu X E hXm hEm P R H hP hR hX hE hEI hXI]
    with y hy
  simpa only [sequentialMean,sequentialCovariance,hprec,hinfo] using hy

end PRA
