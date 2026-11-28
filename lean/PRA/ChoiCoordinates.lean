import PRA.ChoiTangentDimension
import PRA.MatrixHilbert

namespace PRA

noncomputable def choiTangentEmbedding (n : Type*) [Fintype n] :
    LinearMap.ker (hermitianPartialTrace n) →ₗ[ℝ]
      EuclideanSpace ℂ ((n × n) × (n × n)) :=
  (((matrixHilbertEquiv (n × n) (n × n)).toLinearMap).comp
    (selfAdjoint.submodule ℝ (Matrix (n × n) (n × n) ℂ)).subtype).comp
      (LinearMap.ker (hermitianPartialTrace n)).subtype

noncomputable def choiTangentImage (n : Type*) [Fintype n] :
    Submodule ℝ (EuclideanSpace ℂ ((n × n) × (n × n))) :=
  LinearMap.range (choiTangentEmbedding n)

theorem choi_tangent_embedding_injective (n : Type*) [Fintype n] :
    Function.Injective (choiTangentEmbedding n) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact (matrixHilbertEquiv (n × n) (n × n)).injective h

theorem choi_tangent_image_dimension (n : Type*) [Fintype n] [Nonempty n] :
    Module.finrank ℝ (choiTangentImage n) =
      (Fintype.card n)^4-(Fintype.card n)^2 := by
  rw [choiTangentImage, LinearMap.finrank_range_of_inj (choi_tangent_embedding_injective n)]
  exact choi_tangent_real_dimension n

noncomputable def choiTangentBasis (n : Type*) [Fintype n] [Nonempty n] :
    OrthonormalBasis (Fin ((Fintype.card n)^4-(Fintype.card n)^2)) ℝ (choiTangentImage n) :=
  (stdOrthonormalBasis ℝ (choiTangentImage n)).reindex
    (finCongr (choi_tangent_image_dimension n))

theorem choi_tangent_image_membership (n : Type*) [Fintype n]
    (X : Matrix (n × n) (n × n) ℂ) :
    matrixHilbertEquiv (n × n) (n × n) X ∈ choiTangentImage n ↔
      X.IsHermitian ∧ matrixPartialTrace n X = 0 := by
  constructor
  · rintro ⟨v, hv⟩
    have he : ((v : selfAdjoint (Matrix (n × n) (n × n) ℂ)) : Matrix (n × n) (n × n) ℂ) = X :=
      (matrixHilbertEquiv (n × n) (n × n)).injective hv
    constructor
    · rw [← he]
      exact (v : selfAdjoint (Matrix (n × n) (n × n) ℂ)).property
    · rw [← he]
      exact congrArg Subtype.val v.property
  · rintro ⟨hX, htrace⟩
    refine ⟨⟨⟨X, hX⟩, ?_⟩, rfl⟩
    apply Subtype.ext
    exact htrace

noncomputable def choiTangentVector {n : Type*} [Fintype n]
    (X : Matrix (n × n) (n × n) ℂ) (hX : X.IsHermitian)
    (htrace : matrixPartialTrace n X = 0) : choiTangentImage n :=
  ⟨matrixHilbertEquiv (n × n) (n × n) X,
    (choi_tangent_image_membership n X).2 ⟨hX,htrace⟩⟩

theorem choi_coordinates_frobenius_norm {n ι : Type*} [Fintype n] [Fintype ι]
    (b : OrthonormalBasis ι ℝ (choiTangentImage n))
    (X : Matrix (n × n) (n × n) ℂ) (hX : X.IsHermitian)
    (htrace : matrixPartialTrace n X = 0) :
    ‖b.repr (choiTangentVector X hX htrace)‖ = matrixFrobeniusNorm X :=
  b.repr.norm_map _

theorem choi_basis_matrix_hermitian {n ι : Type*} [Fintype n] [Fintype ι]
    (b : OrthonormalBasis ι ℝ (choiTangentImage n)) (i : ι) :
    ((matrixHilbertEquiv (n × n) (n × n)).symm (b i :
      EuclideanSpace ℂ ((n × n) × (n × n)))).IsHermitian := by
  have hm := (b i).property
  have he := (matrixHilbertEquiv (n × n) (n × n)).apply_symm_apply
    (b i : EuclideanSpace ℂ ((n × n) × (n × n)))
  rw [← he] at hm
  exact ((choi_tangent_image_membership n _).1 hm).1

theorem choi_coordinate_trace_formula {n ι : Type*} [Fintype n] [Fintype ι]
    (b : OrthonormalBasis ι ℝ (choiTangentImage n)) (i : ι)
    (X : Matrix (n × n) (n × n) ℂ) (hX : X.IsHermitian)
    (htrace : matrixPartialTrace n X = 0) :
    b.repr (choiTangentVector X hX htrace) i =
      (Matrix.trace (((matrixHilbertEquiv (n × n) (n × n)).symm (b i :
        EuclideanSpace ℂ ((n × n) × (n × n))))*X)).re := by
  rw [b.repr_apply_apply]
  change inner (𝕜 := ℝ) (b i : EuclideanSpace ℂ ((n × n) × (n × n)))
    (matrixHilbertEquiv (n × n) (n × n) X) = _
  rw [← (matrixHilbertEquiv (n × n) (n × n)).apply_symm_apply
    (b i : EuclideanSpace ℂ ((n × n) × (n × n)))]
  rw [matrix_hilbert_inner, choi_basis_matrix_hermitian b i]
  simp only [LinearEquiv.symm_apply_apply]

end PRA
