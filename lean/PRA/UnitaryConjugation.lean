import Mathlib

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
namespace PRA
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

local instance : NormedAddCommGroup (Matrix n n ℂ →L[ℂ] Matrix n n ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℂ) (𝕜₂ := ℂ) (σ₁₂ := RingHom.id ℂ)
    (E := Matrix n n ℂ) (F := Matrix n n ℂ)
local instance : Module ℝ (Matrix n n ℂ →L[ℂ] Matrix n n ℂ) :=
  ContinuousLinearMap.module (R := ℂ) (R₃ := ℂ) (S₃ := ℝ) (σ₁₃ := RingHom.id ℂ)
    (M := Matrix n n ℂ) (M₃ := Matrix n n ℂ)
local instance : NormedSpace ℝ (Matrix n n ℂ →L[ℂ] Matrix n n ℂ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℂ) (𝕜₂ := ℂ) (𝕜' := ℝ) (σ₁₂ := RingHom.id ℂ)
    (E := Matrix n n ℂ) (F := Matrix n n ℂ)
local instance : IsBoundedSMul ℝ (Matrix n n ℂ →L[ℂ] Matrix n n ℂ) :=
  NormedSpace.isBoundedSMul (𝕜 := ℝ) (E := Matrix n n ℂ →L[ℂ] Matrix n n ℂ)
local instance : ContinuousSMul ℝ (Matrix n n ℂ →L[ℂ] Matrix n n ℂ) :=
  IsBoundedSMul.continuousSMul (α := ℝ) (β := Matrix n n ℂ →L[ℂ] Matrix n n ℂ)
local instance : NormedAddCommGroup (Matrix n n ℂ →L[ℝ] (Matrix n n ℂ →L[ℂ] Matrix n n ℂ)) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := Matrix n n ℂ) (F := Matrix n n ℂ →L[ℂ] Matrix n n ℂ)

noncomputable def matrixSandwichLinearMap (U V : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := U * X * V
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by simp [Matrix.mul_smul, Matrix.smul_mul]

noncomputable def matrixSandwichOperator (U V : Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  (matrixSandwichLinearMap U V).toContinuousLinearMap

noncomputable def matrixSandwichBilinearLinearMap :
    Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ →ₗ[ℝ] (Matrix n n ℂ →L[ℂ] Matrix n n ℂ) where
  toFun U :=
    { toFun := fun V => matrixSandwichOperator U V
      map_add' V W := by
        apply ContinuousLinearMap.ext
        intro X
        exact Matrix.mul_add (U * X) V W
      map_smul' r V := by
        apply ContinuousLinearMap.ext
        intro X
        exact Matrix.mul_smul (U * X) r V }
  map_add' U V := by
    apply LinearMap.ext
    intro W
    apply ContinuousLinearMap.ext
    intro X
    exact by simp [matrixSandwichOperator, matrixSandwichLinearMap, Matrix.add_mul]
  map_smul' r U := by
    apply LinearMap.ext
    intro W
    apply ContinuousLinearMap.ext
    intro X
    exact by simp [matrixSandwichOperator, matrixSandwichLinearMap, Matrix.smul_mul]

noncomputable def matrixSandwichBilinear :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ →L[ℝ] (Matrix n n ℂ →L[ℂ] Matrix n n ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun U => (matrixSandwichBilinearLinearMap U).toContinuousLinearMap
      map_add' := by
        intro U V
        apply ContinuousLinearMap.ext
        intro W
        change matrixSandwichBilinearLinearMap (U + V) W = _
        rw [map_add]
        rfl
      map_smul' := by
        intro r U
        apply ContinuousLinearMap.ext
        intro W
        change matrixSandwichBilinearLinearMap (r • U) W = _
        rw [map_smul]
        rfl }

noncomputable def unitaryConjugationOperator (U : Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  matrixSandwichOperator U Uᴴ

theorem unitary_conjugation_operator_apply (U X : Matrix n n ℂ) :
    unitaryConjugationOperator U X = U * X * Uᴴ := rfl

theorem unitary_conjugation_positive (U X : Matrix n n ℂ) (hX : X.PosSemidef) :
    (unitaryConjugationOperator U X).PosSemidef := hX.mul_mul_conjTranspose_same U

theorem unitary_conjugation_trace (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) (X : Matrix n n ℂ) :
    trace (unitaryConjugationOperator U X) = trace X := by
  rw [unitary_conjugation_operator_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

theorem unitary_conjugation_operator_derivative
    (U : ℝ → Matrix n n ℂ) (dU : Matrix n n ℂ) (t : ℝ) (hU : HasDerivAt U dU t) :
    HasDerivAt (fun r => unitaryConjugationOperator (U r))
      (matrixSandwichOperator dU (U t)ᴴ + matrixSandwichOperator (U t) dUᴴ) t := by
  let J : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    (Matrix.conjTransposeLinearEquiv n n ℝ ℂ).toLinearMap.toContinuousLinearMap
  have hd := J.hasFDerivAt.comp_hasDerivAt t hU
  convert (matrixSandwichBilinear (n := n)).hasDerivAt_of_bilinear hU hd using 1
  change matrixSandwichOperator dU (U t)ᴴ + matrixSandwichOperator (U t) dUᴴ =
    matrixSandwichOperator (U t) dUᴴ + matrixSandwichOperator dU (U t)ᴴ
  exact add_comm _ _

end
end PRA
