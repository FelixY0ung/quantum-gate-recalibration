import PRA.FixedHamiltonianPulse

open Matrix MeasureTheory
open scoped BigOperators Matrix.L2OpNorm
namespace PRA

noncomputable def finiteHamiltonianLinearMap {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (H : m → Matrix n n ℂ) : (m → ℝ) →ₗ[ℝ] Matrix n n ℂ where
  toFun a := ∑ j, a j • H j
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum, smul_smul]

noncomputable def finiteHamiltonianDirections {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (H : m → Matrix n n ℂ) : (m → ℝ) →L[ℝ] Matrix n n ℂ :=
  { toLinearMap := finiteHamiltonianLinearMap H
    cont := LinearMap.continuous_of_finiteDimensional
      (𝕜 := ℝ) (E := m → ℝ) (F' := Matrix n n ℂ) (finiteHamiltonianLinearMap H) }

theorem finite_hamiltonian_directions_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (H : m → Matrix n n ℂ) (a : m → ℝ) :
    finiteHamiltonianDirections H a = ∑ j, a j • H j := rfl

theorem finite_hamiltonian_directions_hermitian {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (H : m → Matrix n n ℂ) (hH : ∀ j, (H j).IsHermitian) (a : m → ℝ) :
    (finiteHamiltonianDirections H a).IsHermitian := by
  change (∑ j, a j • H j)ᴴ = _
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_smul, hH j]
  simp

noncomputable def finiteHamiltonianAssemblyLinearMap {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] :
    (m → Matrix n n ℂ) →ₗ[ℝ] ((m → ℝ) →L[ℝ] Matrix n n ℂ) where
  toFun := finiteHamiltonianDirections
  map_add' H G := by
    apply ContinuousLinearMap.ext
    intro a
    simp only [finite_hamiltonian_directions_apply, Pi.add_apply, ContinuousLinearMap.add_apply,
      smul_add, Finset.sum_add_distrib]
  map_smul' r H := by
    apply ContinuousLinearMap.ext
    intro a
    simp only [finite_hamiltonian_directions_apply, Pi.smul_apply, ContinuousLinearMap.smul_apply,
      Finset.smul_sum, smul_smul, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]

noncomputable def finiteHamiltonianAssembly {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    (m → Matrix n n ℂ) →L[ℝ] ((m → ℝ) →L[ℝ] Matrix n n ℂ) :=
  { toLinearMap := finiteHamiltonianAssemblyLinearMap
    cont := LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := m → Matrix n n ℂ)
      (F' := (m → ℝ) →L[ℝ] Matrix n n ℂ) finiteHamiltonianAssemblyLinearMap }

theorem finite_hamiltonian_assembly_integrable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (p : FixedTimePartition) (H : ℝ → m → Matrix n n ℂ)
    (hH : PiecewiseOnPartition p H) :
    Integrable (fun s => finiteHamiltonianDirections (H s)) (evolutionTimeMeasure p.duration) := by
  apply piecewise_on_partition_integrable (F := (m → ℝ) →L[ℝ] Matrix n n ℂ)
  intro j hj
  obtain ⟨g, hg, he⟩ := hH j hj
  refine ⟨fun s => finiteHamiltonianDirections (g s),
    (finiteHamiltonianAssembly (m := m) (n := n)).continuous.comp_continuousOn hg, ?_⟩
  intro s hs
  exact congrArg finiteHamiltonianDirections (he hs)

end PRA
