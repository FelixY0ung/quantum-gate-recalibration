import PRA.PhysicalInsertionBound

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
namespace PRA

structure ChoiInsertion (n : Type*) [Fintype n] [DecidableEq n] where
  channel : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ
  generator : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ
  positive : ∀ Y : Matrix (n × n) (n × n) ℂ,
    Y.PosSemidef → (matrixAmplification channel Y).PosSemidef
  trace_preserving : ∀ Y, trace (channel Y) = trace Y
  star_preserving : ∀ Y, generator Yᴴ = (generator Y)ᴴ
  trace_zero : ∀ Y, trace (generator Y) = 0

noncomputable def insertionAction {n : Type*} [Fintype n] [DecidableEq n]
    (a : ChoiInsertion n) (X : Matrix (n × n) (n × n) ℂ) :=
  matrixAmplification a.channel (matrixAmplification a.generator X)

noncomputable def insertionChain {n : Type*} [Fintype n] [DecidableEq n]
    (actions : List (ChoiInsertion n)) (X : Matrix (n × n) (n × n) ℂ) :
    Matrix (n × n) (n × n) ℂ :=
  match actions with
  | [] => X
  | a :: rest => insertionAction a (insertionChain rest X)

noncomputable def insertionCost {n : Type*} [Fintype n] [DecidableEq n]
    (actions : List (ChoiInsertion n)) : ℝ :=
  (actions.map (fun a => fixedAncillaDiamondNorm a.generator)).prod

theorem insertion_chain_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    (actions : List (ChoiInsertion n)) (X : Matrix (n × n) (n × n) ℂ)
    (hX : X.IsHermitian) : (insertionChain actions X).IsHermitian := by
  induction actions with
  | nil => exact hX
  | cons a rest hrest =>
    exact (physical_insertion_bound a.channel a.generator a.positive a.trace_preserving
      a.star_preserving a.trace_zero _ hrest).1

theorem insertion_chain_norm_bound {n : Type*} [Fintype n] [DecidableEq n]
    (actions : List (ChoiInsertion n)) (X : Matrix (n × n) (n × n) ℂ)
    (hX : X.IsHermitian) :
    matrixTraceNorm (insertionChain actions X) ≤ insertionCost actions*matrixTraceNorm X := by
  induction actions with
  | nil => simp [insertionChain, insertionCost]
  | cons a rest hrest =>
    have hh := (physical_insertion_bound a.channel a.generator a.positive a.trace_preserving
      a.star_preserving a.trace_zero _ (insertion_chain_hermitian rest X hX)).2.2
    calc
      _ ≤ fixedAncillaDiamondNorm a.generator*matrixTraceNorm (insertionChain rest X) := hh
      _ ≤ fixedAncillaDiamondNorm a.generator*(insertionCost rest*matrixTraceNorm X) :=
        mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
      _ = _ := by simp [insertionCost, mul_assoc]

theorem insertion_chain_trace_zero {n : Type*} [Fintype n] [DecidableEq n]
    (a : ChoiInsertion n) (rest : List (ChoiInsertion n))
    (X : Matrix (n × n) (n × n) ℂ) : trace (insertionChain (a :: rest) X) = 0 := by
  change trace (matrixAmplification a.channel
    (matrixAmplification a.generator (insertionChain rest X))) = 0
  rw [amplification_trace_preserving a.channel a.trace_preserving,
    amplification_trace_annihilating a.generator a.trace_zero]

theorem insertion_chain_effect_bound {n : Type*} [Fintype n] [DecidableEq n]
    (a : ChoiInsertion n) (rest : List (ChoiInsertion n))
    (J M : Matrix (n × n) (n × n) ℂ) (hJ : J.PosSemidef) (hJT : trace J = 1)
    (hM : M.PosSemidef) (hI : (1-M).PosSemidef) :
    |(trace (M*insertionChain (a :: rest) J)).re| ≤ insertionCost (a :: rest)/2 := by
  have hh := matrix_traceless_effect_half (insertionChain (a :: rest) J) M
    (insertion_chain_hermitian _ J hJ.1) (insertion_chain_trace_zero a rest J) hM hI
  have hb := insertion_chain_norm_bound (a :: rest) J hJ.1
  rw [normalized_psd_trace_norm_one J hJ hJT, mul_one] at hb
  exact hh.trans (div_le_div_of_nonneg_right hb (by norm_num))

end PRA
