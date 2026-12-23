/-
# Kac-Moody Lie algebra path infrastructure

Generators `eᵢ` and `hᵢ` of a Kac-Moody algebra in a Lie ring, with a matrix of integers
`aᵢⱼ`. The relations are `[hᵢ, eⱼ] = aᵢⱼ eⱼ` and the relation of Serre
`ad(eᵢ)^(1 - aᵢⱼ) eⱼ = 0`. The example are the elementary matrices of size 3.

## Key Results

- `adPowerWeightPath`: `ad(eᵢ)ⁿ eⱼ` has the weight `n aᵢᵢ + aᵢⱼ` for `hᵢ`
- `simpleRoot_bracket_coroot`: `eᵢ` and `hᵢ` commute only if `aᵢᵢ eᵢ = 0`
- `special3`: the example, whose matrix is the Cartan matrix of type `A₂`
- `serre_exponent_sharp`: the relation of Serre fails there for a smaller exponent
- `cartan_eq`: the matrix is determined by the generators

## References

- Kac, "Infinite Dimensional Lie Algebras", Chapter 1
-/

import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel

namespace ComputationalPaths
namespace KacMoody

open Path

universe u v

/-- Generators of a Kac-Moody algebra with their relations. -/
structure KacMoodyAlgebraPathData (L : Type u) [LieRing L] (I : Type v) where
  /-- The generator `eᵢ`. -/
  simpleRoot : I → L
  /-- The generator `hᵢ`. -/
  coroot : I → L
  /-- The matrix. -/
  cartan : I → I → Int
  /-- The diagonal entries are 2. -/
  cartanDiagPath : ∀ i, Path (cartan i i) 2
  /-- The generator `eⱼ` has the weight `aᵢⱼ` for `hᵢ`. -/
  weightPath : ∀ i j, Path ⁅coroot i, simpleRoot j⁆ (cartan i j • simpleRoot j)
  /-- The relation of Serre. -/
  serrePath : ∀ i j, i ≠ j →
    Path ((fun x => ⁅simpleRoot i, x⁆)^[(1 - cartan i j).toNat] (simpleRoot j)) 0

/-- The iterated bracket `ad(x)ⁿ y`. -/
def adPower {L : Type u} [LieRing L] (n : Nat) (x y : L) : L := (fun z => ⁅x, z⁆)^[n] y

theorem adPower_succ {L : Type u} [LieRing L] (n : Nat) (x y : L) :
    adPower (n + 1) x y = ⁅x, adPower n x y⁆ :=
  Function.iterate_succ_apply' _ n y

namespace KacMoodyAlgebraPathData

variable {L : Type u} [LieRing L] {I : Type v} (K : KacMoodyAlgebraPathData L I)

/-- The weight of an iterated bracket. -/
theorem adPower_weight (i j : I) (n : Nat) :
    ⁅K.coroot i, adPower n (K.simpleRoot i) (K.simpleRoot j)⁆ =
      (n * K.cartan i i + K.cartan i j) • adPower n (K.simpleRoot i) (K.simpleRoot j) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, zero_add]
    exact (K.weightPath i j).toEq
  | succ n ih =>
    rw [adPower_succ, leibniz_lie, (K.weightPath i i).toEq, ih, zsmul_lie, lie_zsmul, ← add_smul,
      Nat.cast_succ, add_mul, one_mul, add_comm (K.cartan i i), add_right_comm]

/-- The weight of an iterated bracket as a path. The entry `aᵢᵢ` is 2. -/
noncomputable def adPowerWeightPath (i j : I) (n : Nat) :
    Path ⁅K.coroot i, adPower n (K.simpleRoot i) (K.simpleRoot j)⁆
      ((n * 2 + K.cartan i j) • adPower n (K.simpleRoot i) (K.simpleRoot j)) :=
  Path.trans (Path.stepChain (K.adPower_weight i j n))
    (Path.congrArg (fun a : Int => (n * a + K.cartan i j) •
      adPower n (K.simpleRoot i) (K.simpleRoot j)) (K.cartanDiagPath i))

/-- If the brackets of `eᵢ` and `hᵢ` in both orders agree, then `4 eᵢ = 0`. -/
theorem simpleRoot_bracket_coroot (i : I)
    (h : ⁅K.simpleRoot i, K.coroot i⁆ = ⁅K.coroot i, K.simpleRoot i⁆) :
    (4 : Int) • K.simpleRoot i = 0 := by
  have h1 : ⁅K.coroot i, K.simpleRoot i⁆ = (2 : Int) • K.simpleRoot i := by
    rw [(K.weightPath i i).toEq, (K.cartanDiagPath i).toEq]
  rw [← lie_skew, h1] at h
  have h2 : (4 : Int) • K.simpleRoot i =
      (2 : Int) • K.simpleRoot i + (2 : Int) • K.simpleRoot i := by
    rw [← add_smul]
    rfl
  rw [h2]
  nth_rewrite 1 [← h]
  exact neg_add_cancel _

/-- If no multiple of `eⱼ` is zero, the entry `aᵢⱼ` is determined by the generators. -/
theorem cartan_eq (i j : I) (hj : ∀ n : Int, n • K.simpleRoot j = 0 → n = 0) {a : Int}
    (h : ⁅K.coroot i, K.simpleRoot j⁆ = a • K.simpleRoot j) : K.cartan i j = a := by
  refine sub_eq_zero.1 (hj _ ?_)
  rw [sub_smul, ← h, (K.weightPath i j).toEq, sub_self]

end KacMoodyAlgebraPathData

/-! ## Matrices of size 3 -/

/-- Integer matrices of size 3 with the commutator. -/
abbrev Mat3 : Type := Matrix (Fin 3) (Fin 3) Int

/-- The matrices `E₁₂` and `E₂₃`. -/
def e3 : Fin 2 → Mat3 := ![!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0]]

/-- The matrices `E₁₁ - E₂₂` and `E₂₂ - E₃₃`. -/
def h3 : Fin 2 → Mat3 := ![!![1, 0, 0; 0, -1, 0; 0, 0, 0], !![0, 0, 0; 0, 1, 0; 0, 0, -1]]

/-- The Cartan matrix of type `A₂`. -/
def cartanA2 : Fin 2 → Fin 2 → Int := ![![2, -1], ![-1, 2]]

section Special

attribute [local instance] LieRing.ofAssociativeRing

/-- The upper triangular generators of the matrices with trace zero. -/
noncomputable def special3 : KacMoodyAlgebraPathData Mat3 (Fin 2) where
  simpleRoot := e3
  coroot := h3
  cartan := cartanA2
  cartanDiagPath := fun i => Path.stepChain (by revert i; decide)
  weightPath := fun i j => Path.stepChain (by revert i j; decide)
  serrePath := fun i j h => Path.stepChain (by revert i j; decide)

/-- With the exponent 1 instead of 2 the relation of Serre fails. -/
theorem serre_exponent_sharp : adPower 2 (e3 0) (e3 1) = 0 ∧ adPower 1 (e3 0) (e3 1) ≠ 0 := by
  decide

/-- The generators `e₁` and `h₁` don't commute. -/
theorem e_h_ne : ⁅e3 0, h3 0⁆ ≠ ⁅h3 0, e3 0⁆ := by
  decide

end Special

end KacMoody
end ComputationalPaths
