/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Kac-Moody Lie algebras

Generators `eᵢ`, `fᵢ` and `hᵢ` of a Kac-Moody algebra in a Lie ring, with a generalized
Cartan matrix of integers `aᵢⱼ`: `aᵢᵢ = 2`, `aᵢⱼ ≤ 0` for `i ≠ j`, and `aᵢⱼ = 0` implies
`aⱼᵢ = 0`. The relations are

- `[hᵢ, hⱼ] = 0`
- `[hᵢ, eⱼ] = aᵢⱼ eⱼ` and `[hᵢ, fⱼ] = -aᵢⱼ fⱼ`
- `[eᵢ, fᵢ] = hᵢ`, and `[eᵢ, fⱼ] = 0` for `i ≠ j`
- the relations of Serre `ad(eᵢ)^(1 - aᵢⱼ) eⱼ = 0` and `ad(fᵢ)^(1 - aᵢⱼ) fⱼ = 0` for `i ≠ j`

The examples are matrices of size 3.

## Key Results

- `adPowerWeightPath`: `ad(eᵢ)ⁿ eⱼ` has the weight `n aᵢᵢ + aᵢⱼ` for `hᵢ`
- `simpleRoot_bracket_coroot`: if `[eᵢ, hᵢ] = [hᵢ, eᵢ]` then `4 eᵢ = 0`
- `special3`: the example, whose matrix is the Cartan matrix of type `A₂`
- `serre_exponent_sharp`: the relation of Serre fails there for a smaller exponent
- `cartan_eq`: the matrix is determined by the generators

## References

- Kac, "Infinite Dimensional Lie Algebras", Chapter 1
-/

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
  /-- The generator `fᵢ`. -/
  lowering : I → L
  /-- The diagonal entries are 2. -/
  cartanDiagPath : ∀ i, Path (cartan i i) 2
  /-- The other entries are not positive. -/
  cartanNonpos : ∀ i j, i ≠ j → cartan i j ≤ 0
  /-- The matrix has a symmetric pattern of zeros. -/
  cartanZero : ∀ i j, cartan i j = 0 → cartan j i = 0
  /-- The generators `hᵢ` commute. -/
  cartanCommPath : ∀ i j, Path ⁅coroot i, coroot j⁆ 0
  /-- The generator `eⱼ` has the weight `aᵢⱼ` for `hᵢ`. -/
  weightPath : ∀ i j, Path ⁅coroot i, simpleRoot j⁆ (cartan i j • simpleRoot j)
  /-- The generator `fⱼ` has the weight `-aᵢⱼ` for `hᵢ`. -/
  lowerWeightPath : ∀ i j, Path ⁅coroot i, lowering j⁆ (-(cartan i j) • lowering j)
  /-- The bracket of `eᵢ` and `fᵢ` is `hᵢ`. -/
  bracketPath : ∀ i, Path ⁅simpleRoot i, lowering i⁆ (coroot i)
  /-- The generators `eᵢ` and `fⱼ` commute for `i ≠ j`. -/
  bracketZeroPath : ∀ i j, i ≠ j → Path ⁅simpleRoot i, lowering j⁆ 0
  /-- The relation of Serre. -/
  serrePath : ∀ i j, i ≠ j →
    Path ((fun x => ⁅simpleRoot i, x⁆)^[(1 - cartan i j).toNat] (simpleRoot j)) 0
  /-- The relation of Serre for the generators `fᵢ`. -/
  serreLowerPath : ∀ i j, i ≠ j →
    Path ((fun x => ⁅lowering i, x⁆)^[(1 - cartan i j).toNat] (lowering j)) 0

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

/-- The matrices `E₂₁` and `E₃₂`. -/
def f3 : Fin 2 → Mat3 := ![!![0, 0, 0; 1, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 0, 1, 0]]

/-- The matrices `E₁₁ - E₂₂` and `E₂₂ - E₃₃`. -/
def h3 : Fin 2 → Mat3 := ![!![1, 0, 0; 0, -1, 0; 0, 0, 0], !![0, 0, 0; 0, 1, 0; 0, 0, -1]]

/-- The Cartan matrix of type `A₂`. -/
def cartanA2 : Fin 2 → Fin 2 → Int := ![![2, -1], ![-1, 2]]

section Special

attribute [local instance] LieRing.ofAssociativeRing

/-- The generators of the Lie ring of matrices of size 3 with trace zero. -/
noncomputable def special3 : KacMoodyAlgebraPathData Mat3 (Fin 2) where
  simpleRoot := e3
  coroot := h3
  cartan := cartanA2
  lowering := f3
  cartanNonpos := by decide
  cartanZero := by decide
  cartanCommPath := fun i j => Path.stepChain (by revert i j; decide)
  lowerWeightPath := fun i j => Path.stepChain (by revert i j; decide)
  bracketPath := fun i => Path.stepChain (by revert i; decide)
  bracketZeroPath := fun i j h => Path.stepChain (by revert i j; decide)
  serreLowerPath := fun i j h => Path.stepChain (by revert i j; decide)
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
