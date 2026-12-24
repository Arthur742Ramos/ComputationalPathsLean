/-
# Quantum group paths: braided categories

A braiding exchanges the factors of a tensor product. For objects graded by a commutative
group with a strict tensor product, the braiding of the degrees `x` and `y` multiplies by a
scalar `c x y`, and the two hexagon equations say that `c` is multiplicative in each
variable.

## Key Results

- `BraidedCategoryPathData`: such a braiding
- `selfBraidPath`: the braiding of a sum with itself
- `super`: the signs of graded vector spaces, a symmetric braiding
- `anyons`: a braiding with a cube root of 1, and `anyons_not_symmetric`
- `no_semion`: with a strict tensor product the braiding of a degree of order 2 with itself has the
  square 1, so there is no such braiding with a fourth root of 1

## References

- Joyal and Street, "Braided tensor categories"
-/

import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Bicharacters as braidings of a graded strict tensor product

`BraidedCategoryPathData G A` is a function `G → G → A` with the two hexagon
equations as path fields; no category is constructed.  The file derives triviality
against zero (`braidZeroPath`, `zeroBraidPath`), a formula for `selfBraidPath` and
`braid_self_sq`.  `ofForm` gives examples on `ZMod n`, among them `super` and
`anyons`, and `no_semion` rules out one value on `ZMod 2`.
-/

namespace ComputationalPaths
namespace Quantum
namespace BraidedCategoryPaths

open Path

universe u v

/-- The braiding of a category graded by `G` with a strict tensor product. -/
structure BraidedCategoryPathData (G : Type u) (A : Type v) [AddCommGroup G] [CommGroup A] where
  /-- The scalar of the exchange of degrees `x` and `y`. -/
  braid : G → G → A
  /-- To move `x + y` past `z`, move first `y` and then `x`. -/
  hexagonLeftPath : ∀ x y z, Path (braid (x + y) z) (braid x z * braid y z)
  /-- To move `x` past `y + z`, move it first past `y` and then past `z`. -/
  hexagonRightPath : ∀ x y z, Path (braid x (y + z)) (braid x y * braid x z)

namespace BraidedCategoryPathData

variable {G : Type u} {A : Type v} [AddCommGroup G] [CommGroup A] (B : BraidedCategoryPathData G A)

/-- The braiding with the unit object is trivial. -/
noncomputable def braidZeroPath (x : G) : Path (B.braid 0 x) 1 :=
  Path.stepChain (by
    have h := (B.hexagonLeftPath 0 0 x).toEq
    rw [add_zero] at h
    exact mul_eq_left.1 h.symm)

/-- The braiding with the unit object on the right is trivial. -/
noncomputable def zeroBraidPath (x : G) : Path (B.braid x 0) 1 :=
  Path.stepChain (by
    have h := (B.hexagonRightPath x 0 0).toEq
    rw [add_zero] at h
    exact mul_eq_left.1 h.symm)

/-- The braiding of a sum with itself: the double braiding of `x` and `y` appears as a factor. -/
noncomputable def selfBraidPath (x y : G) :
    Path (B.braid (x + y) (x + y))
      (B.braid x x * B.braid y y * (B.braid x y * B.braid y x)) :=
  Path.stepChain (by
    rw [(B.hexagonLeftPath _ _ _).toEq, (B.hexagonRightPath _ _ _).toEq,
      (B.hexagonRightPath _ _ _).toEq, mul_comm (B.braid y x), mul_mul_mul_comm])

/-- If `x + x` is zero, the braiding of `x` with itself has the square 1. -/
theorem braid_self_sq {x : G} (hx : x + x = 0) : B.braid x x * B.braid x x = 1 := by
  rw [← (B.hexagonLeftPath x x x).toEq, hx, (B.braidZeroPath x).toEq]

end BraidedCategoryPathData

/-- The braiding with the scalar `m x y` in the additive group of a ring of residues. -/
noncomputable def ofForm (n : Nat) (m : ZMod n) :
    BraidedCategoryPathData (ZMod n) (Multiplicative (ZMod n)) where
  braid := fun x y => Multiplicative.ofAdd (m * x * y)
  hexagonLeftPath := fun x y z => Path.stepChain (by rw [mul_add, add_mul, ofAdd_add])
  hexagonRightPath := fun x y z => Path.stepChain (by rw [mul_add, ofAdd_add])

/-- The braiding of vector spaces with an even and an odd part. -/
noncomputable def super : BraidedCategoryPathData (ZMod 2) (Multiplicative (ZMod 2)) := ofForm 2 1

/-- Two odd vectors anticommute, and the braiding is symmetric. -/
theorem super_symmetric : super.braid 1 1 ≠ 1 ∧ ∀ x y, super.braid x y * super.braid y x = 1 := by
  refine ⟨?_, ?_⟩
  · show Multiplicative.ofAdd (1 * 1 * 1 : ZMod 2) ≠ 1
    decide
  · show ∀ x y : ZMod 2, Multiplicative.ofAdd (1 * x * y) * Multiplicative.ofAdd (1 * y * x) = 1
    decide

/-- The braiding of three kinds of particles with a cube root of 1. -/
noncomputable def anyons : BraidedCategoryPathData (ZMod 3) (Multiplicative (ZMod 3)) := ofForm 3 1

/-- This braiding isn't symmetric: a double exchange isn't the identity. -/
theorem anyons_not_symmetric : anyons.braid 1 1 * anyons.braid 1 1 ≠ 1 := by
  show Multiplicative.ofAdd (1 * 1 * 1 : ZMod 3) * Multiplicative.ofAdd (1 * 1 * 1 : ZMod 3) ≠ 1
  decide

/-- There is no strict braiding with the degrees modulo 2 for which the scalar of the odd degree
has order 4. -/
theorem no_semion : ¬ ∃ B : BraidedCategoryPathData (ZMod 2) (Multiplicative (ZMod 4)),
    B.braid 1 1 = Multiplicative.ofAdd 1 := by
  rintro ⟨B, h⟩
  have h1 := B.braid_self_sq (x := 1) (by decide)
  rw [h] at h1
  exact absurd h1 (by decide)

end BraidedCategoryPaths
end Quantum
end ComputationalPaths
