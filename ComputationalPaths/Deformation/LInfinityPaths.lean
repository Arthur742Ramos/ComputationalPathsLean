/-
# Deformation paths: L-infinity algebras

The part of an L-infinity algebra with vanishing higher brackets that the
Maurer-Cartan equation uses: the degrees 1, 2 and 3, the differential and the bracket.
The bracket of two elements of degree 1 is normalized such that the equation is
`l₁ x + l₂ (x, x) = 0`.

## Key Results

- `bianchi`: the curvature is closed for the twisted differential
- `mapMaurerCartan`: morphisms send solutions to solutions
- `twistPath`, `maurerCartan_add_iff`: the solutions near a solution are those of the
  twisted equation
- `line_maurerCartan`: an example with the two solutions 0 and -1
- `doubling_not_preserving`: a linear map that doesn't preserve the bracket sends a solution
  to an element that isn't one

## References

- Lada and Stasheff, "Introduction to SH Lie algebras for physicists"
- Getzler, "Lie theory for nilpotent L-infinity algebras"
-/

import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ComputationalPaths
namespace Deformation
namespace LInfinityPaths

open Path

universe u v

/-- The degrees 1, 2 and 3 of an L-infinity algebra without higher brackets. -/
structure LInfinityPathData (A B C : Type u) [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] where
  /-- The differential in degree 1. -/
  l1 : A →+ B
  /-- The differential in degree 2. -/
  l1' : B →+ C
  /-- The bracket of elements of degree 1. -/
  l2 : A →+ A →+ B
  /-- The bracket of an element of degree 1 with one of degree 2. -/
  l2' : A →+ B →+ C
  /-- The differential has square zero. -/
  l1Squared : ∀ x : A, Path (l1' (l1 x)) 0
  /-- The differential is a derivation. -/
  leibniz : ∀ x : A, Path (l1' (l2 x x)) (-l2' x (l1 x))
  /-- The Jacobi identity for an odd element. -/
  jacobi : ∀ x : A, Path (l2' x (l2 x x)) 0

variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The curvature `l₁ x + l₂ (x, x)`. -/
def curvature (L : LInfinityPathData A B C) (x : A) : B := L.l1 x + L.l2 x x

/-- The identity of Bianchi: the curvature is closed for the differential twisted by `x`. -/
noncomputable def bianchi (L : LInfinityPathData A B C) (x : A) :
    Path (L.l1' (curvature L x) + L.l2' x (curvature L x)) 0 :=
  Path.stepChain (by
    rw [curvature, map_add, map_add, (L.l1Squared x).toEq, (L.leibniz x).toEq,
      (L.jacobi x).toEq]
    abel)

/-- An element of degree 1 whose curvature is zero. -/
structure MaurerCartanElement (L : LInfinityPathData A B C) where
  /-- The element. -/
  element : A
  /-- The Maurer-Cartan equation. -/
  equation : Path (curvature L element) 0

/-! ## Morphisms -/

/-- A linear morphism: homomorphisms in the degrees 1 and 2 that preserve the differential and
the bracket. -/
structure LInfinityMorphismPathData {A' B' C' : Type v} [AddCommGroup A'] [AddCommGroup B']
    [AddCommGroup C'] (L : LInfinityPathData A B C) (M : LInfinityPathData A' B' C') where
  /-- The map in degree 1. -/
  f1 : A →+ A'
  /-- The map in degree 2. -/
  f2 : B →+ B'
  /-- They preserve the differential. -/
  preservesL1 : ∀ x : A, Path (f2 (L.l1 x)) (M.l1 (f1 x))
  /-- They preserve the bracket. -/
  preservesL2 : ∀ x y : A, Path (f2 (L.l2 x y)) (M.l2 (f1 x) (f1 y))

/-- The identity morphism. -/
noncomputable def LInfinityMorphismPathData.id (L : LInfinityPathData A B C) :
    LInfinityMorphismPathData L L where
  f1 := AddMonoidHom.id A
  f2 := AddMonoidHom.id B
  preservesL1 := fun _ => Path.refl _
  preservesL2 := fun _ _ => Path.refl _

/-- Morphisms preserve the curvature. -/
noncomputable def mapCurvature {A' B' C' : Type v} [AddCommGroup A'] [AddCommGroup B']
    [AddCommGroup C'] {L : LInfinityPathData A B C} {M : LInfinityPathData A' B' C'}
    (φ : LInfinityMorphismPathData L M) (x : A) :
    Path (curvature M (φ.f1 x)) (φ.f2 (curvature L x)) :=
  Path.stepChain (by
    rw [curvature, curvature, map_add, (φ.preservesL1 x).toEq, (φ.preservesL2 x x).toEq])

/-- Morphisms send solutions to solutions. -/
noncomputable def mapMaurerCartan {A' B' C' : Type v} [AddCommGroup A'] [AddCommGroup B']
    [AddCommGroup C'] {L : LInfinityPathData A B C} {M : LInfinityPathData A' B' C'}
    (φ : LInfinityMorphismPathData L M) (α : MaurerCartanElement L) : MaurerCartanElement M where
  element := φ.f1 α.element
  equation := Path.trans (mapCurvature φ α.element)
    (Path.trans (Path.congrArg φ.f2 α.equation) (Path.stepChain (map_zero φ.f2)))

/-! ## Twisting -/

/-- The differential twisted by an element. -/
def twisted (L : LInfinityPathData A B C) (α x : A) : B := L.l1 x + (L.l2 α x + L.l2 x α)

/-- The curvature of a sum: the curvature at `α`, the twisted differential and the bracket. -/
noncomputable def twistPath (L : LInfinityPathData A B C) (α x : A) :
    Path (curvature L (α + x)) (curvature L α + (twisted L α x + L.l2 x x)) :=
  Path.stepChain (by
    simp only [curvature, twisted, map_add, AddMonoidHom.add_apply]
    abel)

/-- The sum of a solution and `x` is a solution exactly if `x` solves the twisted equation. -/
theorem maurerCartan_add_iff (L : LInfinityPathData A B C) (α : MaurerCartanElement L) (x : A) :
    curvature L (α.element + x) = 0 ↔ twisted L α.element x + L.l2 x x = 0 := by
  rw [(twistPath L α.element x).toEq, α.equation.toEq, zero_add]

/-! ## An example -/

/-- The integers in the degrees 1 and 2 with the identity as differential and the product as
bracket; degree 3 is zero. -/
noncomputable def line : LInfinityPathData Int Int PUnit where
  l1 := AddMonoidHom.id Int
  l1' := 0
  l2 := AddMonoidHom.mul
  l2' := 0
  l1Squared := fun _ => Path.refl _
  leibniz := fun _ => Path.refl _
  jacobi := fun _ => Path.refl _

/-- The solutions of `x + x² = 0` are 0 and -1. -/
theorem line_maurerCartan (x : Int) : curvature line x = 0 ↔ x = 0 ∨ x = -1 := by
  have h : curvature line x = x * (x + 1) := by
    show x + x * x = x * (x + 1)
    ring
  rw [h, mul_eq_zero, add_eq_zero_iff_eq_neg]

/-- Multiplication by 2 preserves the sum and the differential, but not the bracket, and it
sends the solution -1 to an element that isn't a solution. -/
theorem doubling_not_preserving :
    (∀ x : Int, 2 * line.l1 x = line.l1 (2 * x)) ∧ curvature line (-1) = 0 ∧
      curvature line (2 * -1) ≠ 0 := by
  refine ⟨fun _ => rfl, (line_maurerCartan _).2 (Or.inr rfl), fun h => ?_⟩
  exact absurd ((line_maurerCartan _).1 h) (by decide)

end LInfinityPaths
end Deformation
end ComputationalPaths
