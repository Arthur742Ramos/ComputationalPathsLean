/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# L-infinity algebras

L-infinity algebras in the degrees 1, 2 and 3 without higher brackets: the differential, the
symmetric bracket of two elements of degree 1, and the bracket of an element of degree 1 with
one of degree 2. The Maurer-Cartan equation needs half of the bracket of an element with
itself. So that 2 needn't be invertible, this half is part of the data: a quadratic map
`square` with `square (x + y) = square x + square y + l₂ (x, y)`. The equation is
`l₁ x + square x = 0`.

## Key Results

- `bracket_symm`, `leibnizPath`: the symmetry of the bracket and the Leibniz rule for two
  elements follow from the laws of the square
- `bianchi`: the curvature is closed for the twisted differential
- `twistedSquared`, `twistedSquaredZero`: the square of the twisted differential is the bracket
  with the curvature, up to sign, so it is zero at a solution
- `mapMaurerCartan`: morphisms send solutions to solutions
- `twistPath`, `maurerCartan_add_iff`: the solutions near a solution are those of the
  twisted equation
- `line_maurerCartan`: an example with the two solutions 0 and -1
- `no_doubling_morphism`: multiplication by 2 isn't the degree 1 part of a morphism of the
  example, because it sends a solution to an element that isn't one

## References

- Lada and Stasheff, "Introduction to SH Lie algebras for physicists"
- Getzler, "Lie theory for nilpotent L-infinity algebras"
-/

namespace ComputationalPaths
namespace Deformation
namespace LInfinityPaths

open Path

universe u v

/-- An L-infinity algebra in the degrees 1, 2 and 3 without higher brackets, with a quadratic map
that is half of the bracket of an element of degree 1 with itself. -/
structure LInfinityPathData (A B C : Type u) [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] where
  /-- The differential in degree 1. -/
  l1 : A →+ B
  /-- The differential in degree 2. -/
  l1' : B →+ C
  /-- The bracket of elements of degree 1. -/
  l2 : A →+ A →+ B
  /-- Half of the bracket of an element of degree 1 with itself. -/
  square : A → B
  /-- The bracket of an element of degree 1 with one of degree 2. -/
  l2' : A →+ B →+ C
  /-- The square is quadratic, and the bracket is its polarization. -/
  squareAdd : ∀ x y : A, Path (square (x + y)) (square x + square y + l2 x y)
  /-- The bracket of an element with itself is twice the square. -/
  bracketSelf : ∀ x : A, Path (l2 x x) (square x + square x)
  /-- The differential has square zero. -/
  l1Squared : ∀ x : A, Path (l1' (l1 x)) 0
  /-- The differential is a derivation. -/
  leibniz : ∀ x : A, Path (l1' (square x)) (-l2' x (l1 x))
  /-- The Jacobi identity for one odd element. -/
  jacobi : ∀ x : A, Path (l2' x (square x)) 0
  /-- The Jacobi identity for two odd elements, one of them taken twice. -/
  jacobiMixed : ∀ x y : A, Path (l2' x (l2 x y) + l2' y (square x)) 0

variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The bracket of two elements of degree 1 is symmetric. -/
theorem bracket_symm (L : LInfinityPathData A B C) (x y : A) : L.l2 x y = L.l2 y x := by
  have h := (L.squareAdd x y).toEq
  rw [add_comm x y, (L.squareAdd y x).toEq, add_comm (L.square y)] at h
  exact (add_left_cancel h).symm

/-- The differential of the bracket of two elements of degree 1. -/
noncomputable def leibnizPath (L : LInfinityPathData A B C) (x y : A) :
    Path (L.l1' (L.l2 x y)) (-(L.l2' x (L.l1 y) + L.l2' y (L.l1 x))) :=
  Path.stepChain (by
    have h := _root_.congrArg L.l1' (L.squareAdd x y).toEq
    rw [(L.leibniz (x + y)).toEq] at h
    simp only [map_add, AddMonoidHom.add_apply, (L.leibniz x).toEq, (L.leibniz y).toEq] at h
    rw [← sub_eq_iff_eq_add'] at h
    rw [← h]
    abel)

/-- The curvature `l₁ x + square x`. -/
def curvature (L : LInfinityPathData A B C) (x : A) : B := L.l1 x + L.square x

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

/-- A linear morphism: homomorphisms in the degrees 1, 2 and 3 that preserve the differentials,
the square and the bracket with an element of degree 2. The bracket of two elements of degree 1
is then preserved as well, see `LInfinityMorphismPathData.preservesL2`. -/
structure LInfinityMorphismPathData {A' B' C' : Type v} [AddCommGroup A'] [AddCommGroup B']
    [AddCommGroup C'] (L : LInfinityPathData A B C) (M : LInfinityPathData A' B' C') where
  /-- The map in degree 1. -/
  f1 : A →+ A'
  /-- The map in degree 2. -/
  f2 : B →+ B'
  /-- The map in degree 3. -/
  f3 : C →+ C'
  /-- They preserve the differential in degree 1. -/
  preservesL1 : ∀ x : A, Path (f2 (L.l1 x)) (M.l1 (f1 x))
  /-- They preserve the differential in degree 2. -/
  preservesL1' : ∀ b : B, Path (f3 (L.l1' b)) (M.l1' (f2 b))
  /-- They preserve the square. -/
  preservesSquare : ∀ x : A, Path (f2 (L.square x)) (M.square (f1 x))
  /-- They preserve the bracket with an element of degree 2. -/
  preservesL2' : ∀ (x : A) (b : B), Path (f3 (L.l2' x b)) (M.l2' (f1 x) (f2 b))

/-- Morphisms preserve the bracket of two elements of degree 1. -/
noncomputable def LInfinityMorphismPathData.preservesL2 {A' B' C' : Type v} [AddCommGroup A']
    [AddCommGroup B'] [AddCommGroup C'] {L : LInfinityPathData A B C}
    {M : LInfinityPathData A' B' C'} (φ : LInfinityMorphismPathData L M) (x y : A) :
    Path (φ.f2 (L.l2 x y)) (M.l2 (φ.f1 x) (φ.f1 y)) :=
  Path.stepChain (by
    have h := _root_.congrArg φ.f2 (L.squareAdd x y).toEq
    rw [(φ.preservesSquare (x + y)).toEq, map_add, (M.squareAdd _ _).toEq, map_add, map_add,
      (φ.preservesSquare x).toEq, (φ.preservesSquare y).toEq] at h
    exact (add_left_cancel h).symm)

/-- The identity morphism. -/
noncomputable def LInfinityMorphismPathData.id (L : LInfinityPathData A B C) :
    LInfinityMorphismPathData L L where
  f1 := AddMonoidHom.id A
  f2 := AddMonoidHom.id B
  f3 := AddMonoidHom.id C
  preservesL1 := fun _ => Path.refl _
  preservesL1' := fun _ => Path.refl _
  preservesSquare := fun _ => Path.refl _
  preservesL2' := fun _ _ => Path.refl _

/-- Morphisms preserve the curvature. -/
noncomputable def mapCurvature {A' B' C' : Type v} [AddCommGroup A'] [AddCommGroup B']
    [AddCommGroup C'] {L : LInfinityPathData A B C} {M : LInfinityPathData A' B' C'}
    (φ : LInfinityMorphismPathData L M) (x : A) :
    Path (curvature M (φ.f1 x)) (φ.f2 (curvature L x)) :=
  Path.stepChain (by
    rw [curvature, curvature, map_add, (φ.preservesL1 x).toEq, (φ.preservesSquare x).toEq])

/-- Morphisms send solutions to solutions. -/
noncomputable def mapMaurerCartan {A' B' C' : Type v} [AddCommGroup A'] [AddCommGroup B']
    [AddCommGroup C'] {L : LInfinityPathData A B C} {M : LInfinityPathData A' B' C'}
    (φ : LInfinityMorphismPathData L M) (α : MaurerCartanElement L) : MaurerCartanElement M where
  element := φ.f1 α.element
  equation := Path.trans (mapCurvature φ α.element)
    (Path.trans (Path.congrArg φ.f2 α.equation) (Path.stepChain (map_zero φ.f2)))

/-! ## Twisting -/

/-- The differential in degree 1 twisted by an element. -/
def twisted (L : LInfinityPathData A B C) (α x : A) : B := L.l1 x + L.l2 α x

/-- The differential in degree 2 twisted by an element. -/
def twisted' (L : LInfinityPathData A B C) (α : A) (b : B) : C := L.l1' b + L.l2' α b

/-- The square of the twisted differential is the bracket with the curvature, up to sign. -/
noncomputable def twistedSquared (L : LInfinityPathData A B C) (α x : A) :
    Path (twisted' L α (twisted L α x)) (-L.l2' x (curvature L α)) :=
  Path.stepChain (by
    have h := eq_neg_of_add_eq_zero_left (L.jacobiMixed α x).toEq
    simp only [twisted, twisted', curvature, map_add, (L.l1Squared x).toEq,
      (leibnizPath L α x).toEq, h]
    abel)

/-- At a solution the twisted differential has square zero. -/
noncomputable def twistedSquaredZero (L : LInfinityPathData A B C) (α : MaurerCartanElement L)
    (x : A) : Path (twisted' L α.element (twisted L α.element x)) 0 :=
  Path.trans (twistedSquared L α.element x)
    (Path.stepChain (by rw [α.equation.toEq, map_zero, neg_zero]))

/-- The curvature of a sum: the curvature at `α`, the twisted differential and the square. -/
noncomputable def twistPath (L : LInfinityPathData A B C) (α x : A) :
    Path (curvature L (α + x)) (curvature L α + (twisted L α x + L.square x)) :=
  Path.stepChain (by
    simp only [curvature, twisted, map_add, (L.squareAdd α x).toEq]
    abel)

/-- The sum of a solution and `x` is a solution exactly if `x` solves the twisted equation. -/
theorem maurerCartan_add_iff (L : LInfinityPathData A B C) (α : MaurerCartanElement L) (x : A) :
    curvature L (α.element + x) = 0 ↔ twisted L α.element x + L.square x = 0 := by
  rw [(twistPath L α.element x).toEq, α.equation.toEq, zero_add]

/-! ## An example -/

/-- The integers in the degrees 1 and 2 with the identity as differential, `x²` as square and
`2 x y` as bracket; degree 3 is zero. -/
noncomputable def line : LInfinityPathData Int Int PUnit where
  l1 := AddMonoidHom.id Int
  l1' := 0
  l2 := AddMonoidHom.mul + AddMonoidHom.mul
  square := fun x => x * x
  l2' := 0
  squareAdd := fun x y => Path.stepChain (by
    show (x + y) * (x + y) = x * x + y * y + (x * y + x * y)
    ring)
  bracketSelf := fun _ => Path.refl _
  l1Squared := fun _ => Path.refl _
  leibniz := fun _ => Path.refl _
  jacobi := fun _ => Path.refl _
  jacobiMixed := fun _ _ => Path.refl _

/-- The solutions of `x + x² = 0` are 0 and -1. -/
theorem line_maurerCartan (x : Int) : curvature line x = 0 ↔ x = 0 ∨ x = -1 := by
  have h : curvature line x = x * (x + 1) := by
    show x + x * x = x * (x + 1)
    ring
  rw [h, mul_eq_zero, add_eq_zero_iff_eq_neg]

/-- Multiplication by 2 commutes with the differential in degree 1, and it sends the solution -1
to an element that isn't a solution. -/
theorem doubling_not_preserving :
    (∀ x : Int, 2 * line.l1 x = line.l1 (2 * x)) ∧ curvature line (-1) = 0 ∧
      curvature line (2 * -1) ≠ 0 := by
  refine ⟨fun _ => rfl, (line_maurerCartan _).2 (Or.inr rfl), fun h => ?_⟩
  exact absurd ((line_maurerCartan _).1 h) (by decide)

/-- No morphism from the example to itself is multiplication by 2 in degree 1. -/
theorem no_doubling_morphism :
    ¬ ∃ φ : LInfinityMorphismPathData line line, ∀ x : Int, φ.f1 x = 2 * x := by
  rintro ⟨φ, h⟩
  have h1 := (mapMaurerCartan φ
    ⟨-1, Path.stepChain doubling_not_preserving.2.1⟩).equation.toEq
  have h2 : curvature line (φ.f1 (-1)) = 0 := h1
  rw [h] at h2
  exact doubling_not_preserving.2.2 h2

end LInfinityPaths
end Deformation
end ComputationalPaths
