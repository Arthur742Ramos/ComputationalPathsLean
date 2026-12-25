/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Chow rings

A Chow ring is a commutative ring with a grading by codimension: the product is the
intersection of cycles. For a smooth surface it has the degrees 0, 1 and 2, and all
products are determined by the intersection numbers of divisors (`surface`). Here points
are counted by their degree only.

## Key Results

- `surface`: the ring of a surface with a given intersection form
- `bezout`: two curves of degrees `d` and `e` in the plane meet in `d e` points
- `plane_not_nilpotent`: in the plane the square of a divisor class isn't zero
- `quadric_ruling`: on a product of two lines there are divisors with self-intersection zero
- `no_ring_of_unsymmetric`: a product that forgets one of the two mixed terms isn't commutative

## References

- Fulton, "Intersection Theory"
-/

namespace ComputationalPaths
namespace Intersection

open Path

universe u

/-- A commutative semiring with classes of given codimensions, whose laws are paths. Negatives
aren't included, so the product with zero needs its own law. -/
structure ChowRingPathData (R : Type u) where
  zero : R
  /-- The class of the whole variety. -/
  one : R
  add : R → R → R
  mul : R → R → R
  /-- The classes of cycles of a given codimension. -/
  homogeneous : Nat → R → Prop
  addCommPath : ∀ x y : R, Path (add x y) (add y x)
  addAssocPath : ∀ x y z : R, Path (add (add x y) z) (add x (add y z))
  addZeroPath : ∀ x : R, Path (add x zero) x
  mulAssocPath : ∀ x y z : R, Path (mul (mul x y) z) (mul x (mul y z))
  intersectCommPath : ∀ x y : R, Path (mul x y) (mul y x)
  oneMulPath : ∀ x : R, Path (mul one x) x
  /-- The product with the zero class is zero. -/
  mulZeroPath : ∀ x : R, Path (mul x zero) zero
  mulAddPath : ∀ x y z : R, Path (mul x (add y z)) (add (mul x y) (mul x z))
  /-- Codimensions add up in an intersection. -/
  homogeneous_mul : ∀ {m n : Nat} {x y : R}, homogeneous m x → homogeneous n y →
    homogeneous (m + n) (mul x y)

namespace ChowRingPathData

variable {R : Type u} (C : ChowRingPathData R)

/-- The unit law on the other side. -/
noncomputable def mulOnePath (x : R) : Path (C.mul x C.one) x :=
  Path.trans (C.intersectCommPath x C.one) (C.oneMulPath x)

/-- The product with zero on the other side. -/
noncomputable def zeroMulPath (x : R) : Path (C.mul C.zero x) C.zero :=
  Path.trans (C.intersectCommPath C.zero x) (C.mulZeroPath x)

/-- The distributive law on the other side. -/
noncomputable def addMulPath (x y z : R) :
    Path (C.mul (C.add x y) z) (C.add (C.mul x z) (C.mul y z)) :=
  Path.trans (C.intersectCommPath (C.add x y) z)
    (Path.trans (C.mulAddPath z x y)
      (Path.trans (Path.congrArg (fun t => C.add t (C.mul z y)) (C.intersectCommPath z x))
        (Path.congrArg (C.add (C.mul x z)) (C.intersectCommPath z y))))

/-- The square of a sum of two classes. -/
noncomputable def squarePath (x y : R) :
    Path (C.mul (C.add x y) (C.add x y))
      (C.add (C.add (C.mul x x) (C.mul y x)) (C.add (C.mul x y) (C.mul y y))) :=
  Path.trans (C.mulAddPath (C.add x y) x y)
    (Path.trans (Path.congrArg (fun t => C.add t (C.mul (C.add x y) y)) (C.addMulPath x y x))
      (Path.congrArg (C.add (C.add (C.mul x x) (C.mul y x))) (C.addMulPath x y y)))

end ChowRingPathData

/-- The natural numbers, the effective classes on a point. -/
noncomputable def trivialChowRingPathData : ChowRingPathData Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  homogeneous := fun n x => n ≠ 0 → x = 0
  addCommPath := fun x y => Path.stepChain (Nat.add_comm x y)
  addAssocPath := fun x y z => Path.stepChain (Nat.add_assoc x y z)
  addZeroPath := fun x => Path.refl x
  mulAssocPath := fun x y z => Path.stepChain (Nat.mul_assoc x y z)
  intersectCommPath := fun x y => Path.stepChain (Nat.mul_comm x y)
  oneMulPath := fun x => Path.stepChain (Nat.one_mul x)
  mulZeroPath := fun x => Path.stepChain (Nat.mul_zero x)
  mulAddPath := fun x y z => Path.stepChain (Nat.mul_add x y z)
  homogeneous_mul := by
    intro m n x y hx hy h
    show x * y = 0
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [hy (by omega), Nat.mul_zero]
    · rw [hx (by omega), Nat.zero_mul]

/-! ## Surfaces -/

section Surface

variable {D : Type u} [AddCommGroup D]

/-- The product on the classes of a surface: a multiple of the surface, a divisor and a number
of points. -/
def surfaceMul (B : D →+ D →+ Int) (x y : Int × D × Int) : Int × D × Int :=
  (x.1 * y.1, x.1 • y.2.1 + y.1 • x.2.1, x.1 * y.2.2 + y.1 * x.2.2 + B x.2.1 y.2.1)

/-- The Chow ring of a surface whose divisors have the intersection numbers `B`. -/
noncomputable def surface (B : D →+ D →+ Int) (symm : ∀ d e, B d e = B e d) :
    ChowRingPathData (Int × D × Int) where
  zero := 0
  one := (1, 0, 0)
  add := (· + ·)
  mul := surfaceMul B
  homogeneous := fun n x => (n ≠ 0 → x.1 = 0) ∧ (n ≠ 1 → x.2.1 = 0) ∧ (n ≠ 2 → x.2.2 = 0)
  addCommPath := fun x y => Path.stepChain (add_comm x y)
  addAssocPath := fun x y z => Path.stepChain (add_assoc x y z)
  addZeroPath := fun x => Path.stepChain (add_zero x)
  mulAssocPath := fun x y z => Path.stepChain (by
    refine Prod.ext (mul_assoc _ _ _) (Prod.ext ?_ ?_)
    · show (x.1 * y.1) • z.2.1 + z.1 • (x.1 • y.2.1 + y.1 • x.2.1) =
        x.1 • (y.1 • z.2.1 + z.1 • y.2.1) + (y.1 * z.1) • x.2.1
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm z.1 x.1,
        mul_comm z.1 y.1, add_assoc]
    · show x.1 * y.1 * z.2.2 + z.1 * (x.1 * y.2.2 + y.1 * x.2.2 + B x.2.1 y.2.1) +
          B (x.1 • y.2.1 + y.1 • x.2.1) z.2.1 =
        x.1 * (y.1 * z.2.2 + z.1 * y.2.2 + B y.2.1 z.2.1) + y.1 * z.1 * x.2.2 +
          B x.2.1 (y.1 • z.2.1 + z.1 • y.2.1)
      rw [symm (x.1 • y.2.1 + y.1 • x.2.1) z.2.1]
      simp only [map_add, map_zsmul, smul_eq_mul, symm y.2.1 z.2.1, symm x.2.1 z.2.1]
      ring)
  intersectCommPath := fun x y => Path.stepChain (by
    refine Prod.ext (mul_comm _ _) (Prod.ext (add_comm _ _) ?_)
    show x.1 * y.2.2 + y.1 * x.2.2 + B x.2.1 y.2.1 = y.1 * x.2.2 + x.1 * y.2.2 + B y.2.1 x.2.1
    rw [symm, add_comm (x.1 * y.2.2)])
  oneMulPath := fun x => Path.stepChain (by
    refine Prod.ext (one_mul _) (Prod.ext ?_ ?_)
    · show (1 : Int) • x.2.1 + x.1 • (0 : D) = x.2.1
      rw [one_smul, smul_zero, add_zero]
    · show 1 * x.2.2 + x.1 * 0 + B 0 x.2.1 = x.2.2
      rw [map_zero, AddMonoidHom.zero_apply, one_mul, mul_zero, add_zero, add_zero])
  mulZeroPath := fun x => Path.stepChain (by
    refine Prod.ext (mul_zero _) (Prod.ext ?_ ?_)
    · show x.1 • (0 : D) + (0 : Int) • x.2.1 = 0
      rw [smul_zero, zero_smul, add_zero]
    · show x.1 * 0 + 0 * x.2.2 + B x.2.1 0 = 0
      rw [map_zero, mul_zero, zero_mul, add_zero, add_zero])
  mulAddPath := fun x y z => Path.stepChain (by
    refine Prod.ext (mul_add _ _ _) (Prod.ext ?_ ?_)
    · show x.1 • (y.2.1 + z.2.1) + (y.1 + z.1) • x.2.1 =
        x.1 • y.2.1 + y.1 • x.2.1 + (x.1 • z.2.1 + z.1 • x.2.1)
      rw [smul_add, add_smul]
      abel
    · show x.1 * (y.2.2 + z.2.2) + (y.1 + z.1) * x.2.2 + B x.2.1 (y.2.1 + z.2.1) =
        x.1 * y.2.2 + y.1 * x.2.2 + B x.2.1 y.2.1 + (x.1 * z.2.2 + z.1 * x.2.2 + B x.2.1 z.2.1)
      rw [map_add]
      ring)
  homogeneous_mul := by
    rintro m n ⟨a, d, p⟩ ⟨b, e, q⟩ ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    dsimp only at h1 h2 h3 k1 k2 k3
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · show a * b = 0
      by_cases hm : m = 0
      · rw [k1 (by omega), mul_zero]
      · rw [h1 hm, zero_mul]
    · show a • e + b • d = 0
      have t1 : a • e = 0 := by
        by_cases hm : m = 0
        · rw [k2 (by omega), smul_zero]
        · rw [h1 hm, zero_smul]
      have t2 : b • d = 0 := by
        by_cases hn : n = 0
        · rw [h2 (by omega), smul_zero]
        · rw [k1 hn, zero_smul]
      rw [t1, t2, add_zero]
    · show a * q + b * p + B d e = 0
      have t1 : a * q = 0 := by
        by_cases hm : m = 0
        · rw [k3 (by omega), mul_zero]
        · rw [h1 hm, zero_mul]
      have t2 : b * p = 0 := by
        by_cases hn : n = 0
        · rw [h3 (by omega), mul_zero]
        · rw [k1 hn, zero_mul]
      have t3 : B d e = 0 := by
        by_cases hm : m = 1
        · rw [k2 (by omega), map_zero]
        · rw [h2 hm, map_zero, AddMonoidHom.zero_apply]
      rw [t1, t2, t3, add_zero, add_zero]

end Surface

/-! ## The plane and the quadric -/

/-- The intersection numbers in the plane: the product of the degrees. -/
def planeForm : Int →+ Int →+ Int := AddMonoidHom.mul

/-- The Chow ring of the projective plane. -/
noncomputable def plane : ChowRingPathData (Int × Int × Int) := surface planeForm mul_comm

/-- The class of a curve of degree `d` in the plane. -/
def curve (d : Int) : Int × Int × Int := (0, d, 0)

/-- Two curves of degrees `d` and `e` meet in `d e` points. -/
noncomputable def bezout (d e : Int) : Path (plane.mul (curve d) (curve e)) (0, 0, d * e) :=
  Path.stepChain (by
    show ((0 : Int) * 0, (0 : Int) • e + (0 : Int) • d, 0 * 0 + 0 * 0 + d * e) = _
    simp)

/-- The square of the class of a curve isn't zero, unless the degree is zero. -/
theorem plane_not_nilpotent {d : Int} (hd : d ≠ 0) :
    plane.mul (curve d) (curve d) ≠ plane.zero := by
  rw [(bezout d d).toEq]
  intro h
  exact mul_ne_zero hd hd (_root_.congrArg (fun x : Int × Int × Int => x.2.2) h)

/-- The intersection numbers on a product of two lines: curves of the types `(a, b)` and
`(c, d)` meet in `a d + b c` points. -/
def quadricForm : (Int × Int) →+ (Int × Int) →+ Int :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => x.1 * y.2 + x.2 * y.1) (fun y z => by
    show x.1 * (y.2 + z.2) + x.2 * (y.1 + z.1) = _
    ring)) (fun x y => AddMonoidHom.ext fun z => by
      show (x.1 + y.1) * z.2 + (x.2 + y.2) * z.1 = x.1 * z.2 + x.2 * z.1 + (y.1 * z.2 + y.2 * z.1)
      ring)

/-- The Chow ring of a product of two lines. -/
noncomputable def quadric : ChowRingPathData (Int × (Int × Int) × Int) :=
  surface quadricForm (fun x y => by
    show x.1 * y.2 + x.2 * y.1 = y.1 * x.2 + y.2 * x.1
    ring)

/-- The lines of one family don't meet, and lines of different families meet in one point. -/
theorem quadric_ruling :
    quadric.mul (0, (1, 0), 0) (0, (1, 0), 0) = quadric.zero ∧
      quadric.mul (0, (1, 0), 0) (0, (0, 1), 0) = (0, (0, 0), 1) :=
  ⟨rfl, rfl⟩

/-- A product that forgets the term `b₀ a₁` isn't commutative. -/
theorem no_ring_of_unsymmetric :
    ¬ ∃ C : ChowRingPathData (Int × Int), C.mul = fun x y => (x.1 * y.1, x.1 * y.2) := by
  rintro ⟨C, h⟩
  have h1 := (C.intersectCommPath (1, 0) (0, 1)).toEq
  rw [h] at h1
  exact absurd h1 (by decide)

end Intersection
end ComputationalPaths
