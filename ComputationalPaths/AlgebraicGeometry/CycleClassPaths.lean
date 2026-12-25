/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.AlgebraicGeometry.ChowRingsPaths
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Cycle classes

The class of a cycle depends only on its class under rational equivalence, and sums and
intersections of cycles go to sums and products in the Chow ring.

The example are curves and points in the plane. A cycle is a list of the degrees of its
curves with a list of the multiplicities of its points; the intersection of two
cycles has a point of multiplicity `d e` for each pair of curves of degrees `d` and `e`.

## Key Results

- `intersectRationalPath`: equivalent cycles have the same intersections up to their class
- `planeCycles`: the example
- `lines_conic`: a pair of lines and a conic are different cycles with the same class
- `meet_lines_conic`: both meet a cubic in 6 points
- `count_not_class`: the number of curves isn't a class

## References

- Fulton, "Intersection Theory"
-/

namespace ComputationalPaths
namespace Intersection

open Path

universe u v

/-- Cycles with their classes in a Chow ring. -/
structure CycleClassPathData (Cycle : Type u) (R : Type v) (C : ChowRingPathData R) where
  /-- The class of a cycle. -/
  cycleClass : Cycle → R
  /-- Rational equivalence. -/
  rationalEq : Cycle → Cycle → Prop
  rationalEqPath : ∀ {z z' : Cycle}, rationalEq z z' → Path (cycleClass z) (cycleClass z')
  addCycle : Cycle → Cycle → Cycle
  addClassPath : ∀ z w : Cycle,
    Path (cycleClass (addCycle z w)) (C.add (cycleClass z) (cycleClass w))
  intersectCycle : Cycle → Cycle → Cycle
  intersectionClassPath : ∀ z w : Cycle,
    Path (cycleClass (intersectCycle z w)) (C.mul (cycleClass z) (cycleClass w))

namespace CycleClassPathData

variable {Cycle : Type u} {R : Type v} {C : ChowRingPathData R} (D : CycleClassPathData Cycle R C)

/-- If two cycles are equivalent, their intersections with a third cycle have the same class. -/
noncomputable def intersectRationalPath {z z' : Cycle} (h : D.rationalEq z z') (w : Cycle) :
    Path (D.cycleClass (D.intersectCycle z w)) (D.cycleClass (D.intersectCycle z' w)) :=
  Path.trans (D.intersectionClassPath z w)
    (Path.trans (Path.congrArg (fun c => C.mul c (D.cycleClass w)) (D.rationalEqPath h))
      (Path.symm (D.intersectionClassPath z' w)))

/-- The class of an intersection doesn't depend on the order. -/
noncomputable def intersectSwapPath (z w : Cycle) :
    Path (D.cycleClass (D.intersectCycle z w)) (D.cycleClass (D.intersectCycle w z)) :=
  Path.trans (D.intersectionClassPath z w)
    (Path.trans (C.intersectCommPath _ _) (Path.symm (D.intersectionClassPath w z)))

/-- The class of an intersection with a sum. -/
noncomputable def intersectAddPath (z w w' : Cycle) :
    Path (D.cycleClass (D.intersectCycle z (D.addCycle w w')))
      (D.cycleClass (D.addCycle (D.intersectCycle z w) (D.intersectCycle z w'))) :=
  Path.trans (D.intersectionClassPath z _) (Path.stepChain (by
    rw [(D.addClassPath w w').toEq, (C.mulAddPath _ _ _).toEq, (D.addClassPath _ _).toEq,
      (D.intersectionClassPath z w).toEq, (D.intersectionClassPath z w').toEq]))

end CycleClassPathData

/-- The natural numbers as cycles on a point: a number is its own class. -/
noncomputable def trivialCycleClassPathData :
    CycleClassPathData Nat Nat trivialChowRingPathData where
  cycleClass := id
  rationalEq := Eq
  rationalEqPath := fun h => Path.stepChain h
  addCycle := Nat.add
  addClassPath := fun _ _ => Path.refl _
  intersectCycle := Nat.mul
  intersectionClassPath := fun _ _ => Path.refl _

/-! ## Curves in the plane -/

/-- The sum of all products of a number of one list and one of another. -/
theorem sum_products (ds es : List Int) :
    (ds.flatMap fun d => es.map (d * ·)).sum = ds.sum * es.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih => rw [List.flatMap_cons, List.sum_append, ih, List.sum_cons, add_mul,
      List.sum_map_mul_left, List.map_id']

/-- Curves and points in the plane, with their classes in the Chow ring. -/
noncomputable def planeCycles :
    CycleClassPathData (List Int × List Int) (Int × Int × Int) plane where
  cycleClass := fun z => (0, z.1.sum, z.2.sum)
  rationalEq := fun z w => z.1.sum = w.1.sum ∧ z.2.sum = w.2.sum
  rationalEqPath := fun h => Path.stepChain (Prod.ext rfl (Prod.ext h.1 h.2))
  addCycle := fun z w => (z.1 ++ w.1, z.2 ++ w.2)
  addClassPath := fun _ _ => Path.stepChain
    (Prod.ext rfl (Prod.ext List.sum_append List.sum_append))
  intersectCycle := fun z w => ([], z.1.flatMap fun d => w.1.map (d * ·))
  intersectionClassPath := fun z w => Path.stepChain (by
    show ((0 : Int), (0 : Int), (z.1.flatMap fun d => w.1.map (d * ·)).sum) =
      (0 * 0, (0 : Int) • w.1.sum + (0 : Int) • z.1.sum, 0 * w.2.sum + 0 * z.2.sum +
        z.1.sum * w.1.sum)
    rw [sum_products]
    simp)

/-- Two lines and a conic are different cycles that are rationally equivalent. -/
theorem lines_conic :
    planeCycles.rationalEq ([1, 1], []) ([2], []) ∧
      (([1, 1], []) : List Int × List Int) ≠ ([2], []) :=
  ⟨⟨rfl, rfl⟩, by decide⟩

/-- Both meet a cubic in 6 points: three on each line, or six on the conic. -/
theorem meet_lines_conic :
    planeCycles.intersectCycle ([1, 1], []) ([3], []) = ([], [3, 3]) ∧
      planeCycles.intersectCycle ([2], []) ([3], []) = ([], [6]) ∧
      planeCycles.cycleClass ([], [3, 3]) = (0, 0, 6) :=
  ⟨rfl, rfl, rfl⟩

/-- The number of curves isn't invariant under rational equivalence, so it can't replace the
degree in the class of a cycle. -/
theorem count_not_class :
    ¬ ∃ D : CycleClassPathData (List Int × List Int) (Int × Int × Int) plane,
      D.rationalEq = planeCycles.rationalEq ∧
        D.cycleClass = fun z => (0, (z.1.length : Int), z.2.sum) := by
  rintro ⟨D, h1, h2⟩
  have h := (D.rationalEqPath (h1 ▸ lines_conic.1)).toEq
  rw [h2] at h
  exact absurd h (by decide)

end Intersection
end ComputationalPaths
