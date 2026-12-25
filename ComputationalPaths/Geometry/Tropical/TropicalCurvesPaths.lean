/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation

/-!
# Tropical curves

A tropical curve in the plane is a graph whose edges have a weight and a direction with
integer coordinates, such that the directions at each vertex, multiplied by the weights, add
up to zero. An edge without a target is a ray. The positions of the vertices aren't part of the
data.

The rays of a line have the directions of the convention with minima, which `ValuationPaths` uses
too. With maxima they would have the opposite directions.

## Key Results

- `TropicalCurvePathData.raysPath`: the weighted directions of all rays add up to zero
- `on_line_iff`: the points on the three rays of a line, as in
  `ValuationPathData.line_tropicalization`
- `line_balanced_iff`: the three rays of a line are balanced exactly if their weights are equal
- `conic`: a curve with two vertices, an edge between them and four rays
- `ray_not_curve`: a single ray with a direction that isn't zero is no curve

## References

- Maclagan and Sturmfels, "Introduction to Tropical Geometry", Sections 1.3 and 3.3
-/

namespace ComputationalPaths
namespace Tropical

open Path

universe u

/-- A balanced graph in the plane. -/
structure TropicalCurvePathData (Vertex Edge : Type u) [DecidableEq Vertex] [Fintype Edge] where
  source : Edge → Vertex
  /-- The other end of an edge. A ray has none. -/
  target : Edge → Option Vertex
  weight : Edge → Nat
  /-- The direction from the source to the target. -/
  direction : Edge → Int × Int
  /-- At each vertex the edges that leave it balance the edges that arrive. -/
  balancingPath : ∀ v : Vertex,
    Path (∑ e, if source e = v then weight e • direction e else 0)
      (∑ e, if target e = some v then weight e • direction e else 0)

namespace TropicalCurvePathData

variable {Vertex Edge : Type u} [DecidableEq Vertex] [Fintype Edge]

/-- The weighted directions of the rays add up to zero: the edges between vertices cancel in the
sum over all vertices. -/
noncomputable def raysPath [Fintype Vertex] (C : TropicalCurvePathData Vertex Edge) :
    Path (∑ e, if C.target e = none then C.weight e • C.direction e else 0) 0 :=
  Path.stepChain (by
    have h : (∑ v, ∑ e, if C.source e = v then C.weight e • C.direction e else 0) =
        ∑ v, ∑ e, if C.target e = some v then C.weight e • C.direction e else 0 :=
      Finset.sum_congr rfl fun v _ => (C.balancingPath v).toEq
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Vertex))] at h
    have h1 : ∀ e, (∑ v, if C.source e = v then C.weight e • C.direction e else 0) =
        C.weight e • C.direction e := fun e => by
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    have h2 : ∀ e, C.weight e • C.direction e =
        (∑ v, if C.target e = some v then C.weight e • C.direction e else 0) +
          if C.target e = none then C.weight e • C.direction e else 0 := fun e => by
      cases C.target e with
      | none => simp
      | some w => simp
    simp only [h1] at h
    have h3 := Finset.sum_congr (rfl : Finset.univ (α := Edge) = _) fun e _ => h2 e
    rw [Finset.sum_add_distrib, h] at h3
    exact left_eq_add.1 h3)

end TropicalCurvePathData

/-! ## Examples -/

/-- The directions of the rays of a line, in the convention with minima. -/
def lineDirection : Fin 3 → Int × Int := ![(1, 0), (0, 1), (-1, -1)]

/-- A point is on one of the three rays from the origin exactly if the minimum of `a`, `b` and 0
is attained twice. -/
theorem on_line_iff (a b : Int) : (∃ e, ∃ t : Nat, (a, b) = t • lineDirection e) ↔
    (a = b ∧ a ≤ 0) ∨ (b = 0 ∧ 0 ≤ a) ∨ (a = 0 ∧ 0 ≤ b) := by
  have h : ∀ (t : Nat) (x y : Int), (a, b) = t • (x, y) ↔ a = t * x ∧ b = t * y := by
    intro t x y
    rw [Prod.smul_mk, Prod.mk.injEq, nsmul_eq_mul, nsmul_eq_mul]
  constructor
  · rintro ⟨e, t, he⟩
    match e with
    | 0 => have := (h t 1 0).1 he; omega
    | 1 => have := (h t 0 1).1 he; omega
    | 2 => have := (h t (-1) (-1)).1 he; omega
  · rintro (h1 | h1 | h1)
    · exact ⟨2, (-a).toNat, (h _ (-1) (-1)).2 (by omega)⟩
    · exact ⟨0, a.toNat, (h _ 1 0).2 (by omega)⟩
    · exact ⟨1, b.toNat, (h _ 0 1).2 (by omega)⟩

/-- Three rays with these directions are balanced exactly if their weights are equal. -/
theorem line_balanced_iff (w : Fin 3 → Nat) :
    ∑ e, w e • lineDirection e = 0 ↔ w 0 = w 1 ∧ w 1 = w 2 := by
  rw [Fin.sum_univ_three, Prod.ext_iff]
  show (w 0 • (1 : Int) + w 1 • (0 : Int) + w 2 • (-1 : Int) = 0 ∧
    w 0 • (0 : Int) + w 1 • (1 : Int) + w 2 • (-1 : Int) = 0) ↔ _
  simp only [nsmul_eq_mul]
  omega

/-- A line with its three rays. -/
noncomputable def line : TropicalCurvePathData Unit (Fin 3) where
  source := fun _ => ()
  target := fun _ => none
  weight := fun _ => 1
  direction := lineDirection
  balancingPath := fun v => Path.stepChain (by revert v; decide)

/-- A curve with an edge in the direction `(1, 1)` between two vertices, and two rays at each of
them. The opposite directions give the same curve with the two vertices exchanged, so it doesn't
depend on the convention. -/
noncomputable def conic : TropicalCurvePathData Bool (Fin 5) where
  source := ![false, false, false, true, true]
  target := ![some true, none, none, none, none]
  weight := fun _ => 1
  direction := ![(1, 1), (-1, 0), (0, -1), (1, 0), (0, 1)]
  balancingPath := fun v => Path.stepChain (by revert v; decide)

/-- One ray isn't balanced, unless its weight or its direction is zero. -/
theorem ray_not_curve (C : TropicalCurvePathData Unit Unit) (h : C.target () = none) :
    C.weight () • C.direction () = 0 := by
  have h1 := C.raysPath.toEq
  rwa [Fintype.sum_unique, show (default : Unit) = () from rfl, if_pos h] at h1

end Tropical
end ComputationalPaths
