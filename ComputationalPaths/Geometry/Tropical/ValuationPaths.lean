/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Geometry.Tropical.TropicalCurvesPaths
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.ENat.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Multiplicity

/-!
# Valuations and tropicalization

A valuation sends products to sums and satisfies `v (x + y) ≥ min (v x) (v y)`. Here the
inequality is the equation `min (min (v x) (v y)) (v (x + y)) = min (v x) (v y)`.

## Key Results

- `val_add_of_lt`: if `v x < v y`, then `v (x + y) = v x`
- `min_attained_twice`: if `x + y + z = 0`, the smallest of the three values is attained twice
- `line_tropicalization`: so the point `(v x, v y)` of a point on the line `x + y + 1 = 0` is on a
  tropical line
- `twoAdic`: the number of factors 2 of an integer
- `twoAdic_strict`: `v (1 + 1)` is larger than `min (v 1) (v 1)`
- `no_equality`: if `v (x + y) = min (v x) (v y)` for all integers, then `v 2 = v 1`

## References

- Maclagan and Sturmfels, "Introduction to Tropical Geometry", Sections 2.1 and 3.1
-/

namespace ComputationalPaths
namespace Tropical

open Path

universe u v

/-- A valuation on a commutative ring with values in an ordered monoid. -/
structure ValuationPathData (K : Type u) (Γ : Type v) [CommRing K] [LinearOrder Γ] [AddMonoid Γ]
    [OrderTop Γ] where
  val : K → Γ
  zeroValPath : Path (val 0) ⊤
  oneValPath : Path (val 1) 0
  negValPath : ∀ x, Path (val (-x)) (val x)
  mulValPath : ∀ x y, Path (val (x * y)) (val x + val y)
  /-- The value of a sum isn't smaller than the minimum of the values. -/
  addValPath : ∀ x y, Path (min (min (val x) (val y)) (val (x + y))) (min (val x) (val y))

namespace ValuationPathData

variable {K : Type u} {Γ : Type v} [CommRing K] [LinearOrder Γ] [AddMonoid Γ] [OrderTop Γ]
  (V : ValuationPathData K Γ)

theorem min_le_val_add (x y : K) : min (V.val x) (V.val y) ≤ V.val (x + y) :=
  min_eq_left_iff.1 (V.addValPath x y).toEq

/-- If two values are different, the value of the sum is the smaller one. -/
theorem val_add_of_lt {x y : K} (h : V.val x < V.val y) : V.val (x + y) = V.val x := by
  refine le_antisymm ?_ ((le_min le_rfl h.le).trans (V.min_le_val_add x y))
  have h1 := V.min_le_val_add (x + y) (-y)
  rw [add_neg_cancel_right, (V.negValPath y).toEq] at h1
  exact (min_le_iff.1 h1).resolve_right (not_le.2 h)

/-- If three elements add up to zero, two of them have the same value, and it isn't larger than
the value of the third. -/
theorem min_attained_twice {x y z : K} (h : x + y + z = 0) :
    (V.val x = V.val y ∧ V.val x ≤ V.val z) ∨ (V.val y = V.val z ∧ V.val y ≤ V.val x) ∨
      (V.val x = V.val z ∧ V.val x ≤ V.val y) := by
  have hz : V.val z = V.val (x + y) := by
    rw [eq_neg_of_add_eq_zero_right h, (V.negValPath _).toEq]
  rcases lt_trichotomy (V.val x) (V.val y) with h1 | h1 | h1
  · exact Or.inr (Or.inr ⟨(hz.trans (V.val_add_of_lt h1)).symm, h1.le⟩)
  · refine Or.inl ⟨h1, ?_⟩
    rw [hz]
    exact (le_min le_rfl h1.le).trans (V.min_le_val_add x y)
  · refine Or.inr (Or.inl ⟨?_, h1.le⟩)
    rw [hz, add_comm]
    exact (V.val_add_of_lt h1).symm

/-- The values of the coordinates of a point on the line `x + y + 1 = 0` are on a tropical line,
which has the three rays `a = b ≤ 0`, `b = 0 ≤ a` and `a = 0 ≤ b`. For integers these are the rays
with the directions `lineDirection` (`on_line_iff`). -/
theorem line_tropicalization {x y : K} (h : x + y + 1 = 0) :
    (V.val x = V.val y ∧ V.val x ≤ 0) ∨ (V.val y = 0 ∧ 0 ≤ V.val x) ∨
      (V.val x = 0 ∧ 0 ≤ V.val y) := by
  have h1 := V.min_attained_twice h
  rw [(V.oneValPath).toEq] at h1
  rcases h1 with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨h1.1, h1.1 ▸ h1.2⟩)
  · exact Or.inr (Or.inr ⟨h1.1, h1.1 ▸ h1.2⟩)

end ValuationPathData

/-- If a function on the integers sends sums to minima, it has the same value at 2 and at 1. -/
theorem no_equality {Γ : Type v} [LinearOrder Γ] (val : Int → Γ)
    (h : ∀ x y, val (x + y) = min (val x) (val y)) : val 2 = val 1 :=
  (h 1 1).trans (min_self _)

/-- Edges of a curve labelled by elements of a ring, with the values of the labels as lengths. -/
structure TropicalizationPathData
    {Vertex Edge : Type u} [DecidableEq Vertex] [Fintype Edge] {K : Type u} {Γ : Type v}
    [CommRing K] [LinearOrder Γ] [AddMonoid Γ] [OrderTop Γ]
    (C : TropicalCurvePathData Vertex Edge) (V : ValuationPathData K Γ) where
  edgeLabel : Edge → K
  tropicalLength : Edge → Γ
  tropicalLengthPath : ∀ e : Edge, Path (V.val (edgeLabel e)) (tropicalLength e)
  /-- The rays, and only the rays, are infinitely long. -/
  length_top_iff : ∀ e : Edge, tropicalLength e = ⊤ ↔ C.target e = none

/-! ## The number of factors 2 -/

/-- The number of factors 2 of an integer. For 0 it is infinite. -/
noncomputable def twoAdic : ValuationPathData Int ℕ∞ where
  val := fun x => emultiplicity 2 x
  zeroValPath := Path.stepChain (emultiplicity_zero 2)
  oneValPath := Path.stepChain (emultiplicity_eq_zero.2 (by decide))
  negValPath := fun x => Path.stepChain (emultiplicity_neg 2 x)
  mulValPath := fun _ _ => Path.stepChain (emultiplicity_mul Int.prime_two)
  addValPath := fun _ _ => Path.stepChain (min_eq_left min_le_emultiplicity_add)

/-- A power of 2 has its exponent as value. -/
theorem twoAdic_pow (n : Nat) : twoAdic.val (2 ^ n) = n :=
  emultiplicity_pow_self_of_prime Int.prime_two n

/-- The value of `1 + 1` is larger than the minimum of the values. -/
theorem twoAdic_strict : min (twoAdic.val 1) (twoAdic.val 1) < twoAdic.val (1 + 1) := by
  have h : twoAdic.val (1 + 1) = 1 := twoAdic_pow 1
  rw [h, min_self, twoAdic.oneValPath.toEq]
  exact zero_lt_one

/-- The conic with a label `2ⁿ` on the edge between the vertices, which gets the length `n`. -/
noncomputable def conicTropicalization (n : Nat) : TropicalizationPathData conic twoAdic where
  edgeLabel := ![2 ^ n, 0, 0, 0, 0]
  tropicalLength := ![n, ⊤, ⊤, ⊤, ⊤]
  tropicalLengthPath := fun e => Path.stepChain (match e with
    | 0 => twoAdic_pow n
    | 1 | 2 | 3 | 4 => twoAdic.zeroValPath.toEq)
  length_top_iff := fun e => match e with
    | 0 => ⟨fun h => absurd h (ENat.natCast_ne_top n), fun h => nomatch h⟩
    | 1 | 2 | 3 | 4 => ⟨fun _ => rfl, fun _ => rfl⟩

end Tropical
end ComputationalPaths
