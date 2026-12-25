/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Čech descent

Gluing for a cover of a type by subsets. Sections that agree on the overlaps come from
exactly one function. Objects are glued with transition functions, for which the cocycle
condition on the triple overlaps is needed.

## Key Results

- `Cover`: a family of subsets that cover a type
- `glue`, `gluePath`, `glue_unique`: gluing of sections
- `no_datum`: sections that disagree on an overlap can't be glued
- `TransitionData`: transition functions with the cocycle condition
- `trivialization`: transition functions are trivial if no continuity is asked for
- `arcs`, `no_triple_overlap`: three points covered by three subsets that overlap in pairs, the
  combinatorial pattern of a circle covered by three arcs
- `circle_trivial_iff`: three group elements, one for each overlap in this pattern, come from
  one element for each subset exactly if their product is 1
- `moebius_not_trivial`: the elements 1, 1, -1, the signs of the Möbius band, don't

The last two are statements about groups. No topological circle or bundle is constructed.

## References

- Bott and Tu, "Differential Forms in Algebraic Topology", §8
-/

namespace ComputationalPaths
namespace Descent
namespace CechDescent

open Path

universe u v w

/-- A family of subsets of `X` that cover it. -/
structure Cover (X : Type u) (I : Type v) where
  /-- The points of each subset. -/
  mem : I → X → Prop
  /-- Every point is in one of them. -/
  covers : ∀ x, ∃ i, mem i x

variable {X : Type u} {I : Type v} {F : Type w}

/-! ## Gluing of functions -/

/-- Sections on the subsets that agree on the overlaps. -/
structure CechDescentDatum (C : Cover X I) (F : Type w) where
  /-- The section on each subset. -/
  section_ : (i : I) → {x // C.mem i x} → F
  /-- They agree on the overlaps. -/
  gluing : ∀ i j x (hi : C.mem i x) (hj : C.mem j x),
    Path (section_ i ⟨x, hi⟩) (section_ j ⟨x, hj⟩)

/-- The restrictions of a function. -/
noncomputable def restrict (C : Cover X I) (g : X → F) : CechDescentDatum C F where
  section_ := fun _ x => g x.1
  gluing := fun _ _ x _ _ => Path.refl (g x)

/-- The function that a datum glues to. -/
noncomputable def glue {C : Cover X I} (D : CechDescentDatum C F) (x : X) : F :=
  D.section_ (C.covers x).choose ⟨x, (C.covers x).choose_spec⟩

/-- It restricts to the given sections. -/
noncomputable def gluePath {C : Cover X I} (D : CechDescentDatum C F) (i : I)
    (x : {x // C.mem i x}) : Path (glue D x.1) (D.section_ i x) :=
  D.gluing _ i x.1 _ x.2

/-- It is the only one. -/
theorem glue_unique {C : Cover X I} (D : CechDescentDatum C F) (g : X → F)
    (hg : ∀ i x, g x.1 = D.section_ i x) : g = glue D :=
  funext fun x => hg (C.covers x).choose ⟨x, (C.covers x).choose_spec⟩

/-- The restrictions of a function glue to the function. -/
noncomputable def glueRestrict (C : Cover X I) (g : X → F) : Path (glue (restrict C g)) g :=
  Path.refl g

/-- Two different values at a point of an overlap: there is no datum with these sections. -/
theorem no_datum (C : Cover X I) (s : (i : I) → {x // C.mem i x} → F) {i j : I} {x : X}
    (hi : C.mem i x) (hj : C.mem j x) (h : s i ⟨x, hi⟩ ≠ s j ⟨x, hj⟩) :
    ¬ ∃ D : CechDescentDatum C F, D.section_ = s := by
  rintro ⟨D, rfl⟩
  exact h (D.gluing i j x hi hj).toEq

/-! ## Gluing of objects -/

variable {G : Type w} [Group G]

/-- Transition functions with values in a group. -/
structure TransitionData (C : Cover X I) (G : Type w) [Group G] where
  /-- The transition function on an overlap. -/
  g : I → I → X → G
  /-- The cocycle condition on the triple overlaps. -/
  cocycle : ∀ i j k x, C.mem i x → C.mem j x → C.mem k x → Path (g i j x * g j k x) (g i k x)

namespace TransitionData

variable {C : Cover X I} (T : TransitionData C G)

/-- The transition function from a subset to itself is 1. -/
noncomputable def selfPath (i : I) (x : X) (hi : C.mem i x) : Path (T.g i i x) 1 :=
  Path.stepChain (mul_eq_left.1 (T.cocycle i i i x hi hi hi).toEq)

/-- The transition function in the other direction is the inverse. -/
noncomputable def inversePath (i j : I) (x : X) (hi : C.mem i x) (hj : C.mem j x) :
    Path (T.g j i x) (T.g i j x)⁻¹ :=
  Path.stepChain (eq_inv_of_mul_eq_one_right
    ((T.cocycle i j i x hi hj hi).toEq.trans (T.selfPath i x hi).toEq))

/-- Transition functions are trivial if the trivialization may be any function: it is the
transition function to a chosen subset at each point. -/
theorem trivialization : ∃ h : I → X → G, ∀ i j x, C.mem i x → C.mem j x →
    T.g i j x = h i x * (h j x)⁻¹ := by
  refine ⟨fun i x => T.g i (C.covers x).choose x, fun i j x hi hj => ?_⟩
  have hk := (C.covers x).choose_spec
  rw [← (T.inversePath j _ x hj hk).toEq]
  exact (T.cocycle i _ j x hi hk hj).toEq.symm

end TransitionData

/-! ## The pattern of a circle covered by three arcs -/

/-- Three points covered by three subsets: the subset `i` contains the points `i` and `i + 1`.
Any two subsets have one point in common, and no point is in all three, as for three arcs that
cover a circle. -/
def arcs : Cover (Fin 3) (Fin 3) where
  mem := fun i x => x = i ∨ x = i + 1
  covers := fun x => ⟨x, Or.inl rfl⟩

/-- The group calculation for constant transition functions on three arcs: elements `a`, `b`, `c`
for the overlaps of the arcs 0 and 1, 1 and 2, and 2 and 0 are quotients of three elements
`h 0`, `h 1`, `h 2`, one for each arc, exactly if their product is 1. The theorem is about
elements of a group; it doesn't construct `TransitionData` for `arcs`. -/
theorem circle_trivial_iff (a b c : G) :
    (∃ h : Fin 3 → G, a = h 0 * (h 1)⁻¹ ∧ b = h 1 * (h 2)⁻¹ ∧ c = h 2 * (h 0)⁻¹) ↔
      a * b * c = 1 := by
  constructor
  · rintro ⟨h, rfl, rfl, rfl⟩
    group
  · intro h
    refine ⟨![1, a⁻¹, c], ?_, ?_, ?_⟩
    · show a = 1 * (a⁻¹)⁻¹
      rw [inv_inv, one_mul]
    · show b = a⁻¹ * c⁻¹
      rw [eq_inv_mul_iff_mul_eq, ← mul_eq_one_iff_eq_inv]
      exact h
    · show c = c * 1⁻¹
      rw [inv_one, mul_one]

/-- No point is in all three subsets. -/
theorem no_triple_overlap : ¬ ∃ x : Fin 3, ∀ i, arcs.mem i x := by
  unfold arcs
  decide

/-- The signs 1, 1, -1, as for the Möbius band, don't come from one constant sign for each arc.
This is the combinatorial obstruction to a constant trivialization, not a statement about the
topological bundle. -/
theorem moebius_not_trivial : ¬ ∃ h : Fin 3 → ℤˣ,
    1 = h 0 * (h 1)⁻¹ ∧ 1 = h 1 * (h 2)⁻¹ ∧ -1 = h 2 * (h 0)⁻¹ := by
  rw [circle_trivial_iff]
  decide

/-- The signs 1, -1, -1 come from one constant sign for each arc. -/
theorem double_twist_trivial : ∃ h : Fin 3 → ℤˣ,
    1 = h 0 * (h 1)⁻¹ ∧ -1 = h 1 * (h 2)⁻¹ ∧ -1 = h 2 * (h 0)⁻¹ := by
  rw [circle_trivial_iff]
  decide

end CechDescent
end Descent
end ComputationalPaths
