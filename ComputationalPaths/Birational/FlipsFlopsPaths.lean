/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Flips and flops

`FlipFlopPathData` records two maps `flip` and `flop` of a type and a function `canonical` that
is constant along both, as a birational invariant is. This is all that the general lemmas use.
Nothing in the record says that the two maps are flips or flops: both have the same law, and there
is no variety, no small contraction and no canonical divisor.

The section on toric walls gives the difference between the two in numbers. The group `ℂˣ` acts on
`ℂ⁴` with weights `(a, b, -c, -d)`, and the two quotients are small modifications of each other over
a common base. The curve that is contracted on the first one is the weighted line `ℙ(a, b)`, and
the canonical divisor has the degree `(c + d - a - b) / lcm (a, b)` on it, if any three of the
weights have no common divisor. Crossing the wall is a flip if this is negative and a flop if it is
zero. The quotients themselves aren't constructed here, only
the weights are used.

## Key Results

- `ToricWall.canonicalNumber_cross`: crossing the wall changes the sign of the degree
- `ToricWall.flip_flip`: a flip can't be repeated
- `ToricWall.flop_flop`: a flop is undone by a second flop
- `ToricWall.flip_ne_flop`: the two maps differ
- `toricFlipFlop`: the walls as an example of `FlipFlopPathData`

## References

- Kollár and Mori, "Birational Geometry of Algebraic Varieties", Section 6.1
- Reid, "What is a flip?"
-/

namespace ComputationalPaths
namespace Birational
namespace FlipsFlopsPaths

open Path

universe u

/-- Two maps `flip` and `flop` and a function `canonical` that is constant along both. The function
`center` is data without a law. For the difference between flips and flops see `ToricWall`. -/
structure FlipFlopPathData (X : Type u) where
  flip : X → X
  flop : X → X
  canonical : X → X
  center : X → X
  flipPath : ∀ x : X, Path (canonical (flip x)) (canonical x)
  flopPath : ∀ x : X, Path (canonical (flop x)) (canonical x)

/-- Atomic rewrite step for normalized birational path concatenations. -/
inductive FlipFlopStep : {X : Type u} → {a b : X} → Path a b → Path a b → Type u
  | contract_right {X : Type u} {a b : X} (p : Path a b) :
      FlipFlopStep (Path.trans p (Path.refl b)) p

/-- Birational rewrite steps induce rewrite equivalence. -/
noncomputable def FlipFlopStep.to_rweq {X : Type u} {a b : X} {p q : Path a b}
    (h : FlipFlopStep p q) : RwEq p q := by
  cases h
  exact rweq_of_step (Path.Step.trans_refl_right _)

namespace FlipFlopPathData

variable {X : Type u} (B : FlipFlopPathData X)

/-- The function `canonical` maps paths to paths, as every function does. -/
noncomputable def canonicalPath {x y : X} (p : Path x y) : Path (B.canonical x) (B.canonical y) :=
  Path.congrArg B.canonical p

/-- The function `center` maps paths to paths, as every function does. -/
noncomputable def centerPath {x y : X} (p : Path x y) : Path (B.center x) (B.center y) :=
  Path.congrArg B.center p

/-- Canonical path for the basic `flip ∘ flop` birational cycle. -/
noncomputable def flipThenFlopCanonicalPath (x : X) :
    Path (B.canonical (B.flip (B.flop x))) (B.canonical x) :=
  Path.trans (B.flipPath (B.flop x)) (B.flopPath x)

/-- Canonical path for the basic `flop ∘ flip` birational cycle. -/
noncomputable def flopThenFlipCanonicalPath (x : X) :
    Path (B.canonical (B.flop (B.flip x))) (B.canonical x) :=
  Path.trans (B.flopPath (B.flip x)) (B.flipPath x)

/-- Flip path cancellation on the left by inverse. -/
noncomputable def flipPathCancelLeft (x : X) :
    RwEq
      (Path.trans (Path.symm (B.flipPath x)) (B.flipPath x))
      (Path.refl (B.canonical x)) :=
  rweq_cmpA_inv_left (B.flipPath x)

/-- Flop path cancellation on the left by inverse. -/
noncomputable def flopPathCancelLeft (x : X) :
    RwEq
      (Path.trans (Path.symm (B.flopPath x)) (B.flopPath x))
      (Path.refl (B.canonical x)) :=
  rweq_cmpA_inv_left (B.flopPath x)

/-- Primitive right-unit normalization for `flip ∘ flop` canonical paths. -/
noncomputable def flipThenFlopNormalize (x : X) :
    RwEq
      (Path.trans (B.flipThenFlopCanonicalPath x) (Path.refl (B.canonical x)))
      (B.flipThenFlopCanonicalPath x) :=
  rweq_of_step (Path.Step.trans_refl_right _)

/-- Primitive right-unit normalization for `flop ∘ flip` canonical paths. -/
noncomputable def flopThenFlipNormalize (x : X) :
    RwEq
      (Path.trans (B.flopThenFlipCanonicalPath x) (Path.refl (B.canonical x)))
      (B.flopThenFlipCanonicalPath x) :=
  rweq_of_step (Path.Step.trans_refl_right _)

end FlipFlopPathData

/-! ## Toric walls -/

/-- The weights `(a, b, -c, -d)` of an action of `ℂˣ` on `ℂ⁴`, together with the side of the wall:
`(a, b)` are the weights of the curve on this side and `(c, d)` those of the curve on the other
one. The weights should be positive, but no result needs this. -/
structure ToricWall where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
deriving Repr, DecidableEq

namespace ToricWall

/-- The degree of the canonical divisor on the curve of this side, times the positive number
`lcm (a, b)`, which is `a b` if `a` and `b` have no common divisor. -/
def canonicalNumber (w : ToricWall) : Int := (w.c + w.d : Int) - (w.a + w.b)

/-- The other side of the wall. -/
def cross (w : ToricWall) : ToricWall := ⟨w.c, w.d, w.a, w.b⟩

/-- On the other side the degree has the other sign. -/
theorem canonicalNumber_cross (w : ToricWall) :
    w.cross.canonicalNumber = -w.canonicalNumber := by
  show ((w.a + w.b : Int) - (w.c + w.d)) = -((w.c + w.d : Int) - (w.a + w.b))
  omega

/-- The flip: the wall is crossed if the canonical divisor is negative on the curve. -/
def flip (w : ToricWall) : ToricWall := if w.canonicalNumber < 0 then w.cross else w

/-- The flop: the wall is crossed if the canonical divisor is zero on the curve. -/
def flop (w : ToricWall) : ToricWall := if w.canonicalNumber = 0 then w.cross else w

/-- After a flip the canonical divisor isn't negative on the curve. -/
theorem canonicalNumber_flip (w : ToricWall) : 0 ≤ w.flip.canonicalNumber := by
  unfold flip
  split
  · rw [canonicalNumber_cross]
    omega
  · omega

/-- A flop doesn't change the degree of the canonical divisor. -/
theorem canonicalNumber_flop (w : ToricWall) : w.flop.canonicalNumber = w.canonicalNumber := by
  unfold flop
  split
  · rw [canonicalNumber_cross]
    omega
  · rfl

/-- A flip can't be repeated. -/
theorem flip_flip (w : ToricWall) : w.flip.flip = w.flip :=
  if_neg (Int.not_lt.2 w.canonicalNumber_flip)

/-- The flop of a flop is the wall that one started from. -/
theorem flop_flop (w : ToricWall) : w.flop.flop = w := by
  by_cases h : w.canonicalNumber = 0
  · have h1 : w.flop = w.cross := if_pos h
    rw [h1]
    exact if_pos (by rw [canonicalNumber_cross, h]; rfl)
  · have h1 : w.flop = w := if_neg h
    rw [h1, h1]

/-- For the weights `(2, 1, -1, -1)` the degree is `-1 / 2`, so there is a flip and no flop. For
`(3, 1, -2, -2)` it is zero, so there is a flop and no flip. -/
theorem flip_ne_flop :
    (⟨2, 1, 1, 1⟩ : ToricWall).flip = ⟨1, 1, 2, 1⟩ ∧ (⟨2, 1, 1, 1⟩ : ToricWall).flop =
    ⟨2, 1, 1, 1⟩ ∧
      (⟨3, 1, 2, 2⟩ : ToricWall).flip = ⟨3, 1, 2, 2⟩ ∧
      (⟨3, 1, 2, 2⟩ : ToricWall).flop = ⟨2, 2, 3, 1⟩ := by
  decide

/-- One of the two sides, chosen by the order of the weights. It stands for the common base of both
sides. -/
def base (w : ToricWall) : ToricWall :=
  if w.a < w.c ∨ w.a = w.c ∧ w.b ≤ w.d then w else w.cross

/-- Both sides have the same base. -/
theorem base_cross (w : ToricWall) : w.cross.base = w.base := by
  obtain ⟨a, b, c, d⟩ := w
  unfold base cross
  dsimp only
  split <;> split <;> first | rfl | (simp only [ToricWall.mk.injEq]; omega)

theorem base_flip (w : ToricWall) : w.flip.base = w.base := by
  unfold flip
  split
  · exact w.base_cross
  · rfl

theorem base_flop (w : ToricWall) : w.flop.base = w.base := by
  unfold flop
  split
  · exact w.base_cross
  · rfl

end ToricWall

/-- The flips and flops of toric walls, with the base as invariant. -/
noncomputable def toricFlipFlop : FlipFlopPathData ToricWall where
  flip := ToricWall.flip
  flop := ToricWall.flop
  canonical := ToricWall.base
  center := ToricWall.base
  flipPath := fun w => Path.stepChain w.base_flip
  flopPath := fun w => Path.stepChain w.base_flop

end FlipsFlopsPaths
end Birational
end ComputationalPaths
