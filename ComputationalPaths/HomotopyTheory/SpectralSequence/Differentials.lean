/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.HomotopyTheory.SpectralSequence.Pages
import Mathlib.Data.ZMod.Basic

/-!
# Spectral sequence differentials

This module packages differentials with explicit `Path` witnesses for `d² = 0` and for the
compatibility with the transitions between pages, together with `RwEq` consequences. The
base element of a term stands for zero. The bidegree of the differential isn't recorded: it
sends a term to itself.

## Key Results

- `Differentials.IsCycle` and `Differentials.IsBoundary`, and `Differentials.boundary_isCycle`
- `mod4Differentials_exact`: for multiplication by 2 on the integers modulo 4 every cycle is a
  boundary
- `mod8Differentials_not_exact`: for multiplication by 4 on the integers modulo 8 this fails
- `negation_no_differential`: negation on the integers isn't a differential
-/

namespace ComputationalPaths
namespace SpectralSequence

open Path

universe u

/-- Path-level data for differentials on a page package. -/
structure Differentials (E : Pages.{u}) where
  /-- Differential map on each page and bidegree. -/
  d : (r p q : Nat) → E.term p q → E.term p q
  /-- Path witness for `d² = 0`. -/
  dSquaredPath :
    ∀ (r p q : Nat) (x : E.term p q),
      Path (d r p q (d r p q x)) (E.base p q)
  /-- Primitive rewrite witness for right-unit normalization on `d² = 0`. -/
  dSquaredStep :
    ∀ (r p q : Nat) (x : E.term p q),
      Path.Step
        (Path.trans (dSquaredPath r p q x) (Path.refl (E.base p q)))
        (dSquaredPath r p q x)
  /-- Path witness that differential commutes with page transition on base terms. -/
  commutePath :
    ∀ (r p q : Nat),
      Path (E.shift r p q (d r p q (E.base p q)))
        (d (r + 1) p q (E.shift r p q (E.base p q)))
  /-- Primitive rewrite witness for left-unit normalization on commutation paths. -/
  commuteStep :
    ∀ (r p q : Nat),
      Path.Step
        (Path.trans
          (Path.refl (E.shift r p q (d r p q (E.base p q))))
          (commutePath r p q))
        (commutePath r p q)

namespace Differentials

variable {E : Pages.{u}} (D : Differentials E)

/-- The path `dSquaredPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def d_squared_rweq (r p q : Nat) (x : E.term p q) :
    RwEq
      (Path.trans (D.dSquaredPath r p q x) (Path.refl (E.base p q)))
      (D.dSquaredPath r p q x) :=
  rweq_of_step (D.dSquaredStep r p q x)

/-- The inverse of `dSquaredPath`, composed with it, is trivial. -/
noncomputable def d_squared_cancel_rweq (r p q : Nat) (x : E.term p q) :
    RwEq
      (Path.trans (Path.symm (D.dSquaredPath r p q x)) (D.dSquaredPath r p q x))
      (Path.refl (E.base p q)) :=
  rweq_cmpA_inv_left (D.dSquaredPath r p q x)

/-- The reflexive path, composed with `commutePath`, reduces to `commutePath`. -/
noncomputable def commute_rweq (r p q : Nat) :
    RwEq
      (Path.trans
        (Path.refl (E.shift r p q (D.d r p q (E.base p q))))
        (D.commutePath r p q))
      (D.commutePath r p q) :=
  rweq_of_step (D.commuteStep r p q)

/-- The inverse of `commutePath`, composed with it, is trivial. -/
noncomputable def commute_cancel_rweq (r p q : Nat) :
    RwEq
      (Path.trans (Path.symm (D.commutePath r p q)) (D.commutePath r p q))
      (Path.refl (D.d (r + 1) p q (E.shift r p q (E.base p q)))) :=
  rweq_cmpA_inv_left (D.commutePath r p q)

/-- Composite boundary loop induced by the `d² = 0` witness. -/
noncomputable def boundaryLoop (r p q : Nat) (x : E.term p q) :
    Path (D.d r p q (D.d r p q x)) (D.d r p q (D.d r p q x)) :=
  Path.trans (D.dSquaredPath r p q x) (Path.symm (D.dSquaredPath r p q x))

/-- The loop from `dSquaredPath` and its inverse is trivial. -/
noncomputable def boundaryLoop_contracts (r p q : Nat) (x : E.term p q) :
    RwEq (D.boundaryLoop r p q x)
      (Path.refl (D.d r p q (D.d r p q x))) := by
  unfold boundaryLoop
  exact rweq_cmpA_inv_right (D.dSquaredPath r p q x)

/-- Apply page transition to the `d² = 0` witness. -/
noncomputable def stabilizedBoundary (r p q : Nat) (x : E.term p q) :
    Path
      (E.shift r p q (D.d r p q (D.d r p q x)))
      (E.shift r p q (E.base p q)) :=
  Path.congrArg (E.shift r p q) (D.dSquaredPath r p q x)

/-- The path `stabilizedBoundary`, composed with its inverse, is trivial. -/
noncomputable def stabilizedBoundary_contracts (r p q : Nat) (x : E.term p q) :
    RwEq
      (Path.trans (D.stabilizedBoundary r p q x) (Path.symm (D.stabilizedBoundary r p q x)))
      (Path.refl (E.shift r p q (D.d r p q (D.d r p q x)))) :=
  rweq_cmpA_inv_right (D.stabilizedBoundary r p q x)

/-- A cycle is an element whose differential is the base element. -/
def IsCycle (r p q : Nat) (x : E.term p q) : Prop := D.d r p q x = E.base p q

/-- A boundary is a value of the differential. -/
def IsBoundary (r p q : Nat) (x : E.term p q) : Prop := ∃ y, D.d r p q y = x

/-- Every boundary is a cycle. -/
theorem boundary_isCycle {r p q : Nat} {x : E.term p q} (h : D.IsBoundary r p q x) :
    D.IsCycle r p q x := by
  obtain ⟨y, rfl⟩ := h
  exact (D.dSquaredPath r p q y).toEq

end Differentials

/-- Trivial differential package over the trivial page package. -/
noncomputable def trivialDifferentials : Differentials trivialPages where
  d := fun _ _ _ _ => PUnit.unit
  dSquaredPath := fun _ _ _ _ => Path.refl PUnit.unit
  dSquaredStep := fun _ _ _ _ => Path.Step.trans_refl_right (Path.refl PUnit.unit)
  commutePath := fun _ _ _ => Path.refl PUnit.unit
  commuteStep := fun _ _ _ => Path.Step.trans_refl_left (Path.refl PUnit.unit)

/-! ## Multiplication on integers and residues -/

/-- The same type with a base element on all pages, and the identity as transition. -/
noncomputable def constantPages (A : Type u) (a : A) : Pages where
  term := fun _ _ => A
  base := fun _ _ => a
  shift := fun _ _ _ x => x
  twoShift := fun _ _ _ x => x
  shiftPath := fun _ _ _ x => Path.refl x
  shiftStep := fun _ _ _ _ => Path.Step.trans_refl_right _

/-- Multiplication by `c` on the integers modulo `n`, where `n` divides `c²`. -/
noncomputable def residueDifferentials (n : Nat) (c : ZMod n) (h : c * c = 0) :
    Differentials (constantPages (ZMod n) 0) where
  d := fun _ _ _ (x : ZMod n) => c * x
  dSquaredPath := fun _ _ _ (x : ZMod n) => Path.stepChain (by
    show c * (c * x) = 0
    rw [← mul_assoc, h, zero_mul])
  dSquaredStep := fun _ _ _ _ => Path.Step.trans_refl_right _
  commutePath := fun _ _ _ => Path.refl _
  commuteStep := fun _ _ _ => Path.Step.trans_refl_left _

/-- For multiplication by 2 modulo 4 every cycle is a boundary. -/
theorem mod4Differentials_exact (r p q : Nat) (x : ZMod 4)
    (h : (residueDifferentials 4 2 (by decide)).IsCycle r p q x) :
    (residueDifferentials 4 2 (by decide)).IsBoundary r p q x := by
  have key : ∀ x : ZMod 4, 2 * x = 0 → ∃ y, 2 * y = x := by decide
  exact key x h

/-- For multiplication by 4 modulo 8 the element 2 is a cycle, but not a boundary. -/
theorem mod8Differentials_not_exact (r p q : Nat) :
    (residueDifferentials 8 4 (by decide)).IsCycle r p q (2 : ZMod 8) ∧
      ¬ (residueDifferentials 8 4 (by decide)).IsBoundary r p q (2 : ZMod 8) := by
  refine ⟨show (4 * 2 : ZMod 8) = 0 by decide, ?_⟩
  show ¬ ∃ y : ZMod 8, 4 * y = 2
  decide

/-- Negation fixes the base element 0 of the integers, but its square isn't zero. -/
theorem negation_no_differential : ¬ ∃ D : Differentials (constantPages Int 0),
    ∀ (r p q : Nat) (x : Int), D.d r p q x = -x := by
  rintro ⟨D, h⟩
  have h1 := (D.dSquaredPath 0 0 0 (1 : Int)).toEq
  rw [h, h] at h1
  exact absurd h1 (by decide : ¬ (- -1 : Int) = 0)

end SpectralSequence
end ComputationalPaths
