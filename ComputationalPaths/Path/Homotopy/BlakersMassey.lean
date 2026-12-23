/-
# Blakers-Massey Theorem (Computational Paths)

This module records the path-level data needed for Blakers-Massey style
statements. The focus is on Path-valued commutativity witnesses and canonical
glue paths in the computational pushout.

## Key Results

- `PushoutSquare`: Path-valued commutative square data.
- `canonicalSquare`: the canonical pushout square for `PushoutCompPath`.
- `glue_cancel_right`, `glue_cancel_left`: glue cancellation via `RwEq`.
- `desc`, `desc_unique`: the universal property of the pushout.
- `inl_ne_inr`: without anything to glue, the two sides stay apart.

## References

- Blakers and Massey, "The Homotopy Groups of a Triad"
- HoTT Book, Chapter 8.5
-/

import ComputationalPaths.Path.CompPath.PushoutCompPath
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace BlakersMassey

universe u

/-! ## Pushout squares -/

/-- A pushout square specified by a Path-valued commutativity witness. -/
structure PushoutSquare (A B C P : Type u)
    (f : C → A) (g : C → B) (inl : A → P) (inr : B → P) : Type u where
  /-- The square commutes up to Path in the pushout corner. -/
  comm : (c : C) → Path (inl (f c)) (inr (g c))

/-- The canonical pushout square for the computational pushout type. -/
noncomputable def canonicalSquare (A B C : Type u) (f : C → A) (g : C → B) :
    PushoutSquare A B C (CompPath.PushoutCompPath A B C f g) f g
      (CompPath.PushoutCompPath.inl (A := A) (B := B) (C := C) (f := f) (g := g))
      (CompPath.PushoutCompPath.inr (A := A) (B := B) (C := C) (f := f) (g := g)) where
  comm := fun c =>
    CompPath.PushoutCompPath.glue (A := A) (B := B) (C := C) (f := f) (g := g) c

/-! ## Glue cancellation -/

/-- Glue followed by its inverse is rewrite-equivalent to the identity path. -/
noncomputable def glue_cancel_right {A B C : Type u} {f : C → A} {g : C → B} (c : C) :
    RwEq
      (Path.trans
        (CompPath.PushoutCompPath.glue (A := A) (B := B) (C := C) (f := f) (g := g) c)
        (CompPath.PushoutCompPath.glueInv (A := A) (B := B) (C := C) (f := f) (g := g) c))
      (Path.refl
        (CompPath.PushoutCompPath.inl (A := A) (B := B) (C := C) (f := f) (g := g) (f c))) := by
  simpa [CompPath.PushoutCompPath.glueInv] using
    (rweq_cmpA_inv_right
      (p := CompPath.PushoutCompPath.glue (A := A) (B := B) (C := C) (f := f) (g := g) c))

/-- Inverse glue followed by glue is rewrite-equivalent to the identity path. -/
noncomputable def glue_cancel_left {A B C : Type u} {f : C → A} {g : C → B} (c : C) :
    RwEq
      (Path.trans
        (CompPath.PushoutCompPath.glueInv (A := A) (B := B) (C := C) (f := f) (g := g) c)
        (CompPath.PushoutCompPath.glue (A := A) (B := B) (C := C) (f := f) (g := g) c))
      (Path.refl
        (CompPath.PushoutCompPath.inr (A := A) (B := B) (C := C) (f := f) (g := g) (g c))) := by
  simpa [CompPath.PushoutCompPath.glueInv] using
    (rweq_cmpA_inv_left
      (p := CompPath.PushoutCompPath.glue (A := A) (B := B) (C := C) (f := f) (g := g) c))

/-! ## The universal property

A square under `f` and `g` with corner `P` is the same as a function from the
pushout to `P`.  This singles out the pushout among all corners of squares. -/

section Universal

open CompPath (PushoutCompPath)

variable {A B C P : Type u} {f : C → A} {g : C → B}

/-- The function out of the pushout given by a square. -/
noncomputable def desc {i : A → P} {j : B → P} (S : PushoutSquare A B C P f g i j) :
    PushoutCompPath A B C f g → P :=
  Quot.lift (Sum.elim i j) (by
    rintro _ _ ⟨c⟩
    exact (S.comm c).toEq)

/-- It extends the left leg. -/
noncomputable def desc_inl {i : A → P} {j : B → P} (S : PushoutSquare A B C P f g i j) (a : A) :
    Path (desc S (PushoutCompPath.inl a)) (i a) :=
  Path.stepChain rfl

/-- It extends the right leg. -/
noncomputable def desc_inr {i : A → P} {j : B → P} (S : PushoutSquare A B C P f g i j) (b : B) :
    Path (desc S (PushoutCompPath.inr b)) (j b) :=
  Path.stepChain rfl

/-- It is the only function that extends both legs. -/
theorem desc_unique {i : A → P} {j : B → P} (S : PushoutSquare A B C P f g i j)
    (h : PushoutCompPath A B C f g → P) (hl : ∀ a, h (PushoutCompPath.inl a) = i a)
    (hr : ∀ b, h (PushoutCompPath.inr b) = j b) : h = desc S := by
  funext x
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inl a => exact hl a
    | inr b => exact hr b

/-- A square exists on given legs exactly when they extend to the pushout. -/
theorem square_nonempty_iff (i : A → P) (j : B → P) :
    Nonempty (PushoutSquare A B C P f g i j) ↔
      ∃ h : PushoutCompPath A B C f g → P,
        (∀ a, h (PushoutCompPath.inl a) = i a) ∧ ∀ b, h (PushoutCompPath.inr b) = j b := by
  constructor
  · rintro ⟨S⟩
    exact ⟨desc S, fun _ => rfl, fun _ => rfl⟩
  · rintro ⟨h, hl, hr⟩
    refine ⟨⟨fun c => Path.stepChain ?_⟩⟩
    rw [← hl, ← hr, (PushoutCompPath.glue (f := f) (g := g) c).toEq]

/-- A point of `A` and a point of `B` are only identified if there is something to
glue along. -/
theorem inl_ne_inr (hC : C → False) (a : A) (b : B) :
    (PushoutCompPath.inl a : PushoutCompPath A B C f g) ≠ PushoutCompPath.inr b := by
  intro h
  let S : PushoutSquare A B C (ULift.{u} Bool) f g (fun _ => ⟨true⟩) (fun _ => ⟨false⟩) :=
    ⟨fun c => (hC c).elim⟩
  have h' : (⟨true⟩ : ULift.{u} Bool) = ⟨false⟩ := _root_.congrArg (desc S) h
  exact Bool.noConfusion (_root_.congrArg ULift.down h')

/-- One point as corner makes a square for any span.  It is the pushout only if
the pushout has one point; for two points and nothing to glue it is not. -/
theorem point_square_not_universal :
    ¬ ∀ i j : Unit → Bool,
      ∃ h : Unit → Bool, (∀ a : Unit, h a = i a) ∧ ∀ b : Unit, h b = j b := by
  intro H
  obtain ⟨h, h₁, h₂⟩ := H (fun _ => true) (fun _ => false)
  exact Bool.noConfusion ((h₁ ()).symm.trans (h₂ ()))

end Universal

/-! ## Summary -/

end BlakersMassey
end Path
end ComputationalPaths
