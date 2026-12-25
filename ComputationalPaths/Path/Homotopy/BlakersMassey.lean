/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.PushoutCompPath
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Blakers-Massey Theorem (Computational Paths)

This module records the path-level data needed for Blakers-Massey style
statements. The focus is on Path-valued commutativity witnesses and canonical
glue paths in the computational pushout.

## Key Results

- `PushoutSquare`: Path-valued commutative square data.
- `canonicalSquare`: the canonical pushout square for `PushoutCompPath`.
- `glue_cancel_right`, `glue_cancel_left`: glue cancellation via `RwEq`.
- `desc`, `desc_unique`: the universal property of the pushout.
- `IsPushout`, `canonicalSquare_isPushout`: the same as a property of a square.
- `inl_ne_inr`: without anything to glue, the two sides stay apart.
- `pointSquare_isPushout_iff`: the square with one point as corner is a pushout
  exactly when the pushout of the span has exactly one point.

## References

- Blakers and Massey, "The Homotopy Groups of a Triad"
- HoTT Book, Chapter 8.5
-/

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

/-- A square is a pushout if the legs of every other square on the same span extend
to its corner in exactly one way. -/
structure IsPushout {i : A → P} {j : B → P} (_S : PushoutSquare A B C P f g i j) : Prop where
  /-- The legs of a square extend to the corner. -/
  exists_desc : ∀ {Q : Type u} {k : A → Q} {l : B → Q}, PushoutSquare A B C Q f g k l →
    ∃ h : P → Q, (∀ a, h (i a) = k a) ∧ ∀ b, h (j b) = l b
  /-- A function on the corner is determined by its values on the legs. -/
  hom_ext : ∀ {Q : Type u} (h h' : P → Q), (∀ a, h (i a) = h' (i a)) →
    (∀ b, h (j b) = h' (j b)) → h = h'

/-- The canonical square is a pushout. -/
theorem canonicalSquare_isPushout : IsPushout (canonicalSquare A B C f g) where
  exists_desc S := ⟨desc S, fun _ => rfl, fun _ => rfl⟩
  hom_ext h h' hl hr := by
    funext x
    induction x using Quot.ind with
    | mk x =>
      cases x with
      | inl a => exact hl a
      | inr b => exact hr b

/-- One point as corner makes a square for any span. -/
noncomputable def pointSquare (f : C → A) (g : C → B) :
    PushoutSquare A B C PUnit.{u + 1} f g (fun _ => PUnit.unit) (fun _ => PUnit.unit) where
  comm _ := Path.refl _

/-- It is a pushout exactly when the pushout of the span has exactly one point. -/
theorem pointSquare_isPushout_iff :
    IsPushout (pointSquare f g) ↔
      ∃ x : PushoutCompPath A B C f g, ∀ y : PushoutCompPath A B C f g, y = x := by
  constructor
  · intro H
    obtain ⟨h, hl, hr⟩ := H.exists_desc (canonicalSquare A B C f g)
    refine ⟨h PUnit.unit, fun y => ?_⟩
    induction y using Quot.ind with
    | mk y =>
      cases y with
      | inl a => exact (hl a).symm
      | inr b => exact (hr b).symm
  · rintro ⟨x, hx⟩
    constructor
    · intro Q k l S
      refine ⟨fun _ => desc S x, fun a => ?_, fun b => ?_⟩
      · show desc S x = k a
        rw [← hx (PushoutCompPath.inl a)]
        rfl
      · show desc S x = l b
        rw [← hx (PushoutCompPath.inr b)]
        rfl
    · intro Q h h' hl hr
      funext z
      cases z
      induction x using Quot.ind with
      | mk x =>
        cases x with
        | inl a => exact hl a
        | inr b => exact hr b

/-- With a point on each side and nothing to glue, the square with one point as
corner is not a pushout. -/
theorem point_square_not_universal (hC : C → False) (a : A) (b : B) :
    ¬ IsPushout (pointSquare f g) := by
  intro H
  obtain ⟨x, hx⟩ := pointSquare_isPushout_iff.mp H
  exact inl_ne_inr hC a b ((hx _).trans (hx _).symm)

end Universal

end BlakersMassey
end Path
end ComputationalPaths
