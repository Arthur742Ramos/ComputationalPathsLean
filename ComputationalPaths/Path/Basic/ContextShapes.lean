/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Shapes of unary contexts

A `ContextShape` is a hole under finitely many unary functions.  Its composition is defined on
the shapes, so the functions of a context stay visible.

## Main results

- `ContextShape.comp_assoc`, `ContextShape.hole_comp`: shapes compose associatively, with the hole
  as a unit
- `ContextShape.map_eq_context_map`: a shape acts on paths as the context that it stands for
- `comp_not_commutative`: the order of the functions matters
-/

namespace ComputationalPaths.Path.Context

open ComputationalPaths
open ComputationalPaths.Path

universe u

/-! ## Syntactic context composition -/

/-- A unary context shape built from a hole and unary layers. -/
inductive ContextShape (A : Type u) : Type (u + 1) where
  | hole : ContextShape A
  | layer (f : A → A) (inner : ContextShape A) : ContextShape A

namespace ContextShape

variable {A : Type u}

/-- Interpret a context shape as an actual unary context. -/
noncomputable def fill : ContextShape A → A → A
  | hole => fun a => a
  | layer f inner => fun a => f (fill inner a)

/-- The context `A → A` that a shape describes. -/
noncomputable def toContext (S : ContextShape A) : Context A A := ⟨fill S⟩

/-- Action of a context shape on paths. -/
noncomputable def map : (S : ContextShape A) → {a b : A} → Path a b → Path (fill S a) (fill S b)
  | hole, _, _, p => p
  | layer f inner, _, _, p => Path.congrArg f (map inner p)

/-- Structural composition of context shapes. -/
noncomputable def comp : ContextShape A → ContextShape A → ContextShape A
  | S, hole => S
  | S, layer f inner => layer f (comp S inner)

/-- Filling a composite fills the first shape and then the second. -/
theorem fill_comp (S T : ContextShape A) (a : A) : fill (comp S T) a = fill T (fill S a) := by
  induction T with
  | hole => rfl
  | layer f inner ih => exact _root_.congrArg f ih

/-- The context of a composite is the composite of the contexts. -/
theorem compose_yields_context (S T : ContextShape A) :
    toContext (comp S T) = Context.comp (toContext T) (toContext S) := by
  have h : fill (comp S T) = fun a => fill T (fill S a) := funext (fill_comp S T)
  show Context.mk _ = Context.mk _
  rw [h]
  rfl

/-- Composition of shapes is associative. -/
theorem comp_assoc (S T U : ContextShape A) : comp (comp S T) U = comp S (comp T U) := by
  induction U with
  | hole => rfl
  | layer f inner ih => exact _root_.congrArg (layer f) ih

/-- The hole is a unit on the left.  On the right it is one by definition. -/
theorem hole_comp (S : ContextShape A) : comp hole S = S := by
  induction S with
  | hole => rfl
  | layer f inner ih => exact _root_.congrArg (layer f) ih

/-- The action of a shape is the one of its context, as an equality of paths. -/
theorem map_eq_context_map (S : ContextShape A) {a b : A} (p : Path a b) :
    map S p = Context.map (toContext S) p := by
  induction S with
  | hole => exact (Path.congrArg_id p).symm
  | layer f inner ih =>
    show Path.congrArg f (map inner p) = _
    rw [ih]
    exact (Path.congrArg_comp f (fill inner) p).symm

/-- The action of a shape on a composite path. -/
theorem map_trans (S : ContextShape A) {a b c : A} (p : Path a b) (q : Path b c) :
    map S (Path.trans p q) = Path.trans (map S p) (map S q) := by
  rw [map_eq_context_map, map_eq_context_map, map_eq_context_map]
  exact Context.map_trans (toContext S) p q

/-- Add one and then double. -/
noncomputable def succThenDouble : ContextShape Nat :=
  comp (layer (fun n => n + 1) hole) (layer (fun n => 2 * n) hole)

/-- Double and then add one. -/
noncomputable def doubleThenSucc : ContextShape Nat :=
  comp (layer (fun n => 2 * n) hole) (layer (fun n => n + 1) hole)

/-- At `1` the first gives `4`. -/
noncomputable def succThenDouble_one : Path (fill succThenDouble 1) 4 :=
  Path.stepChain rfl

/-- At `1` the second gives `3`. -/
noncomputable def doubleThenSucc_one : Path (fill doubleThenSucc 1) 3 :=
  Path.stepChain rfl

/-- So the order of composition matters. -/
theorem comp_not_commutative : succThenDouble ≠ doubleThenSucc := by
  intro h
  have h' : (4 : Nat) = 3 := _root_.congrArg (fun S => fill S 1) h
  exact absurd h' (by decide)

end ContextShape

/-! ## Context congruence closure -/

section ContextCongruence

variable {A : Type u} {B : Type u}

/-- Hole substitution preserves rewrite equivalence: if `p ≈ q`, then `C[p] ≈ C[q]`. -/
noncomputable def context_hole_substitution_preserves_rweq
    (C : Context A B) {a₁ a₂ : A}
    {p q : Path a₁ a₂} (h : RwEq p q) :
    RwEq (Context.map C p) (Context.map C q) := by
  induction h with
  | refl _ =>
      exact RwEq.refl _
  | step hStep =>
      exact RwEq.step (Step.context_congr (A := A) (B := B) C hStep)
  | symm _ ih =>
      exact RwEq.symm ih
  | trans _ _ ih₁ ih₂ =>
      exact RwEq.trans ih₁ ih₂

/-- Context application commutes with path transitivity. -/
noncomputable def context_map_trans_commutes
    (C : Context A B) {a b c : A}
    (p : Path a b) (q : Path b c) :
    RwEq (Context.map C (Path.trans p q))
      (Path.trans (Context.map C p) (Context.map C q)) :=
  rweq_of_eq (Context.map_trans C p q)

/-- Congruence closure for trans under context application. -/
noncomputable def context_trans_congruence_closure
    (C : Context A B) {a b c : A}
    {p p' : Path a b} {q q' : Path b c}
    (hp : RwEq p p') (hq : RwEq q q') :
    RwEq (Context.map C (Path.trans p q))
      (Context.map C (Path.trans p' q')) := by
  have hcomm₁ :
      RwEq (Context.map C (Path.trans p q))
        (Path.trans (Context.map C p) (Context.map C q)) :=
    context_map_trans_commutes (C := C) p q
  have hcomm₂ :
      RwEq (Context.map C (Path.trans p' q'))
        (Path.trans (Context.map C p') (Context.map C q')) :=
    context_map_trans_commutes (C := C) p' q'
  have hmap₁ : RwEq (Context.map C p) (Context.map C p') :=
    context_hole_substitution_preserves_rweq (C := C) hp
  have hmap₂ : RwEq (Context.map C q) (Context.map C q') :=
    context_hole_substitution_preserves_rweq (C := C) hq
  have htrans :
      RwEq (Path.trans (Context.map C p) (Context.map C q))
        (Path.trans (Context.map C p') (Context.map C q')) :=
    rweq_trans_congr hmap₁ hmap₂
  exact RwEq.trans hcomm₁ (RwEq.trans htrans (RwEq.symm hcomm₂))

end ContextCongruence

/-! ## BiContext interaction with whiskering -/

section BiContextWhiskering

variable {A : Type u} {B : Type u} {C : Type u}

/-- Left whiskering interacts with bicontext left mapping by congruence closure. -/
noncomputable def biContext_mapLeft_whisker
    (K : BiContext A B C) (b : B)
    {a₁ a₂ : A} {p q : Path a₁ a₂}
    {x : C} (r : Path x (K.fill a₁ b))
    (h : RwEq p q) :
    RwEq (Path.trans r (BiContext.mapLeft K p b))
      (Path.trans r (BiContext.mapLeft K q b)) := by
  induction h with
  | refl _ =>
      exact RwEq.refl _
  | step hStep =>
      exact RwEq.step
        (Step.trans_congr_right r
          (Step.biContext_mapLeft_congr
            (A := A) (B := B) (C := C) (K := K) (b := b) hStep))
  | symm _ ih =>
      exact RwEq.symm ih
  | trans _ _ ih₁ ih₂ =>
      exact RwEq.trans ih₁ ih₂

/-- Right whiskering interacts with bicontext right mapping by congruence closure. -/
noncomputable def biContext_mapRight_whisker
    (K : BiContext A B C) (a : A)
    {b₁ b₂ : B} {p q : Path b₁ b₂}
    {y : C} (r : Path (K.fill a b₂) y)
    (h : RwEq p q) :
    RwEq (Path.trans (BiContext.mapRight K a p) r)
      (Path.trans (BiContext.mapRight K a q) r) := by
  induction h with
  | refl _ =>
      exact RwEq.refl _
  | step hStep =>
      exact RwEq.step
        (Step.trans_congr_left r
          (Step.biContext_mapRight_congr
            (A := A) (B := B) (C := C) (K := K) (a := a) hStep))
  | symm _ ih =>
      exact RwEq.symm ih
  | trans _ _ ih₁ ih₂ =>
      exact RwEq.trans ih₁ ih₂

end BiContextWhiskering

end ComputationalPaths.Path.Context
