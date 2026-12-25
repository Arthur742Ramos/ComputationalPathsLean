/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Homotopy.Loops
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Loop space recognition (computational paths)

This module packages a lightweight recognition principle for loop spaces using
computational paths.  A type is recognized as a loop space once it is equipped
with a `Path`-based equivalence to `LoopSpace` at some basepoint.  This is weaker
than the recognition principle of topology: there is no condition on composition.

## Key Results

- `PathSimpleEquiv`: equivalence whose inverse laws are witnessed by `Path`
- `LoopSpaceRecognition`: data recognizing a type as a loop space
- `recognizeLoopSpace`, `recognizeLoopSpaceOfSimpleEquiv`: basic constructors
- `natRecognition`: the natural numbers are the raw loops of a point
- `not_recognition_of_finite`: a finite type is not recognized
- `not_recognition_group`: no group is recognized with its product going to composition

## References

- HoTT Book, Chapter 2 (loop spaces)
-/

namespace ComputationalPaths
namespace Path
namespace CompPath
namespace LoopSpaceRecognition

universe u v

/-! ## Path-based equivalences -/

/-- Path-based equivalence structure (inverse laws witnessed by `Path`). -/
structure PathSimpleEquiv (α : Type u) (β : Type v) where
  /-- Forward map. -/
  toFun : α → β
  /-- Inverse map. -/
  invFun : β → α
  /-- Inverse after forward map is the identity, as a `Path`. -/
  left_inv : ∀ x : α, Path (invFun (toFun x)) x
  /-- Forward after inverse map is the identity, as a `Path`. -/
  right_inv : ∀ y : β, Path (toFun (invFun y)) y

/-- Identity `PathSimpleEquiv`. -/
noncomputable def pathSimpleEquivRefl (α : Type u) : PathSimpleEquiv α α :=
  { toFun := _root_.id
    invFun := _root_.id
    left_inv := fun x => Path.refl x
    right_inv := fun x => Path.refl x }

/-- Convert a `SimpleEquiv` into a `PathSimpleEquiv`. -/
noncomputable def simpleEquivToPathSimpleEquiv {α : Type u} {β : Type v} (e : SimpleEquiv α β) :
    PathSimpleEquiv α β :=
  { toFun := e.toFun
    invFun := e.invFun
    left_inv := fun x => Path.stepChain (e.left_inv x)
    right_inv := fun y => Path.stepChain (e.right_inv y) }

/-! ## Recognition data -/

/-- Data recognizing a type as a loop space. -/
structure _root_.ComputationalPaths.Path.CompPath.LoopSpaceRecognition (L : Type u) :
    Type (u + 1) where
  /-- Underlying space whose loop space is recognized. -/
  space : Type u
  /-- Basepoint of the underlying space. -/
  base : space
  /-- Path-based equivalence to the loop space. -/
  equiv : PathSimpleEquiv L (LoopSpace space base)

/-- Any loop space recognizes itself. -/
noncomputable def recognizeLoopSpace (A : Type u) (a : A) :
    LoopSpaceRecognition (LoopSpace A a) :=
  { space := A
    base := a
    equiv := pathSimpleEquivRefl (LoopSpace A a) }

/-- Recognition obtained from a `SimpleEquiv` to a loop space. -/
noncomputable def recognizeLoopSpaceOfPathSimpleEquiv {L : Type u} {A : Type u} (a : A)
    (e : PathSimpleEquiv L (LoopSpace A a)) : LoopSpaceRecognition L :=
  { space := A
    base := a
    equiv := e }

/-- Recognition obtained from a `SimpleEquiv` to a loop space. -/
noncomputable def recognizeLoopSpaceOfSimpleEquiv {L : Type u} {A : Type u} (a : A)
    (e : SimpleEquiv L (LoopSpace A a)) : LoopSpaceRecognition L :=
  recognizeLoopSpaceOfPathSimpleEquiv a (simpleEquivToPathSimpleEquiv e)

/-! ## The constructors on elements -/

theorem pathSimpleEquivRefl_toFun_apply (α : Type u) (x : α) :
    (pathSimpleEquivRefl α).toFun x = x := by
  rfl

theorem pathSimpleEquivRefl_invFun_apply (α : Type u) (x : α) :
    (pathSimpleEquivRefl α).invFun x = x := by
  rfl

theorem pathSimpleEquivRefl_left_inv_apply (α : Type u) (x : α) :
    (pathSimpleEquivRefl α).left_inv x = Path.refl x := by
  rfl

theorem pathSimpleEquivRefl_right_inv_apply (α : Type u) (x : α) :
    (pathSimpleEquivRefl α).right_inv x = Path.refl x := by
  rfl

theorem simpleEquivToPathSimpleEquiv_toFun_apply {α : Type u} {β : Type v}
    (e : SimpleEquiv α β) (x : α) :
    (simpleEquivToPathSimpleEquiv e).toFun x = e.toFun x := by
  rfl

theorem simpleEquivToPathSimpleEquiv_invFun_apply {α : Type u} {β : Type v}
    (e : SimpleEquiv α β) (y : β) :
    (simpleEquivToPathSimpleEquiv e).invFun y = e.invFun y := by
  rfl

theorem simpleEquivToPathSimpleEquiv_left_inv_path {α : Type u} {β : Type v}
    (e : SimpleEquiv α β) (x : α) :
    (simpleEquivToPathSimpleEquiv e).left_inv x = Path.stepChain (e.left_inv x) := by
  rfl

theorem simpleEquivToPathSimpleEquiv_right_inv_path {α : Type u} {β : Type v}
    (e : SimpleEquiv α β) (y : β) :
    (simpleEquivToPathSimpleEquiv e).right_inv y = Path.stepChain (e.right_inv y) := by
  rfl

theorem simpleEquivToPathSimpleEquiv_left_inv_toEq {α : Type u} {β : Type v}
    (e : SimpleEquiv α β) (x : α) :
    Path.toEq ((simpleEquivToPathSimpleEquiv e).left_inv x) = e.left_inv x := by
  rfl

theorem simpleEquivToPathSimpleEquiv_right_inv_toEq {α : Type u} {β : Type v}
    (e : SimpleEquiv α β) (y : β) :
    Path.toEq ((simpleEquivToPathSimpleEquiv e).right_inv y) = e.right_inv y := by
  rfl

theorem recognizeLoopSpace_space (A : Type u) (a : A) :
    (recognizeLoopSpace A a).space = A := by
  rfl

theorem recognizeLoopSpace_base (A : Type u) (a : A) :
    (recognizeLoopSpace A a).base = a := by
  rfl

theorem recognizeLoopSpace_equiv_toFun_apply (A : Type u) (a : A)
    (p : LoopSpace A a) :
    (recognizeLoopSpace A a).equiv.toFun p = p := by
  rfl

theorem recognizeLoopSpace_equiv_invFun_apply (A : Type u) (a : A)
    (p : LoopSpace A a) :
    (recognizeLoopSpace A a).equiv.invFun p = p := by
  rfl

theorem recognizeLoopSpaceOfSimpleEquiv_space {L : Type u} {A : Type u} (a : A)
    (e : SimpleEquiv L (LoopSpace A a)) :
    (recognizeLoopSpaceOfSimpleEquiv a e).space = A := by
  rfl

theorem recognizeLoopSpaceOfSimpleEquiv_base {L : Type u} {A : Type u} (a : A)
    (e : SimpleEquiv L (LoopSpace A a)) :
    (recognizeLoopSpaceOfSimpleEquiv a e).base = a := by
  rfl

theorem recognizeLoopSpaceOfSimpleEquiv_left_inv_path {L : Type u} {A : Type u}
    (a : A) (e : SimpleEquiv L (LoopSpace A a)) (x : L) :
    (recognizeLoopSpaceOfSimpleEquiv a e).equiv.left_inv x = Path.stepChain (e.left_inv x) := by
  rfl

theorem recognizeLoopSpaceOfSimpleEquiv_left_inv_toEq {L : Type u} {A : Type u}
    (a : A) (e : SimpleEquiv L (LoopSpace A a)) (x : L) :
    Path.toEq ((recognizeLoopSpaceOfSimpleEquiv a e).equiv.left_inv x) = e.left_inv x := by
  rfl

/-! ## Which types are recognized

The equivalence is only one of types, without a condition on composition, and raw
loops can be repeated without limit.  So recognition says that a type is as large
as the loops of a point of some type; in particular it is infinite. -/

/-- The loop that repeats a trivial step `n` times. -/
noncomputable def repeatLoop {A : Type u} (a : A) (n : Nat) : LoopSpace A a :=
  Path.mk (List.replicate n ⟨a, a, rfl⟩) rfl

/-- Different numbers of repetitions give different loops. -/
theorem repeatLoop_injective {A : Type u} (a : A) :
    Function.Injective (repeatLoop a) := by
  intro m n h
  simpa [repeatLoop] using _root_.congrArg (fun p : LoopSpace A a => p.steps.length) h

/-- The loops of a point are the natural numbers. -/
noncomputable def loopSpaceUnitEquiv : PathSimpleEquiv Nat (LoopSpace Unit ()) where
  toFun := repeatLoop ()
  invFun p := p.steps.length
  left_inv n := Path.stepChain (by simp [repeatLoop])
  right_inv p := Path.stepChain (by
    obtain ⟨steps, proof⟩ := p
    have h : ∀ l : List (ComputationalPaths.Step Unit),
        List.replicate l.length ⟨(), (), rfl⟩ = l := by
      intro l
      induction l with
      | nil => rfl
      | cons s l ih =>
        rw [List.length_cons, List.replicate_succ, ih]
    show Path.mk _ _ = Path.mk _ _
    simp only [h])

/-- The natural numbers are recognized as the loops of a point. -/
noncomputable def natRecognition : LoopSpaceRecognition Nat :=
  recognizeLoopSpaceOfPathSimpleEquiv () loopSpaceUnitEquiv

/-- Under this recognition addition is composition of loops. -/
noncomputable def natRecognition_add (m n : Nat) :
    Path (natRecognition.equiv.toFun (m + n))
      (Path.trans (natRecognition.equiv.toFun m) (natRecognition.equiv.toFun n)) :=
  Path.stepChain (by
    show Path.mk (List.replicate (m + n) _) _ =
      Path.mk (List.replicate m _ ++ List.replicate n _) _
    simp only [List.replicate_add]
    rfl)

/-- A recognized type contains a copy of the natural numbers. -/
theorem recognition_infinite {L : Type u} (R : LoopSpaceRecognition L) :
    ∃ f : Nat → L, Function.Injective f := by
  refine ⟨fun n => R.equiv.invFun (repeatLoop R.base n), fun m n h => ?_⟩
  have h' := _root_.congrArg R.equiv.toFun h
  rw [(R.equiv.right_inv _).toEq, (R.equiv.right_inv _).toEq] at h'
  exact repeatLoop_injective R.base h'

/-- So a finite type, such as a finite group, is never recognized. -/
theorem not_recognition_of_finite (L : Type u) [Finite L] :
    ¬ Nonempty (LoopSpaceRecognition L) := by
  rintro ⟨R⟩
  obtain ⟨f, hf⟩ := recognition_infinite R
  exact not_injective_infinite_finite f hf

/-- No raw loop space is a point. -/
theorem not_recognition_unit : ¬ Nonempty (LoopSpaceRecognition PUnit.{u + 1}) :=
  not_recognition_of_finite _

/-- A group is never recognized with its product going to composition: the unit goes to a
loop without steps, and then the loop with one step has no inverse.  With `Nat` under
addition the recognition above does respect composition (`natRecognition_add`). -/
theorem not_recognition_group {L : Type u} [Group L] (R : LoopSpaceRecognition L)
    (hmul : ∀ x y : L,
      R.equiv.toFun (x * y) = Path.trans (R.equiv.toFun x) (R.equiv.toFun y)) : False := by
  have hone : (R.equiv.toFun 1).steps.length = 0 := by
    have h := _root_.congrArg (fun p : LoopSpace R.space R.base => p.steps.length) (hmul 1 1)
    simpa [Path.trans] using h
  have h := hmul (R.equiv.invFun (repeatLoop R.base 1))⁻¹ (R.equiv.invFun (repeatLoop R.base 1))
  rw [inv_mul_cancel, (R.equiv.right_inv _).toEq] at h
  have h' := _root_.congrArg (fun p : LoopSpace R.space R.base => p.steps.length) h
  simp [hone, Path.trans, repeatLoop] at h'

end LoopSpaceRecognition
end CompPath
end Path
end ComputationalPaths
