/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Logic.Function.Basic

/-!
# Subobject classifiers

A subobject classifier is an object `Ω` with a point "true", such that each monomorphism is
the pullback of "true" along exactly one map to `Ω`. The laws of the category and the
classifying squares are carried by `Path` witnesses.

## Key Results

- `Classifies`: a square is a pullback of "true"
- `Classifies.isMono`: only monomorphisms are pullbacks of "true"
- `bool_not_classified`: the function from `Bool` to the type with one element isn't a pullback of
  "true", although there is a commuting square with lifts
- `types` and `propClassifier`: in the category of types, `Prop` is a subobject classifier
- `mono_iff_injective`: the monomorphisms between types are the injective functions
- `commuting_square_not_enough`: if the squares only had to commute, `Ω` would have at most one
  element

## References

- Mac Lane and Moerdijk, "Sheaves in Geometry and Logic", Chapter I
-/

namespace ComputationalPaths
namespace Topos
namespace SubobjectClassifierPaths

open Path

universe u v

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- A category whose structural laws are given by computational paths. -/
structure ToposCategory where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  id_left : ∀ {X Y : Obj} (f : Hom X Y), Path (comp (id X) f) f
  id_right : ∀ {X Y : Obj} (f : Hom X Y), Path (comp f (id Y)) f
  assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    Path (comp (comp f g) h) (comp f (comp g h))

/-- Terminal object with uniqueness represented by computational paths. -/
structure TerminalObject (C : ToposCategory) where
  one : C.Obj
  toOne : (X : C.Obj) → C.Hom X one
  uniq : ∀ {X : C.Obj} (f g : C.Hom X one), Path f g

/-- A monomorphism can be cancelled on the right of a composite. -/
def IsMono (C : ToposCategory.{u, v}) {A B : C.Obj} (m : C.Hom A B) : Prop :=
  ∀ {Z : C.Obj} (g h : C.Hom Z A), C.comp g m = C.comp h m → g = h

/-- The square of `m` and `χ` is a pullback of `truth`: it commutes, and a map `g` for which
`g` followed by `χ` is "true" factors through `m` in exactly one way. -/
structure Classifies {C : ToposCategory.{u, v}} (T : TerminalObject C) {Omega A B : C.Obj}
    (truth : C.Hom T.one Omega) (m : C.Hom A B) (χ : C.Hom B Omega) where
  square : Path (C.comp m χ) (C.comp (T.toOne A) truth)
  lift : {Z : C.Obj} → (g : C.Hom Z B) → Path (C.comp g χ) (C.comp (T.toOne Z) truth) → C.Hom Z A
  liftPath : ∀ {Z : C.Obj} (g : C.Hom Z B) (h : Path (C.comp g χ) (C.comp (T.toOne Z) truth)),
    Path (C.comp (lift g h) m) g
  liftUnique : ∀ {Z : C.Obj} (g : C.Hom Z B) (h : Path (C.comp g χ) (C.comp (T.toOne Z) truth))
    (k : C.Hom Z A), Path (C.comp k m) g → Path k (lift g h)

/-- A pullback of "true" is a monomorphism, because "true" is one. -/
theorem Classifies.isMono {C : ToposCategory.{u, v}} {T : TerminalObject C} {Omega A B : C.Obj}
    {truth : C.Hom T.one Omega} {m : C.Hom A B} {χ : C.Hom B Omega}
    (c : Classifies T truth m χ) : IsMono C m := by
  intro Z g k e
  have h : Path (C.comp (C.comp g m) χ) (C.comp (T.toOne Z) truth) := Path.stepChain (by
    rw [(C.assoc g m χ).toEq, c.square.toEq, ← (C.assoc g (T.toOne A) truth).toEq,
      (T.uniq (C.comp g (T.toOne A)) (T.toOne Z)).toEq])
  exact (c.liftUnique _ h g (Path.refl _)).toEq.trans
    (c.liftUnique _ h k (Path.stepChain e.symm)).toEq.symm

/-- Subobject classifier data with explicit classifying squares. -/
structure SubobjectClassifier (C : ToposCategory.{u, v}) (T : TerminalObject C) where
  Omega : C.Obj
  truth : C.Hom T.one Omega
  classify : {A B : C.Obj} → (m : C.Hom A B) → IsMono C m → C.Hom B Omega
  classifies : ∀ {A B : C.Obj} (m : C.Hom A B) (hm : IsMono C m),
    Classifies T truth m (classify m hm)
  classify_unique :
    ∀ {A B : C.Obj} (m : C.Hom A B) (hm : IsMono C m) (χ : C.Hom B Omega),
      Classifies T truth m χ → Path χ (classify m hm)

namespace SubobjectClassifier

variable {C : ToposCategory} {T : TerminalObject C} (sc : SubobjectClassifier C T)

/-- The classifying square of a monomorphism. -/
abbrev classifyingPath {A B : C.Obj} (m : C.Hom A B) (hm : IsMono C m) :
    Path (C.comp m (sc.classify m hm)) (C.comp (T.toOne A) sc.truth) :=
  (sc.classifies m hm).square

/-- Left-unit insertion on a classifying path is rewrite-equivalent. -/
noncomputable def classifyingPath_unit_left {A B : C.Obj} (m : C.Hom A B) (hm : IsMono C m) :
    RwEq
      (Path.trans
        (Path.refl (C.comp m (sc.classify m hm)))
        (sc.classifyingPath m hm))
      (sc.classifyingPath m hm) :=
  rweq_cmpA_refl_left (sc.classifyingPath m hm)

/-- Right-unit insertion on a classifying path is rewrite-equivalent. -/
noncomputable def classifyingPath_unit_right {A B : C.Obj} (m : C.Hom A B) (hm : IsMono C m) :
    RwEq
      (Path.trans
        (sc.classifyingPath m hm)
        (Path.refl (C.comp (T.toOne A) sc.truth)))
      (sc.classifyingPath m hm) :=
  rweq_cmpA_refl_right (sc.classifyingPath m hm)

/-- A classifying path composed with its inverse contracts to reflexivity. -/
noncomputable def classifyingPath_cancel {A B : C.Obj} (m : C.Hom A B) (hm : IsMono C m) :
    RwEq
      (Path.trans (sc.classifyingPath m hm) (Path.symm (sc.classifyingPath m hm)))
      (Path.refl (C.comp m (sc.classify m hm))) :=
  rweq_cmpA_inv_right (sc.classifyingPath m hm)

/-- Uniqueness of classifying maps is itself coherent under inverse cancellation. -/
noncomputable def classify_uniqueness_coherent {A B : C.Obj}
    (m : C.Hom A B) (hm : IsMono C m) (χ : C.Hom B sc.Omega)
    (hχ : Classifies T sc.truth m χ) :
    RwEq
      (Path.trans
        (sc.classify_unique m hm χ hχ)
        (Path.symm (sc.classify_unique m hm χ hχ)))
      (Path.refl χ) :=
  rweq_cmpA_inv_right (sc.classify_unique m hm χ hχ)

end SubobjectClassifier

/-! ## The category of types -/

/-- Types and functions. -/
noncomputable def types : ToposCategory.{1, 0} where
  Obj := Type
  Hom := fun X Y => X → Y
  id := fun _ x => x
  comp := fun f g x => g (f x)
  id_left := fun f => Path.refl f
  id_right := fun f => Path.refl f
  assoc := fun f g h => Path.refl fun x => h (g (f x))

/-- The type with one element is terminal. -/
noncomputable def unitTerminal : TerminalObject types where
  one := Unit
  toOne := fun _ _ => ()
  uniq := fun _ _ => Path.stepChain (funext fun _ => rfl)

/-- The monomorphisms between types are the injective functions. -/
theorem mono_iff_injective {A B : Type} (m : A → B) :
    IsMono types (A := A) (B := B) m ↔ Function.Injective m := by
  constructor
  · intro h a a' e
    exact congrFun (h (Z := Unit) (fun _ => a) (fun _ => a') (funext fun _ => e)) ()
  · intro h Z g k e
    exact funext fun z => h (congrFun e z)

/-- In the category of types `Prop` classifies the injective functions. A function `m` is
classified by the predicate of being a value of `m`. -/
noncomputable def propClassifier : SubobjectClassifier types unitTerminal where
  Omega := Prop
  truth := fun _ => True
  classify := fun {A B : Type} (m : A → B) _ (b : B) => ∃ a, m a = b
  classifies := fun {A B : Type} (m : A → B) hm =>
    { square := Path.stepChain (funext fun a => eq_true ⟨a, rfl⟩)
      lift := fun g h z => Classical.choose (of_eq_true (congrFun h.toEq z))
      liftPath := fun g h => Path.stepChain (funext fun z =>
        Classical.choose_spec (of_eq_true (congrFun h.toEq z)))
      liftUnique := fun g h k e => Path.stepChain (funext fun z =>
        (mono_iff_injective m).1 hm ((congrFun e.toEq z).trans
          (Classical.choose_spec (of_eq_true (congrFun h.toEq z))).symm)) }
  classify_unique := fun {A B : Type} (m : A → B) _ (χ : B → Prop) h =>
    Path.stepChain (funext fun b => propext ⟨fun hb =>
      ⟨h.lift (Z := Unit) (fun _ => b) (Path.stepChain (funext fun _ => eq_true hb)) (),
        congrFun (h.liftPath (Z := Unit) (fun _ => b) _).toEq ()⟩, fun ⟨a, ha⟩ => by
      rw [← ha]
      exact of_eq_true (congrFun h.square.toEq a)⟩)

/-- No predicate classifies the function from `Bool` to the type with one element. With the
constant predicate "true" the square commutes and each map has a lift, but the lifts aren't
unique. -/
theorem bool_not_classified (χ : Unit → Prop) :
    ¬ Nonempty (Classifies (C := types) (A := Bool) (B := Unit) unitTerminal propClassifier.truth
      (fun _ => ()) χ) :=
  fun ⟨c⟩ => absurd ((mono_iff_injective (A := Bool) (B := Unit) fun _ => ()).1 c.isMono
    (a₁ := true) (a₂ := false) rfl) (by decide)

/-- Suppose that for each function `m` there is only one `χ` such that `χ` is "true" on the
values of `m`. Then `Ω` has at most one element. So the condition that the square is a pullback
can't be left out. -/
theorem commuting_square_not_enough (Omega : Type) (truth : Omega)
    (h : ∀ {A B : Type} (m : A → B) (χ χ' : B → Omega), (∀ a, χ (m a) = truth) →
      (∀ a, χ' (m a) = truth) → χ = χ') (x y : Omega) : x = y :=
  congrFun (h (Empty.elim : Empty → Unit) (fun _ => x) (fun _ => y) (fun a => a.elim)
    fun a => a.elim) ()

end SubobjectClassifierPaths
end Topos
end ComputationalPaths
