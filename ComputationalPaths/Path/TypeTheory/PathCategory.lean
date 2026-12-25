/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Path categories and their function spaces

Path categories, due to van den Berg and Moerdijk, are categories with fibrations and weak
equivalences in which each object has a path object.  They are models of identity types whose
computation rule is only a path.  This file states the definitions of

* M. den Besten, *On homotopy exponentials in path categories*, arXiv:2010.14313,

that `WeakExponential.lean` uses: path categories (Definition 2.1 there, `PathCategory`), homotopic
maps (Definition 2.6, `Homotopic`), fiberwise homotopic maps (Definition 2.10, `FibHomotopic`), and
the weak, ordinary and strong homotopy exponentials (Definition 4.4).

Den Besten states Definition 4.4 with groupoids of maps: the arrows from `f` to `g` are the
homotopies, up to homotopy over the end points.  Evaluation is a functor between two such groupoids.
It is essentially surjective for a weak exponential (`IsWeakExponential`), also essentially
injective for an ordinary one (`IsExponential`), and essentially surjective and full for a strong
one (`IsStrongExponential`).  Here these conditions are written out for maps and homotopies.

The groupoids depend on a choice of path objects, and the action of a map on homotopies depends on a
choice of a filler (`PathMap`), both only up to equivalence.  `IsStrongExponential` asks for *some*
choice with the property.  So a map that is not strong here is not strong for any choice.
-/

namespace ComputationalPaths.PathCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- A factorization of the diagonal of `X` by a weak equivalence followed by a fibration, for given
classes of weak equivalences and fibrations. -/
structure PathObjectFor (W F : MorphismProperty C) (X : C) where
  /-- The object of paths. -/
  obj : C
  /-- The trivial path. -/
  r : X ⟶ obj
  /-- The start of a path. -/
  s : obj ⟶ X
  /-- The end of a path. -/
  t : obj ⟶ X
  r_s : r ≫ s = 𝟙 X
  r_t : r ≫ t = 𝟙 X
  weq : W r
  fib : F (lift s t)

variable (C) in
/-- **Path categories**: Definition 2.1 of den Besten, arXiv:2010.14313. -/
class PathCategory where
  /-- The fibrations. -/
  Fib : MorphismProperty C
  /-- The weak equivalences. -/
  Weq : MorphismProperty C
  /-- Fibrations are closed under composition. -/
  fib_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Fib f → Fib g → Fib (f ≫ g)
  /-- The pullback of a fibration along any map exists. -/
  exists_pullback {X Y Z : C} (f : X ⟶ Z) (p : Y ⟶ Z) :
    Fib p → ∃ (P : C) (a : P ⟶ X) (b : P ⟶ Y), IsPullback a b f p
  /-- The pullback of a fibration is a fibration. -/
  fib_pullback {P X Y Z : C} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {p : Y ⟶ Z} :
    IsPullback a b f p → Fib p → Fib a
  /-- The pullback of an acyclic fibration is an acyclic fibration. -/
  acyclic_pullback {P X Y Z : C} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {p : Y ⟶ Z} :
    IsPullback a b f p → Fib p → Weq p → Weq a
  /-- Weak equivalences satisfy 2-out-of-6. -/
  two_of_six {X Y Z T : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) :
    Weq (f ≫ g) → Weq (g ≫ h) → Weq f ∧ Weq g ∧ Weq h ∧ Weq (f ≫ g ≫ h)
  /-- Isomorphisms are acyclic fibrations. -/
  iso {X Y : C} (f : X ⟶ Y) : IsIso f → Fib f ∧ Weq f
  /-- Every acyclic fibration has a section. -/
  exists_section {X Y : C} (f : X ⟶ Y) : Fib f → Weq f → ∃ σ : Y ⟶ X, σ ≫ f = 𝟙 Y
  /-- The map to the terminal object is a fibration. -/
  fib_terminal (X : C) : Fib (toUnit X)
  /-- Every object has a path object. -/
  exists_path (X : C) : Nonempty (PathObjectFor Weq Fib X)

variable [PathCategory C]

/-- The path objects of `X`. -/
abbrev PathObject (X : C) := PathObjectFor (PathCategory.Weq (C := C)) PathCategory.Fib X

/-- Two maps are homotopic if some path object of `Y` has a map to it with these ends. -/
def Homotopic {X Y : C} (f g : X ⟶ Y) : Prop :=
  ∃ (P : PathObject Y) (H : X ⟶ P.obj), H ≫ P.s = f ∧ H ≫ P.t = g

/-- A path object of `Y` over `I`: a factorization of the diagonal of `Y` in the product over
`I`. -/
structure FibPathObject {Y I : C} (p : Y ⟶ I) where
  /-- The object of paths over `I`. -/
  obj : C
  /-- The trivial path. -/
  r : Y ⟶ obj
  /-- The start of a path. -/
  s : obj ⟶ Y
  /-- The end of a path. -/
  t : obj ⟶ Y
  r_s : r ≫ s = 𝟙 Y
  r_t : r ≫ t = 𝟙 Y
  over : s ≫ p = t ≫ p
  weq : PathCategory.Weq r
  fib {Q : C} (a b : Q ⟶ Y) (h : IsPullback a b p p) : PathCategory.Fib (h.lift s t over)

/-- Two maps with the same composite to `I` are homotopic over `I` if some path object over `I` has
a map to it with these ends. -/
def FibHomotopic {X Y I : C} (p : Y ⟶ I) (f g : X ⟶ Y) : Prop :=
  ∃ (P : FibPathObject p) (H : X ⟶ P.obj), H ≫ P.s = f ∧ H ≫ P.t = g

/-- The action of a map `ε` of two arguments on paths: a filler of the square with the trivial paths
and the end points. -/
structure PathMap {E X Y : C} (ε : E ⊗ X ⟶ Y) (P : PathObject E) (Q : PathObject X)
    (O : PathObject Y) where
  /-- The map on paths. -/
  map : P.obj ⊗ Q.obj ⟶ O.obj
  map_s : map ≫ O.s = (P.s ⊗ₘ Q.s) ≫ ε
  map_t : map ≫ O.t = (P.t ⊗ₘ Q.t) ≫ ε
  map_r : FibHomotopic (lift O.s O.t) ((P.r ⊗ₘ Q.r) ≫ map) (ε ≫ O.r)

/-- `ε : E × X ⟶ Y` is a *weak homotopy exponential*: for every `T`, each map `T × X ⟶ Y` is
homotopic to the evaluation of a map `T ⟶ E`. -/
def IsWeakExponential {E X Y : C} (ε : E ⊗ X ⟶ Y) : Prop :=
  ∀ (T : C) (h : T ⊗ X ⟶ Y), ∃ f : T ⟶ E, Homotopic ((f ▷ X) ≫ ε) h

/-- `ε : E × X ⟶ Y` is an (ordinary) *homotopy exponential*: it is a weak one, and for every `T`,
two maps `T ⟶ E` with homotopic evaluations are homotopic. -/
def IsExponential {E X Y : C} (ε : E ⊗ X ⟶ Y) : Prop :=
  IsWeakExponential ε ∧ ∀ (T : C) (f g : T ⟶ E),
    Homotopic ((f ▷ X) ≫ ε) ((g ▷ X) ≫ ε) → Homotopic f g

/-- `ε : E × X ⟶ Y` is a *strong homotopy exponential*: it is a weak one, and for every `T`, each
homotopy between the evaluations of two maps `f` and `g` is the evaluation of a homotopy between `f`
and `g`, up to a homotopy over the end points. -/
def IsStrongExponential {E X Y : C} (ε : E ⊗ X ⟶ Y) : Prop :=
  IsWeakExponential ε ∧ ∃ (P : PathObject E) (Q : PathObject X) (O : PathObject Y)
    (M : PathMap ε P Q O), ∀ (T : C) (f g : T ⟶ E) (H : T ⊗ X ⟶ O.obj),
      H ≫ O.s = (f ▷ X) ≫ ε → H ≫ O.t = (g ▷ X) ≫ ε →
      ∃ K : T ⟶ P.obj, K ≫ P.s = f ∧ K ≫ P.t = g ∧
        FibHomotopic (lift O.s O.t) ((K ⊗ₘ Q.r) ≫ M.map) H

end ComputationalPaths.PathCategories
