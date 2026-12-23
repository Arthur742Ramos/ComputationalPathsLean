/-
# Homotopical Algebra Interfaces

This module studies adjunctions between model categories of computational paths.
A path from `a` to `b` is an equality of `a` and `b` with a trace, so a functor
`F` is left adjoint to `G` only if `F a = b` holds exactly if `a = G b`. It
follows that the object maps are inverse to each other. A Quillen adjunction
between two such model categories therefore identifies their objects, and most
functions have no adjoint.

## Key Results

- `QuillenModelCategory`: alias for the model category structure.
- `Ho`: homotopy category of a model category.
- `HoFunctor`: functors between homotopy categories, with `HoFunctor.map_unique`:
  a map of objects extends in exactly one way.
- `objectEquiv`: the two functors of a Quillen adjunction are inverse on objects.
- `right_adjoint_unique`: the left functor determines the right one on objects.
- `not_adjoint_bool_unit`: there is no Quillen adjunction between two points and one.
- `doubling_not_left`: the function `n ↦ 2 n` is not the left functor of any.
- `derivedAdjunction`: the adjunction of the homotopy categories.
- `QuillenEquivalence`, `quillenEquivalenceOfPathModels`: Quillen equivalences.

## References

- Quillen, *Homotopical Algebra*
- Hovey, *Model Categories*
- Hirschhorn, *Model Categories and Their Localizations*
-/

import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.ModelCategory
import ComputationalPaths.Path.Homotopy.QuillenAdjunction
import ComputationalPaths.Path.Homotopy.LocalizationCategory
import ComputationalPaths.Path.TypeTheory.QuotientPathInduction
import Mathlib.Logic.Equiv.Defs

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace HomotopicalAlgebra

universe u v

open Homotopy.QuillenAdjunction
open Homotopy.LocalizationCategory

/-! ## Model categories -/

/-- A Quillen model category on computational paths. -/
abbrev QuillenModelCategory (A : Type u) : Type u :=
  ModelCategory A

/-- The homotopy category Ho(C) of a model category, via path localization. -/
noncomputable abbrev Ho {A : Type u} (_M : ModelCategory A) : StrictCategory A :=
  homotopyCategory A

/-! ## Homotopy-category functors -/

/-- A functor between homotopy categories with a fixed object map. -/
structure HoFunctor (A : Type u) (B : Type v) (F : A → B) where
  /-- Action on localized paths. -/
  map : {a b : A} → PathRwQuot A a b → PathRwQuot B (F a) (F b)
  /-- Preservation of identities. -/
  map_id : ∀ a,
    Path (map (PathRwQuot.refl (A := A) a))
      (PathRwQuot.refl (A := B) (F a))
  /-- Preservation of composition. -/
  map_comp : ∀ {a b c : A} (p : PathRwQuot A a b) (q : PathRwQuot A b c),
    Path (map (PathRwQuot.trans p q))
      (PathRwQuot.trans (map p) (map q))

namespace HoFunctor

/-- Identity functor on a homotopy category. -/
noncomputable def id (A : Type u) : HoFunctor A A (fun x => x) where
  map := fun p => p
  map_id := fun _ => Path.refl _
  map_comp := fun _ _ => Path.refl _

/-- Every map of objects is the object map of a functor.  The laws hold because there is at most
one morphism between two objects. -/
noncomputable def ofMap {A : Type u} {B : Type v} (F : A → B) : HoFunctor A B F where
  map := fun p => Quot.mk _ (Path.stepChain (_root_.congrArg F p.toEq))
  map_id := fun _ => Path.stepChain (Subsingleton.elim _ _)
  map_comp := fun _ _ => Path.stepChain (Subsingleton.elim _ _)

/-- Its action on morphisms is the only one.  So a derived functor is determined by its object
map here, and there is no difference between left and right derived functors. -/
theorem map_unique {A : Type u} {B : Type v} {F : A → B} (G H : HoFunctor A B F) {a b : A}
    (p : PathRwQuot A a b) : G.map p = H.map p :=
  Subsingleton.elim _ _

end HoFunctor

/-! ## Adjunctions identify the objects -/

section Adjunctions

variable {A : Type u} {B : Type v} {M : ModelCategory A} {N : ModelCategory B}

/-- The objects `F a` and `b` are equal exactly if `a` and `G b` are. -/
theorem adjoint_iff (X : QuillenAdjunction M N) (a : A) (b : B) :
    X.left.obj a = b ↔ a = X.right.obj b :=
  ⟨fun h => ((X.adj.homEquiv a b).toFun (Path.stepChain h)).toEq,
    fun h => ((X.adj.homEquiv a b).invFun (Path.stepChain h)).toEq⟩

/-- The object maps of a Quillen adjunction are inverse to each other. -/
noncomputable def objectEquiv (X : QuillenAdjunction M N) : A ≃ B where
  toFun := X.left.obj
  invFun := X.right.obj
  left_inv := fun a => (X.adj.unit a).toEq.symm
  right_inv := fun b => (X.adj.counit b).toEq

/-- Two adjunctions with the same left functor on objects have the same right functor on
objects. -/
noncomputable def right_adjoint_unique (X Y : QuillenAdjunction M N)
    (h : ∀ a, X.left.obj a = Y.left.obj a) (b : B) : Path (X.right.obj b) (Y.right.obj b) :=
  Path.stepChain ((adjoint_iff Y _ b).1 ((h _).symm.trans ((adjoint_iff X _ b).2 rfl)))

/-- There is no Quillen adjunction between model categories with two objects and with one. -/
theorem not_adjoint_bool_unit (M : ModelCategory Bool) (N : ModelCategory Unit) :
    IsEmpty (QuillenAdjunction M N) :=
  ⟨fun X => absurd ((objectEquiv X).injective (Subsingleton.elim _ _) : false = true)
    (by decide)⟩

/-- The function `n ↦ 2 n` is not the left functor of a Quillen adjunction, because 1 is not one
of its values. -/
theorem doubling_not_left (M N : ModelCategory Nat) (X : QuillenAdjunction M N) :
    ¬ ∀ n, X.left.obj n = 2 * n := by
  intro h
  have h1 := (adjoint_iff X _ 1).2 rfl
  rw [h] at h1
  omega

/-- The adjunction of the homotopy categories: the morphisms from `F a` to `b` correspond to
those from `a` to `G b`. -/
noncomputable def derivedAdjunction (X : QuillenAdjunction M N) (a : A) (b : B) :
    PathRwQuot B (X.left.obj a) b ≃ PathRwQuot A a (X.right.obj b) where
  toFun := fun p => Quot.mk _ (Path.stepChain ((adjoint_iff X a b).1 p.toEq))
  invFun := fun p => Quot.mk _ (Path.stepChain ((adjoint_iff X a b).2 p.toEq))
  left_inv := fun _ => Subsingleton.elim _ _
  right_inv := fun _ => Subsingleton.elim _ _

end Adjunctions

/-! ## Quillen equivalences -/

/-- A Quillen equivalence between model categories: a path from `F a` to `b` is a weak
equivalence exactly if the corresponding path from `a` to `G b` is.  There is no condition that
`a` is cofibrant and `b` fibrant, because these model categories need no initial and terminal
object. -/
structure QuillenEquivalence {A : Type u} {B : Type v}
    (M : ModelCategory A) (N : ModelCategory B) where
  /-- Underlying Quillen adjunction. -/
  adjunction : QuillenAdjunction M N
  /-- Weak equivalences correspond to each other. -/
  weq_iff : ∀ {a : A} {b : B} (p : Path (adjunction.left.obj a) b),
    N.weq p ↔ M.weq ((adjunction.adj.homEquiv a b).toFun p)

/-- Identity Quillen equivalence. -/
noncomputable def identityQuillenEquivalence {A : Type u} (M : ModelCategory A) :
    QuillenEquivalence M M where
  adjunction := identityQuillenAdjunction (M := M)
  weq_iff := fun _ => Iff.rfl

/-- In the path model structure all paths are weak equivalences, so every Quillen adjunction is
a Quillen equivalence. -/
noncomputable def quillenEquivalenceOfPathModels {A : Type u} {B : Type v}
    (X : QuillenAdjunction (pathModelCategory A) (pathModelCategory B)) :
    QuillenEquivalence (pathModelCategory A) (pathModelCategory B) where
  adjunction := X
  weq_iff := fun p => ⟨fun _ => path_is_weak_equivalence A _, fun _ => path_is_weak_equivalence B p⟩

end HomotopicalAlgebra
end Algebra
end Path
end ComputationalPaths
