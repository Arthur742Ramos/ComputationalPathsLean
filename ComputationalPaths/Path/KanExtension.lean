/-
# Kan Extensions for Path Functors

This module defines left and right Kan extensions for path functors over the
path category of computational paths. We record precomposition along a
path-category functor, the Kan extension data with universal property packaged
as `SimpleEquiv`, and simple pointwise formulas for left and right Kan extensions.

## Key Results

- `PathFunctor.precompose`: precomposition of a path functor.
- `PathCategoryFunctor`: functors between path categories.
- `LeftKanExtension`, `RightKanExtension`: Kan extension data and universal property.
- `pointwiseLeftKan`, `pointwiseRightKan`: pointwise Kan extensions via sigma/pi formulas.

## References

- Mac Lane, *Categories for the Working Mathematician*
- Riehl, *Category Theory in Context*
-/

import ComputationalPaths.Path.YonedaLemma
import ComputationalPaths.Path.Basic

namespace ComputationalPaths
namespace Path

universe u v

/-! ## Precomposition of path functors -/

section PathCategoryFunctor

variable {A B : Type u}

/-- Functors between path categories (object maps with path action). -/
structure PathCategoryFunctor (A : Type u) (B : Type u) where
  /-- Action on objects. -/
  obj : A → B
  /-- Action on paths. -/
  map : {a b : A} → Path a b → Path (obj a) (obj b)
  /-- Preservation of reflexive paths. -/
  map_id : ∀ a, map (Path.refl a) = Path.refl (obj a)
  /-- Preservation of path composition. -/
  map_comp :
    ∀ {a b c : A} (p : Path a b) (q : Path b c),
      map (Path.trans p q) = Path.trans (map p) (map q)

end PathCategoryFunctor

namespace PathFunctor

variable {A B : Type u}

/-- Precompose a path functor along a path-category functor. -/
noncomputable def precompose (F : PathCategoryFunctor A B)
    (G : PathFunctor.{u, v} (A := B)) : PathFunctor.{u, v} (A := A) where
  obj := fun a => G.obj (F.obj a)
  map := fun {a b} p x => G.map (F.map p) x
  map_id := by
    intro a x
    apply Path.stepChain
    calc
      G.map (F.map (Path.refl a)) x =
          G.map (Path.refl (F.obj a)) x := by
            rw [F.map_id]
      _ = x := (G.map_id (F.obj a) x).toEq
  map_comp := by
    intro a b c p q x
    apply Path.stepChain
    calc
      G.map (F.map (Path.trans p q)) x =
          G.map (Path.trans (F.map p) (F.map q)) x := by
            rw [F.map_comp]
      _ = G.map (F.map q) (G.map (F.map p) x) :=
        (G.map_comp (p := F.map p) (q := F.map q) (x := x)).toEq

end PathFunctor

/-! ## Kan extension data -/

section KanExtensions

variable {A B : Type u}

/-- Data for a left Kan extension of a path functor. -/
structure LeftKanExtension (F : PathCategoryFunctor A B)
    (G : PathFunctor.{u, v} (A := A)) where
  /-- The left Kan extension functor. -/
  lan : PathFunctor.{u, v} (A := B)
  /-- The unit natural transformation. -/
  unit : PathNatTrans G (PathFunctor.precompose F lan)
  /-- Universal property as an equivalence of natural transformation spaces. -/
  universal :
    ∀ (M : PathFunctor.{u, v} (A := B)),
      SimpleEquiv (PathNatTrans lan M)
        (PathNatTrans G (PathFunctor.precompose F M))

/-- Data for a right Kan extension of a path functor. -/
structure RightKanExtension (F : PathCategoryFunctor A B)
    (G : PathFunctor.{u, v} (A := A)) where
  /-- The right Kan extension functor. -/
  ran : PathFunctor.{u, v} (A := B)
  /-- The counit natural transformation. -/
  counit : PathNatTrans (PathFunctor.precompose F ran) G
  /-- Universal property as an equivalence of natural transformation spaces. -/
  universal :
    ∀ (M : PathFunctor.{u, v} (A := B)),
      SimpleEquiv (PathNatTrans M ran)
        (PathNatTrans (PathFunctor.precompose F M) G)

end KanExtensions

/-! ## Pointwise Kan extensions -/

section Pointwise

variable {A B : Type u}

/-- Pointwise object for the left Kan extension. -/
noncomputable def pointwiseLeftKanObj (F : PathCategoryFunctor A B)
    (G : PathFunctor.{u, v} (A := A)) (b : B) : Type (max u v) :=
  Sigma fun a : A =>
    Sigma fun _ : Path (F.obj a) b =>
      G.obj a

/-- Action on morphisms for the pointwise left Kan extension. -/
noncomputable def pointwiseLeftKanMap (F : PathCategoryFunctor A B)
    (G : PathFunctor.{u, v} (A := A)) {b b' : B} (q : Path b b') :
    pointwiseLeftKanObj F G b → pointwiseLeftKanObj F G b'
  | ⟨a, ⟨p, x⟩⟩ => ⟨a, ⟨Path.trans p q, x⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise left Kan extension as a path functor. -/
noncomputable def pointwiseLeftKan (F : PathCategoryFunctor A B)
    (G : PathFunctor.{u, v} (A := A)) : PathFunctor.{u, max u v} (A := B) where
  obj := pointwiseLeftKanObj F G
  map := fun {b b'} q x =>
    pointwiseLeftKanMap (F := F) (G := G) (b := b) (b' := b') q x
  map_id := by
    intro b x
    apply Path.stepChain
    cases x with
    | mk a px =>
      cases px with
      | mk p y =>
        simp [pointwiseLeftKanMap]
  map_comp := by
    intro b c d q r x
    apply Path.stepChain
    cases x with
    | mk a px =>
      cases px with
      | mk p y =>
        simp [pointwiseLeftKanMap]

/-- Pointwise object for the right Kan extension. -/
noncomputable def pointwiseRightKanObj (F : PathCategoryFunctor A B)
    (G : PathFunctor.{u, v} (A := A)) (b : B) : Type (max u v) :=
  ∀ a : A, Path b (F.obj a) → G.obj a

/-- Action on morphisms for the pointwise right Kan extension. -/
noncomputable def pointwiseRightKanMap (F : PathCategoryFunctor A B)
    (G : PathFunctor.{u, v} (A := A)) {b b' : B} (q : Path b b') :
    pointwiseRightKanObj F G b → pointwiseRightKanObj F G b'
  | h => fun a p => h a (Path.trans q p)

/-- Pointwise right Kan extension as a path functor. -/
noncomputable def pointwiseRightKan (F : PathCategoryFunctor A B)
    (G : PathFunctor.{u, v} (A := A)) : PathFunctor.{u, max u v} (A := B) where
  obj := pointwiseRightKanObj F G
  map := fun {b b'} q h =>
    pointwiseRightKanMap (F := F) (G := G) (b := b) (b' := b') q h
  map_id := by
    intro b h
    apply Path.stepChain
    funext a p
    simp [pointwiseRightKanMap]
  map_comp := by
    intro b c d q r h
    apply Path.stepChain
    funext a p
    simp [pointwiseRightKanMap]

end Pointwise

/-! ## Basic theorem statements -/

section BasicTheorems

variable {A B : Type u}













end BasicTheorems

/-! ## Summary -/

/-!
We defined precomposition for path functors, packaged left and right Kan
extension data with a universal property encoded as `SimpleEquiv`, and provided
simple pointwise formulas for left and right Kan extensions.
-/

end Path
end ComputationalPaths
