/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.YonedaLemma
import ComputationalPaths.Path.Basic

/-!
# Kan Extensions for Path Functors

This module defines left and right Kan extensions for path functors over the
path category of computational paths. We record precomposition along a
path-category functor, the Kan extension data with universal property packaged
as `SimpleEquiv`, and the pointwise formulas on raw paths, with the universal
property that they have.

## Key Results

- `PathFunctor.precompose`: precomposition of a path functor.
- `PathCategoryFunctor`: functors between path categories.
- `LeftKanExtension`, `RightKanExtension`: Kan extension data and universal property.
- `pointwiseLeftKan`, `pointwiseRightKan`: the pointwise sigma and pi formulas.
- `pointwiseLeftKanEquiv`, `pointwiseRightKanEquiv`: the universal property of the formulas.

## References

- Mac Lane, *Categories for the Working Mathematician*
- Riehl, *Category Theory in Context*
-/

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
  /-- The bijection is composition with the unit. -/
  universal_apply :
    ∀ (M : PathFunctor.{u, v} (A := B)) (η : PathNatTrans lan M) (a : A) (x : G.obj a),
      Path (((universal M).toFun η).app a x) (η.app (F.obj a) (unit.app a x))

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
  /-- The bijection is composition with the counit. -/
  universal_apply :
    ∀ (M : PathFunctor.{u, v} (A := B)) (η : PathNatTrans M ran) (a : A)
      (x : M.obj (F.obj a)),
      Path (((universal M).toFun η).app a x) (counit.app a (η.app (F.obj a) x))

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

-- The proof needs definitions unfolded while types are matched, which this setting allows.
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

/-! ### What the pointwise formulas compute

The pointwise formulas use raw paths and are not divided by the action of `G`.
They have the universal property for families of functions, without a naturality
condition.  So they are the Kan extensions along `F` restricted to the points of
`A`, and not the ones along `F`: see `pointwiseLeftKan_not_extension` in
`Category/KanExtension`. -/

/-- A transformation out of the pointwise left formula is a family of functions
`G a → M (F a)`. -/
noncomputable def pointwiseLeftKanEquiv (F : PathCategoryFunctor A B)
    (G : PathFunctor.{u, v} (A := A)) (M : PathFunctor.{u, max u v} (A := B)) :
    SimpleEquiv (PathNatTrans (pointwiseLeftKan F G) M)
      (∀ a, G.obj a → M.obj (F.obj a)) where
  toFun η a x := η.app (F.obj a) ⟨a, ⟨Path.refl (F.obj a), x⟩⟩
  invFun f :=
    { app := fun _ z => M.map z.2.1 (f z.1 z.2.2)
      naturality := by
        rintro b c q ⟨a, p, x⟩
        exact (M.map_comp p q (f a x)).toEq.symm }
  left_inv η := by
    apply PathNatTrans.ext
    intro b
    funext z
    obtain ⟨a, p, x⟩ := z
    have h := η.naturality p ⟨a, ⟨Path.refl (F.obj a), x⟩⟩
    refine h.trans ?_
    show η.app b ⟨a, ⟨Path.trans (Path.refl (F.obj a)) p, x⟩⟩ = _
    rw [Path.trans_refl_left]
  right_inv f := by
    funext a x
    exact (M.map_id (F.obj a) (f a x)).toEq

/-- A transformation into the pointwise right formula is a family of functions
`M (F a) → G a`. -/
noncomputable def pointwiseRightKanEquiv (F : PathCategoryFunctor A B)
    (G : PathFunctor.{u, v} (A := A)) (M : PathFunctor.{u, max u v} (A := B)) :
    SimpleEquiv (PathNatTrans M (pointwiseRightKan F G))
      (∀ a, M.obj (F.obj a) → G.obj a) where
  toFun η a m := η.app (F.obj a) m a (Path.refl (F.obj a))
  invFun f :=
    { app := fun _ m a p => f a (M.map p m)
      naturality := by
        intro b c q m
        funext a p
        exact _root_.congrArg (f a) (M.map_comp q p m).toEq }
  left_inv η := by
    apply PathNatTrans.ext
    intro b
    funext m a p
    have h := congrFun (congrFun (η.naturality p m) a) (Path.refl (F.obj a))
    refine h.symm.trans ?_
    show η.app b m a (Path.trans p (Path.refl (F.obj a))) = _
    rw [Path.trans_refl_right]
  right_inv f := by
    funext a m
    exact _root_.congrArg (f a) (M.map_id (F.obj a) m).toEq

end Pointwise

end Path
end ComputationalPaths
