/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.HomotopyTheory.Simplicial.PathCoherence
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Ring.Int.Defs

/-!
# The nerve of a category in low dimensions

This module packages categories, functors and natural transformations with path witnesses,
and the simplices of the nerve up to dimension 3: chains of one, two and three composable
morphisms. The outer faces leave out a morphism at an end, and the inner faces compose two
neighbours.

## Key Results

- `Triple.face_face`: the simplicial identities between the faces
- `innerFacePath`: the identity between the two inner faces, from associativity
- `innerFace_iff_assoc`: this identity holds exactly for associative operations
- `ofMonoid` and `ofHom`: monoids and their homomorphisms as categories and functors
- `translation_not_functor`: `x ↦ x + 1` isn't a functor

There is no classifying space here.
-/

namespace ComputationalPaths
namespace Simplicial
namespace NerveClassifying

open ComputationalPaths.Path

universe u

/-- Categorical data from which a nerve can be extracted. -/
structure CategoryData (C : Type u) where
  hom : C → C → Type u
  id : (x : C) → hom x x
  comp : {x y z : C} → hom x y → hom y z → hom x z
  id_comp : {x y : C} → (f : hom x y) → Path (comp (id x) f) f
  comp_id : {x y : C} → (f : hom x y) → Path (comp f (id y)) f
  assoc : {x y z w : C} → (f : hom x y) → (g : hom y z) → (h : hom z w) →
    Path (comp (comp f g) h) (comp f (comp g h))

namespace CategoryData

variable {C : Type u} (D : CategoryData C)

/-- Left identity is right-stable under refl. -/
noncomputable def id_comp_refl_right {x y : C} (f : D.hom x y) :
    RwEq (Path.trans (D.id_comp f) (Path.refl f))
         (D.id_comp f) :=
  rweq_cmpA_refl_right (D.id_comp f)

/-- Right identity is right-stable under refl. -/
noncomputable def comp_id_refl_right {x y : C} (f : D.hom x y) :
    RwEq (Path.trans (D.comp_id f) (Path.refl f))
         (D.comp_id f) :=
  rweq_cmpA_refl_right (D.comp_id f)

/-- Associativity is right-stable under refl. -/
noncomputable def assoc_refl_right {x y z w : C}
    (f : D.hom x y) (g : D.hom y z) (h : D.hom z w) :
    RwEq (Path.trans (D.assoc f g h) (Path.refl _))
         (D.assoc f g h) :=
  rweq_cmpA_refl_right (D.assoc f g h)

/-- Symm-symm for left identity. -/
noncomputable def id_comp_symm_symm {x y : C} (f : D.hom x y) :
    RwEq (Path.symm (Path.symm (D.id_comp f)))
         (D.id_comp f) :=
  rweq_of_step (Path.Step.symm_symm (D.id_comp f))

/-- Symm-symm for right identity. -/
noncomputable def comp_id_symm_symm {x y : C} (f : D.hom x y) :
    RwEq (Path.symm (Path.symm (D.comp_id f)))
         (D.comp_id f) :=
  rweq_of_step (Path.Step.symm_symm (D.comp_id f))

/-- Symm-symm for associativity. -/
noncomputable def assoc_symm_symm {x y z w : C}
    (f : D.hom x y) (g : D.hom y z) (h : D.hom z w) :
    RwEq (Path.symm (Path.symm (D.assoc f g h)))
         (D.assoc f g h) :=
  rweq_of_step (Path.Step.symm_symm (D.assoc f g h))

/-- Left identity right-cancels. -/
noncomputable def id_comp_cancel_right {x y : C} (f : D.hom x y) :
    RwEq (Path.trans (D.id_comp f) (Path.symm (D.id_comp f)))
         (Path.refl _) :=
  rweq_cmpA_inv_right (D.id_comp f)

/-- Right identity right-cancels. -/
noncomputable def comp_id_cancel_right {x y : C} (f : D.hom x y) :
    RwEq (Path.trans (D.comp_id f) (Path.symm (D.comp_id f)))
         (Path.refl _) :=
  rweq_cmpA_inv_right (D.comp_id f)

/-- Associativity right-cancels. -/
noncomputable def assoc_cancel_right {x y z w : C}
    (f : D.hom x y) (g : D.hom y z) (h : D.hom z w) :
    RwEq (Path.trans (D.assoc f g h) (Path.symm (D.assoc f g h)))
         (Path.refl _) :=
  rweq_cmpA_inv_right (D.assoc f g h)

end CategoryData

/-! ## Chains of composable morphisms -/

/-- An edge of the nerve: a morphism with its ends. -/
structure Edge {C : Type u} (hom : C → C → Type u) where
  src : C
  tgt : C
  map : hom src tgt

/-- A simplex of dimension 2: two composable morphisms. -/
structure Pair {C : Type u} (hom : C → C → Type u) where
  (x y z : C)
  f : hom x y
  g : hom y z

/-- A simplex of dimension 3: three composable morphisms. -/
structure Triple {C : Type u} (hom : C → C → Type u) where
  (x y z w : C)
  f : hom x y
  g : hom y z
  h : hom z w

section Faces

variable {C : Type u} {hom : C → C → Type u}
  (comp : ⦃x y z : C⦄ → hom x y → hom y z → hom x z)

/-- The faces of a pair of morphisms. -/
def Pair.face (s : Pair hom) : Fin 3 → Edge hom
  | 0 => ⟨s.y, s.z, s.g⟩
  | 1 => ⟨s.x, s.z, comp s.f s.g⟩
  | 2 => ⟨s.x, s.y, s.f⟩

/-- The faces of a triple of morphisms. -/
def Triple.face (s : Triple hom) : Fin 4 → Pair hom
  | 0 => ⟨s.y, s.z, s.w, s.g, s.h⟩
  | 1 => ⟨s.x, s.z, s.w, comp s.f s.g, s.h⟩
  | 2 => ⟨s.x, s.y, s.w, s.f, comp s.g s.h⟩
  | 3 => ⟨s.x, s.y, s.z, s.f, s.g⟩

/-- The simplicial identities `d_i d_{j+1} = d_j d_i` for `i ≤ j`, except for `i = j = 1`. They
hold for every operation. -/
theorem Triple.face_face (s : Triple hom) (i j : Fin 3) (h : i ≤ j) (h1 : ¬ (i = 1 ∧ j = 1)) :
    (s.face comp j.succ).face comp i = (s.face comp i.castSucc).face comp j := by
  match i, j, h, h1 with
  | 0, 0, _, _ => rfl
  | 0, 1, _, _ => rfl
  | 0, 2, _, _ => rfl
  | 1, 2, _, _ => rfl
  | 2, 2, _, _ => rfl
  | 1, 1, _, h1 => exact absurd ⟨rfl, rfl⟩ h1

/-- A pair is determined by its two outer faces. -/
theorem Pair.ext_outer {s t : Pair hom} (h2 : s.face comp 2 = t.face comp 2)
    (h0 : s.face comp 0 = t.face comp 0) : s = t := by
  cases s
  cases t
  simp only [Pair.face, Edge.mk.injEq] at h2 h0
  obtain ⟨rfl, rfl, h2⟩ := h2
  obtain ⟨-, rfl, h0⟩ := h0
  rw [eq_of_heq h2, eq_of_heq h0]

end Faces

/-- The composition of a category, as an operation on the chains. -/
def CategoryData.op {C : Type u} (D : CategoryData C) :
    ⦃x y z : C⦄ → D.hom x y → D.hom y z → D.hom x z := fun _ _ _ f g => D.comp f g

/-- The remaining identity `d₁ d₂ = d₁ d₁` is associativity. -/
noncomputable def innerFacePath {C : Type u} (D : CategoryData C) (s : Triple D.hom) :
    Path ((s.face D.op 2).face D.op 1) ((s.face D.op 1).face D.op 1) :=
  Path.congrArg (Edge.mk s.x s.w) (Path.symm (D.assoc s.f s.g s.h))

/-- For an operation on a type, as composition of loops on one object, the remaining identity
holds exactly if the operation is associative. -/
theorem innerFace_iff_assoc {M : Type} (op : M → M → M) :
    (∀ s : Triple fun _ _ : Unit => M,
      (s.face (fun _ _ _ => op) 2).face (fun _ _ _ => op) 1 =
        (s.face (fun _ _ _ => op) 1).face (fun _ _ _ => op) 1) ↔
        ∀ a b c, op (op a b) c = op a (op b c) := by
  constructor
  · intro h a b c
    have h1 := h ⟨(), (), (), (), a, b, c⟩
    simp only [Triple.face, Pair.face, Edge.mk.injEq, heq_eq_eq, true_and] at h1
    exact h1.symm
  · intro h s
    exact _root_.congrArg (Edge.mk s.x s.w) (h s.f s.g s.h).symm

/-- Subtraction of integers gives no simplicial set. -/
theorem subtraction_no_nerve : ¬ ∀ s : Triple fun _ _ : Unit => Int,
    (s.face (fun _ _ _ a b => a - b) 2).face (fun _ _ _ a b => a - b) 1 =
      (s.face (fun _ _ _ a b => a - b) 1).face (fun _ _ _ a b => a - b) 1 :=
  fun h => absurd ((innerFace_iff_assoc fun a b : Int => a - b).1 h 1 1 1) (by decide)

/-- A functor between categories, with path-level coherence for
preservation of identity and composition. -/
structure PathFunctor (D₁ : CategoryData C) (D₂ : CategoryData C) where
  obj : C → C
  mapHom : {x y : C} → D₁.hom x y → D₂.hom (obj x) (obj y)
  map_id : (x : C) → Path (mapHom (D₁.id x)) (D₂.id (obj x))
  map_comp : {x y z : C} → (f : D₁.hom x y) → (g : D₁.hom y z) →
    Path (mapHom (D₁.comp f g)) (D₂.comp (mapHom f) (mapHom g))

namespace PathFunctor

variable {C : Type u} {D₁ D₂ D₃ : CategoryData C}

/-- Identity functor. -/
noncomputable def id (D : CategoryData C) : PathFunctor D D where
  obj := fun x => x
  mapHom := fun f => f
  map_id := fun x => Path.refl (D.id x)
  map_comp := fun f g => Path.refl (D.comp f g)

/-- Composition of functors. -/
noncomputable def comp (F : PathFunctor D₁ D₂) (G : PathFunctor D₂ D₃) :
    PathFunctor D₁ D₃ where
  obj := fun x => G.obj (F.obj x)
  mapHom := fun f => G.mapHom (F.mapHom f)
  map_id := fun x =>
    Path.trans (Path.congrArg G.mapHom (F.map_id x)) (G.map_id (F.obj x))
  map_comp := fun f g =>
    Path.trans (Path.congrArg G.mapHom (F.map_comp f g))
               (G.map_comp (F.mapHom f) (F.mapHom g))

/-- Map-id cancels on right. -/
noncomputable def map_id_cancel_right (F : PathFunctor D₁ D₂) (x : C) :
    RwEq (Path.trans (F.map_id x) (Path.symm (F.map_id x)))
         (Path.refl _) :=
  rweq_cmpA_inv_right (F.map_id x)

/-- Map-comp cancels on right. -/
noncomputable def map_comp_cancel_right (F : PathFunctor D₁ D₂)
    {x y z : C} (f : D₁.hom x y) (g : D₁.hom y z) :
    RwEq (Path.trans (F.map_comp f g) (Path.symm (F.map_comp f g)))
         (Path.refl _) :=
  rweq_cmpA_inv_right (F.map_comp f g)

/-- Map-id symm-symm. -/
noncomputable def map_id_symm_symm (F : PathFunctor D₁ D₂) (x : C) :
    RwEq (Path.symm (Path.symm (F.map_id x)))
         (F.map_id x) :=
  rweq_of_step (Path.Step.symm_symm (F.map_id x))

/-- Map-comp symm-symm. -/
noncomputable def map_comp_symm_symm (F : PathFunctor D₁ D₂)
    {x y z : C} (f : D₁.hom x y) (g : D₁.hom y z) :
    RwEq (Path.symm (Path.symm (F.map_comp f g)))
         (F.map_comp f g) :=
  rweq_of_step (Path.Step.symm_symm (F.map_comp f g))

/-- Map-id right unit. -/
noncomputable def map_id_refl_right (F : PathFunctor D₁ D₂) (x : C) :
    RwEq (Path.trans (F.map_id x) (Path.refl _))
         (F.map_id x) :=
  rweq_cmpA_refl_right (F.map_id x)

/-- Map-comp right unit. -/
noncomputable def map_comp_refl_right (F : PathFunctor D₁ D₂)
    {x y z : C} (f : D₁.hom x y) (g : D₁.hom y z) :
    RwEq (Path.trans (F.map_comp f g) (Path.refl _))
         (F.map_comp f g) :=
  rweq_cmpA_refl_right (F.map_comp f g)

/-- Map-id left unit. -/
noncomputable def map_id_refl_left (F : PathFunctor D₁ D₂) (x : C) :
    RwEq (Path.trans (Path.refl _) (F.map_id x))
         (F.map_id x) :=
  rweq_cmpA_refl_left (F.map_id x)

/-- Map-comp left unit. -/
noncomputable def map_comp_refl_left (F : PathFunctor D₁ D₂)
    {x y z : C} (f : D₁.hom x y) (g : D₁.hom y z) :
    RwEq (Path.trans (Path.refl _) (F.map_comp f g))
         (F.map_comp f g) :=
  rweq_cmpA_refl_left (F.map_comp f g)

end PathFunctor

/-- Natural transformation between path functors with path coherence. -/
structure PathNatTrans {C : Type u} {D₁ D₂ : CategoryData C}
    (F G : PathFunctor D₁ D₂) where
  component : (x : C) → D₂.hom (F.obj x) (G.obj x)
  naturality : {x y : C} → (f : D₁.hom x y) →
    Path (D₂.comp (F.mapHom f) (component y))
         (D₂.comp (component x) (G.mapHom f))

namespace PathNatTrans

variable {C : Type u} {D₁ D₂ : CategoryData C}
         {F G H : PathFunctor D₁ D₂}

/-- Naturality right-cancels. -/
noncomputable def naturality_cancel_right (α : PathNatTrans F G)
    {x y : C} (f : D₁.hom x y) :
    RwEq (Path.trans (α.naturality f) (Path.symm (α.naturality f)))
         (Path.refl _) :=
  rweq_cmpA_inv_right (α.naturality f)

/-- Naturality symm-symm. -/
noncomputable def naturality_symm_symm (α : PathNatTrans F G)
    {x y : C} (f : D₁.hom x y) :
    RwEq (Path.symm (Path.symm (α.naturality f)))
         (α.naturality f) :=
  rweq_of_step (Path.Step.symm_symm (α.naturality f))

/-- Naturality right-unit. -/
noncomputable def naturality_refl_right (α : PathNatTrans F G)
    {x y : C} (f : D₁.hom x y) :
    RwEq (Path.trans (α.naturality f) (Path.refl _))
         (α.naturality f) :=
  rweq_cmpA_refl_right (α.naturality f)

/-- Naturality left-unit. -/
noncomputable def naturality_refl_left (α : PathNatTrans F G)
    {x y : C} (f : D₁.hom x y) :
    RwEq (Path.trans (Path.refl _) (α.naturality f))
         (α.naturality f) :=
  rweq_cmpA_refl_left (α.naturality f)

end PathNatTrans

/-! ## Monoids -/

/-- A monoid as a category with one object. -/
noncomputable def ofMonoid (M : Type) [Monoid M] : CategoryData Unit where
  hom := fun _ _ => M
  id := fun _ => 1
  comp := fun a b => a * b
  id_comp := fun a => Path.stepChain (one_mul a)
  comp_id := fun a => Path.stepChain (mul_one a)
  assoc := fun a b c => Path.stepChain (mul_assoc a b c)

/-- A homomorphism as a functor. -/
noncomputable def ofHom {M N : Type} [Monoid M] [Monoid N] (f : M →* N) :
    PathFunctor (ofMonoid M) (ofMonoid N) where
  obj := fun x => x
  mapHom := fun (a : M) => f a
  map_id := fun _ => Path.stepChain (map_one f)
  map_comp := fun (a b : M) => Path.stepChain (map_mul f a b)

/-- The functors between monoids are the homomorphisms. -/
theorem functor_iff_hom {M N : Type} [Monoid M] [Monoid N] (f : M → N) :
    (∃ F : PathFunctor (ofMonoid M) (ofMonoid N), ∀ a : M, F.mapHom (x := ()) (y := ()) a = f a) ↔
      ∃ g : M →* N, ∀ a, g a = f a := by
  constructor
  · rintro ⟨F, h⟩
    refine ⟨⟨⟨f, ?_⟩, fun a b => ?_⟩, fun _ => rfl⟩
    · rw [← h]
      exact (F.map_id ()).toEq
    · show f (a * b) = f a * f b
      rw [← h, ← h, ← h]
      exact (F.map_comp (x := ()) (y := ()) (z := ()) a b).toEq
  · rintro ⟨g, h⟩
    exact ⟨ofHom g, h⟩

/-- The map `x ↦ x + 1` on the integers isn't a functor, because it moves the unit. -/
theorem translation_not_functor :
    ¬ ∃ F : PathFunctor (ofMonoid (Multiplicative Int)) (ofMonoid (Multiplicative Int)),
      ∀ a : Multiplicative Int, F.mapHom (x := ()) (y := ()) a = a * Multiplicative.ofAdd 1 := by
  rintro ⟨F, h⟩
  have h1 := ((functor_iff_hom _).1 ⟨F, h⟩).choose_spec 1
  rw [map_one] at h1
  have h2 : (1 : Multiplicative Int) = 1 * Multiplicative.ofAdd 1 := h1
  exact absurd h2 (by decide)

end NerveClassifying
end Simplicial
end ComputationalPaths
