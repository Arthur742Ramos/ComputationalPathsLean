/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic

/-!
# ∞-Cosmoi

This module has the simplest model of the axioms of an ∞-cosmos (Riehl-Verity):
sets with an equivalence relation, which are the groupoids with at most one
morphism between two objects. In it isofibrations, equivalences, pullbacks and
comma objects can be compared. The last section has the Yoneda lemma for a
category whose laws are computational paths.

## Key Definitions

- `Thin`, `ThinMap`: sets with an equivalence relation, and the maps between them
- `ThinMap.Isofibration`: maps that lift equivalent points
- `ThinMap.IsEquivalence`: maps that are bijective on classes
- `commaObj`, `pullbackObj`: the comma object and the pullback of two maps

## Main Results

- `Isofibration.comp`, `Isofibration.pullback`: isofibrations are closed under
  composition and pullback
- `comma_isofibration`: the projections of a comma object are an isofibration
- `trivial_fibration_surjective`: an isofibration that is an equivalence is surjective
- `equivalence_not_isofibration`: an equivalence needn't be an isofibration
- `pullback_equiv_comma`: the pullback along an isofibration is the comma object
- `pullback_not_comma`: without this assumption the two can differ
- `yoneda`: the Yoneda lemma

## References

- Riehl and Verity, "Elements of ∞-Category Theory" (2022)
- Riehl and Verity, "Homotopy coherent adjunctions and the formal theory
  of monads" (2016)
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace InfinityCosmoPaths

universe u v w

/-! ## Sets with an equivalence relation -/

/-- A set with an equivalence relation. -/
structure Thin where
  /-- The points. -/
  carrier : Type u
  /-- The relation. -/
  rel : carrier → carrier → Prop
  /-- It is an equivalence relation. -/
  equivalence : Equivalence rel

/-- A map that respects the relations. -/
@[ext] structure ThinMap (X Y : Thin.{u}) where
  /-- The function. -/
  toFun : X.carrier → Y.carrier
  /-- It respects the relations. -/
  map_rel : ∀ {x x'}, X.rel x x' → Y.rel (toFun x) (toFun x')

namespace ThinMap

variable {X Y Z : Thin.{u}}

/-- The composite `x ↦ g (f x)`. -/
def comp (f : ThinMap X Y) (g : ThinMap Y Z) : ThinMap X Z where
  toFun := fun x => g.toFun (f.toFun x)
  map_rel := fun h => g.map_rel (f.map_rel h)

/-- An isofibration: a point that is equivalent to the image of `x` is the image of a point
equivalent to `x`. -/
def Isofibration (f : ThinMap X Y) : Prop :=
  ∀ x y, Y.rel (f.toFun x) y → ∃ x', X.rel x x' ∧ f.toFun x' = y

/-- An equivalence: a map that reflects the relation and reaches every class. -/
structure IsEquivalence (f : ThinMap X Y) : Prop where
  /-- It reflects the relation. -/
  full : ∀ x x', Y.rel (f.toFun x) (f.toFun x') → X.rel x x'
  /-- It reaches every class. -/
  essentially_surjective : ∀ y, ∃ x, Y.rel (f.toFun x) y

/-- Isofibrations are closed under composition. -/
theorem Isofibration.comp {f : ThinMap X Y} {g : ThinMap Y Z} (hf : f.Isofibration)
    (hg : g.Isofibration) : (f.comp g).Isofibration := by
  intro x z h
  obtain ⟨y, h1, rfl⟩ := hg _ _ h
  obtain ⟨x', h2, rfl⟩ := hf _ _ h1
  exact ⟨x', h2, rfl⟩

/-- An isofibration that is an equivalence is surjective. -/
theorem trivial_fibration_surjective {f : ThinMap X Y} (hf : f.Isofibration)
    (he : f.IsEquivalence) : Function.Surjective f.toFun := by
  intro y
  obtain ⟨x, hx⟩ := he.essentially_surjective y
  obtain ⟨x', _, h⟩ := hf x y hx
  exact ⟨x', h⟩

end ThinMap

/-! ## Pullbacks and comma objects -/

section Limits

variable {X Y Z : Thin.{u}}

/-- The product relation on a type of pairs. -/
def pairs (X Y : Thin.{u}) (P : X.carrier → Y.carrier → Prop) : Thin.{u} where
  carrier := { p : X.carrier × Y.carrier // P p.1 p.2 }
  rel := fun p q => X.rel p.1.1 q.1.1 ∧ Y.rel p.1.2 q.1.2
  equivalence :=
    { refl := fun _ => ⟨X.equivalence.refl _, Y.equivalence.refl _⟩
      symm := fun h => ⟨X.equivalence.symm h.1, Y.equivalence.symm h.2⟩
      trans := fun h h' => ⟨X.equivalence.trans h.1 h'.1, Y.equivalence.trans h.2 h'.2⟩ }

/-- The pullback: the pairs of points with equal images. -/
def pullbackObj (f : ThinMap X Z) (g : ThinMap Y Z) : Thin.{u} :=
  pairs X Y (fun x y => f.toFun x = g.toFun y)

/-- The comma object: the pairs of points with equivalent images. -/
def commaObj (f : ThinMap X Z) (g : ThinMap Y Z) : Thin.{u} :=
  pairs X Y (fun x y => Z.rel (f.toFun x) (g.toFun y))

/-- The second projection of the pullback. -/
def pullbackSnd (f : ThinMap X Z) (g : ThinMap Y Z) : ThinMap (pullbackObj f g) Y where
  toFun := fun p => p.1.2
  map_rel := fun h => h.2

/-- The square of a pullback commutes. -/
noncomputable def pullback_square (f : ThinMap X Z) (g : ThinMap Y Z)
    (p : (pullbackObj f g).carrier) : Path (f.toFun p.1.1) (g.toFun p.1.2) :=
  Path.stepChain p.2

/-- The universal property: a pair of maps with equal composites comes from exactly one map to
the pullback. -/
theorem pullback_universal (f : ThinMap X Z) (g : ThinMap Y Z) {W : Thin.{u}}
    (a : ThinMap W X) (b : ThinMap W Y) (h : ∀ w, f.toFun (a.toFun w) = g.toFun (b.toFun w)) :
    ∃! c : ThinMap W (pullbackObj f g),
      ∀ w, (c.toFun w).1.1 = a.toFun w ∧ (c.toFun w).1.2 = b.toFun w := by
  refine ⟨⟨fun w => ⟨(a.toFun w, b.toFun w), h w⟩, fun h => ⟨a.map_rel h, b.map_rel h⟩⟩,
    fun _ => ⟨rfl, rfl⟩, ?_⟩
  intro c hc
  exact ThinMap.ext (funext (fun w => Subtype.ext (Prod.ext (hc w).1 (hc w).2)))

/-- Isofibrations are closed under pullback. -/
theorem Isofibration.pullback {f : ThinMap X Z} (hf : f.Isofibration) (g : ThinMap Y Z) :
    (pullbackSnd f g).Isofibration := by
  rintro ⟨⟨x, y⟩, h⟩ y' h1
  have h' : f.toFun x = g.toFun y := h
  obtain ⟨x', h2, h3⟩ := hf x (g.toFun y') (by
    rw [h']
    exact g.map_rel h1)
  exact ⟨⟨(x', y'), h3⟩, ⟨h2, h1⟩, rfl⟩

/-- The two projections of a comma object form an isofibration to the product. -/
theorem comma_isofibration (f : ThinMap X Z) (g : ThinMap Y Z) :
    ThinMap.Isofibration (X := commaObj f g) (Y := pairs X Y (fun _ _ => True))
      ⟨fun p => ⟨p.1, trivial⟩, fun h => h⟩ := by
  rintro ⟨⟨x, y⟩, h⟩ ⟨⟨x', y'⟩, _⟩ ⟨h1, h2⟩
  exact ⟨⟨(x', y'), Z.equivalence.trans (Z.equivalence.symm (f.map_rel h1))
    (Z.equivalence.trans h (g.map_rel h2))⟩, ⟨h1, h2⟩, rfl⟩

/-- The inclusion of the pullback in the comma object. -/
def pullbackToComma (f : ThinMap X Z) (g : ThinMap Y Z) :
    ThinMap (pullbackObj f g) (commaObj f g) where
  toFun := fun p => ⟨p.1, by
    have h : f.toFun p.1.1 = g.toFun p.1.2 := p.2
    show Z.rel (f.toFun p.1.1) (g.toFun p.1.2)
    rw [h]
    exact Z.equivalence.refl _⟩
  map_rel := fun h => h

/-- For an isofibration it is an equivalence. -/
theorem pullback_equiv_comma {f : ThinMap X Z} (hf : f.Isofibration) (g : ThinMap Y Z) :
    (pullbackToComma f g).IsEquivalence where
  full := fun _ _ h => h
  essentially_surjective := by
    rintro ⟨⟨x, y⟩, h⟩
    obtain ⟨x', h1, h2⟩ := hf x (g.toFun y) h
    exact ⟨⟨(x', y), h2⟩, X.equivalence.symm h1, Y.equivalence.refl _⟩

/-- One point. -/
def point : Thin.{0} := ⟨Unit, fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial,
  fun _ _ => trivial⟩⟩

/-- Two equivalent points. -/
def interval : Thin.{0} := ⟨Bool, fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial,
  fun _ _ => trivial⟩⟩

/-- The inclusion of one end. -/
def endpoint (b : Bool) : ThinMap point interval := ⟨fun _ => b, fun _ => trivial⟩

/-- The inclusion of an end is an equivalence and not an isofibration. -/
theorem equivalence_not_isofibration (b : Bool) :
    (endpoint b).IsEquivalence ∧ ¬ (endpoint b).Isofibration := by
  refine ⟨⟨fun _ _ _ => trivial, fun _ => ⟨(), trivial⟩⟩, fun h => ?_⟩
  obtain ⟨_, _, h1⟩ := h () (!b) trivial
  have h2 : b = !b := h1
  cases b <;> exact Bool.noConfusion h2

/-- The comma object of the two ends has a point and their pullback has none. -/
theorem pullback_not_comma :
    Nonempty (commaObj (endpoint false) (endpoint true)).carrier ∧
      IsEmpty (pullbackObj (endpoint false) (endpoint true)).carrier :=
  ⟨⟨⟨((), ()), trivial⟩⟩, ⟨fun p => Bool.noConfusion (show false = true from p.2)⟩⟩

end Limits

/-! ## The Yoneda lemma -/

/-- A category whose laws are paths: the underlying category of a simplicial category. -/
structure SimplicialCategory (C : Type u) where
  /-- The morphisms. -/
  hom : C → C → Type v
  /-- The identity. -/
  id_hom : ∀ x, hom x x
  /-- The composite. -/
  comp : ∀ {x y z}, hom x y → hom y z → hom x z
  /-- The left unit law. -/
  id_left : ∀ {x y} (f : hom x y), Path (comp (id_hom x) f) f
  /-- The right unit law. -/
  id_right : ∀ {x y} (f : hom x y), Path (comp f (id_hom y)) f
  /-- Associativity. -/
  assoc : ∀ {x y z w} (f : hom x y) (g : hom y z) (h : hom z w),
    Path (comp (comp f g) h) (comp f (comp g h))

/-- A contravariant functor to types. -/
structure Presheaf {C : Type u} (𝒞 : SimplicialCategory.{u, v} C) where
  /-- The values. -/
  obj : C → Type w
  /-- The restriction maps. -/
  map : ∀ {x y}, 𝒞.hom x y → obj y → obj x
  /-- The identity law. -/
  map_id : ∀ {x} (s : obj x), Path (map (𝒞.id_hom x) s) s
  /-- The composition law. -/
  map_comp : ∀ {x y z} (f : 𝒞.hom x y) (g : 𝒞.hom y z) (s : obj z),
    Path (map (𝒞.comp f g) s) (map f (map g s))

/-- A natural transformation from the presheaf of an object. -/
@[ext] structure FromRepresentable {C : Type u} {𝒞 : SimplicialCategory.{u, v} C} (a : C)
    (F : Presheaf.{u, v, w} 𝒞) where
  /-- The components. -/
  app : ∀ x, 𝒞.hom x a → F.obj x
  /-- Naturality. -/
  naturality : ∀ {x y} (f : 𝒞.hom x y) (g : 𝒞.hom y a), app x (𝒞.comp f g) = F.map f (app y g)

/-- The Yoneda lemma. -/
def yoneda {C : Type u} {𝒞 : SimplicialCategory.{u, v} C} (a : C) (F : Presheaf.{u, v, w} 𝒞) :
    FromRepresentable a F ≃ F.obj a where
  toFun := fun η => η.app a (𝒞.id_hom a)
  invFun := fun s => ⟨fun _ f => F.map f s, fun f g => (F.map_comp f g s).toEq⟩
  left_inv := fun η => FromRepresentable.ext (funext (fun x => funext (fun f => by
    show F.map f (η.app a (𝒞.id_hom a)) = η.app x f
    rw [← η.naturality, (𝒞.id_right f).toEq])))
  right_inv := fun s => (F.map_id s).toEq

/-- The category with one object and the group with two elements as its morphisms. -/
noncomputable def signCategory : SimplicialCategory.{0, 0} Unit where
  hom := fun _ _ => Bool
  id_hom := fun _ => false
  comp := fun f g => xor f g
  id_left := fun f => Path.stepChain (Bool.false_xor f)
  id_right := fun f => Path.stepChain (Bool.xor_false f)
  assoc := fun f g h => Path.stepChain (Bool.xor_assoc f g h)

/-- The presheaf with two elements on which the morphisms act trivially. -/
noncomputable def constantPresheaf : Presheaf.{0, 0, 0} signCategory where
  obj := fun _ => Bool
  map := fun _ s => s
  map_id := fun _ => Path.refl _
  map_comp := fun _ _ _ => Path.refl _

/-- Naturality is needed: the family of the identity function is not determined by its value at
the identity, and it is not natural. -/
theorem yoneda_needs_naturality :
    ¬ ∃ η : FromRepresentable () constantPresheaf, ∀ f, η.app () f = f := by
  rintro ⟨η, h⟩
  have h1 : η.app () (xor true false) = η.app () false :=
    η.naturality (x := ()) (y := ()) true false
  have h2 : xor true false = false := (h _).symm.trans (h1.trans (h _))
  exact Bool.noConfusion h2

end InfinityCosmoPaths
end Algebra
end Path
end ComputationalPaths
