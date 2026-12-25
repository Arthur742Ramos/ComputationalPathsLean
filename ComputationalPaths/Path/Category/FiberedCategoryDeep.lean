/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic

/-!
# Fibered Categories

Cartesian morphisms of a functor, with three examples. A category is a structure
whose laws are computational paths.

## Key Results

- `IsCartesian`: the universal property of a cartesian morphism
- `IsCartesian.comp`, `IsCartesian.of_comp`: composition and cancellation
- `cartesian_unique`: two cartesian lifts of a morphism are isomorphic
- `elements`, `elements_cartesian`: in the category of elements of a presheaf every
  morphism is cartesian
- `arrow_cartesian_iff`: for the codomain functor on functions, the cartesian
  morphisms are the pullback squares
- `folding_not_cartesian`: a commutative square that isn't a pullback
- `ofHom_cartesian`: a homomorphism of groups as a functor whose morphisms are
  all cartesian
- `Splitting`, `splittingEquiv`: a choice of cartesian lifts that respects
  composition is the same as a section that is a homomorphism
- `no_splitting`: a surjective homomorphism without such a choice

## References

- Grothendieck, SGA 1, Exposé VI
- Vistoli, "Notes on Grothendieck topologies, fibered categories and descent theory"
-/

namespace ComputationalPaths
namespace FiberedCategoryDeep

universe u v u₁ v₁

/-! ## Categories and functors -/

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- A category whose laws are paths. -/
structure Cat where
  /-- The objects. -/
  Obj : Type u
  /-- The morphisms. -/
  Hom : Obj → Obj → Type v
  /-- The identity. -/
  id : ∀ a, Hom a a
  /-- The composite, in the order of the arrows. -/
  comp : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  /-- The left unit law. -/
  id_comp : ∀ {a b} (f : Hom a b), Path (comp (id a) f) f
  /-- The right unit law. -/
  comp_id : ∀ {a b} (f : Hom a b), Path (comp f (id b)) f
  /-- Associativity. -/
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    Path (comp (comp f g) h) (comp f (comp g h))

/-- A functor. -/
structure Funct (C : Cat.{u, v}) (D : Cat.{u₁, v₁}) where
  /-- The action on objects. -/
  obj : C.Obj → D.Obj
  /-- The action on morphisms. -/
  map : ∀ {a b}, C.Hom a b → D.Hom (obj a) (obj b)
  /-- The identity law. -/
  map_id : ∀ a, Path (map (C.id a)) (D.id (obj a))
  /-- The composition law. -/
  map_comp : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c),
    Path (map (C.comp f g)) (D.comp (map f) (map g))

/-! ## Cartesian morphisms -/

section Cartesian

variable {E : Cat.{u, v}} {B : Cat.{u₁, v₁}} (p : Funct E B)

/-- A morphism `φ : e → e'` is cartesian if every morphism `g` to `e'` whose image factors
through the image of `φ` factors through `φ`, in one way over the given factorization. -/
def IsCartesian {e e' : E.Obj} (φ : E.Hom e e') : Prop :=
  ∀ (x : E.Obj) (g : E.Hom x e') (h : B.Hom (p.obj x) (p.obj e)),
    B.comp h (p.map φ) = p.map g → ∃! χ : E.Hom x e, E.comp χ φ = g ∧ p.map χ = h

variable {p}

/-- The composite of cartesian morphisms is cartesian. -/
theorem IsCartesian.comp {a b c : E.Obj} {φ : E.Hom a b} {ψ : E.Hom b c}
    (hφ : IsCartesian p φ) (hψ : IsCartesian p ψ) : IsCartesian p (E.comp φ ψ) := by
  intro x g h hg
  have hg' : B.comp (B.comp h (p.map φ)) (p.map ψ) = p.map g := by
    rw [← hg, (p.map_comp φ ψ).toEq, (B.assoc _ _ _).toEq]
  obtain ⟨χ₁, ⟨h1, h2⟩, u1⟩ := hψ x g _ hg'
  obtain ⟨χ, ⟨h3, h4⟩, u2⟩ := hφ x χ₁ h h2.symm
  refine ⟨χ, ⟨?_, h4⟩, ?_⟩
  · rw [← (E.assoc _ _ _).toEq, h3, h1]
  · rintro χ' ⟨h5, h6⟩
    refine u2 χ' ⟨u1 _ ⟨?_, ?_⟩, h6⟩
    · rw [(E.assoc _ _ _).toEq, h5]
    · rw [(p.map_comp _ _).toEq, h6]

/-- If `ψ` and the composite are cartesian, then so is `φ`. -/
theorem IsCartesian.of_comp {a b c : E.Obj} {φ : E.Hom a b} {ψ : E.Hom b c}
    (hψ : IsCartesian p ψ) (h : IsCartesian p (E.comp φ ψ)) : IsCartesian p φ := by
  intro x g k hk
  have hg : B.comp k (p.map (E.comp φ ψ)) = p.map (E.comp g ψ) := by
    rw [(p.map_comp φ ψ).toEq, ← (B.assoc _ _ _).toEq, hk, (p.map_comp g ψ).toEq]
  obtain ⟨χ, ⟨h1, h2⟩, u⟩ := h x (E.comp g ψ) k hg
  refine ⟨χ, ⟨?_, h2⟩, ?_⟩
  · refine (hψ x (E.comp g ψ) (p.map g) (p.map_comp g ψ).toEq.symm).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
    · rw [(E.assoc _ _ _).toEq, h1]
    · rw [(p.map_comp _ _).toEq, h2, hk]
  · rintro χ' ⟨h3, h4⟩
    exact u χ' ⟨by rw [← (E.assoc _ _ _).toEq, h3], h4⟩

/-- The identity is cartesian. -/
theorem isCartesian_id (e : E.Obj) : IsCartesian p (E.id e) := by
  intro x g h hg
  rw [(p.map_id e).toEq, (B.comp_id h).toEq] at hg
  exact ⟨g, ⟨(E.comp_id g).toEq, hg.symm⟩, fun χ hχ => (E.comp_id χ).toEq.symm.trans hχ.1⟩

/-- Two cartesian morphisms to the same object over isomorphic morphisms are isomorphic. -/
theorem cartesian_unique {a b e : E.Obj} {φ : E.Hom a e} {ψ : E.Hom b e} (hφ : IsCartesian p φ)
    (hψ : IsCartesian p ψ) (h : B.Hom (p.obj a) (p.obj b)) (k : B.Hom (p.obj b) (p.obj a))
    (hk : B.comp h k = B.id _) (kh : B.comp k h = B.id _)
    (e1 : B.comp h (p.map ψ) = p.map φ) (e2 : B.comp k (p.map φ) = p.map ψ) :
    ∃ (χ : E.Hom a b) (ω : E.Hom b a), E.comp χ ω = E.id a ∧ E.comp ω χ = E.id b ∧
      p.map χ = h := by
  obtain ⟨χ, ⟨c1, c2⟩, _⟩ := hψ a φ h e1
  obtain ⟨ω, ⟨d1, d2⟩, _⟩ := hφ b ψ k e2
  refine ⟨χ, ω, ?_, ?_, c2⟩
  · refine (hφ a φ (B.id _) (B.id_comp _).toEq).unique ⟨?_, ?_⟩
      ⟨(E.id_comp φ).toEq, (p.map_id a).toEq⟩
    · rw [(E.assoc _ _ _).toEq, d1, c1]
    · rw [(p.map_comp _ _).toEq, c2, d2, hk]
  · refine (hψ b ψ (B.id _) (B.id_comp _).toEq).unique ⟨?_, ?_⟩
      ⟨(E.id_comp ψ).toEq, (p.map_id b).toEq⟩
    · rw [(E.assoc _ _ _).toEq, c1, d1]
    · rw [(p.map_comp _ _).toEq, d2, c2, kh]

end Cartesian

/-! ## The category of elements -/

/-- A presheaf: the discrete case of a pseudofunctor to categories. -/
structure Presheaf (B : Cat.{u, v}) where
  /-- The fibres. -/
  fiber : B.Obj → Type u₁
  /-- Transport along a morphism. -/
  transport : ∀ {a b}, B.Hom a b → fiber b → fiber a
  /-- The identity law. -/
  transportId : ∀ a (x : fiber a), Path (transport (B.id a) x) x
  /-- The composition law. -/
  transportComp : ∀ {a b c} (f : B.Hom a b) (g : B.Hom b c) (x : fiber c),
    Path (transport (B.comp f g) x) (transport f (transport g x))

/-- The category of elements, which is Grothendieck's construction for a presheaf. -/
noncomputable def elements {B : Cat.{u, v}} (F : Presheaf.{u, v, u₁} B) :
    Cat.{max u u₁, v} where
  Obj := Σ b : B.Obj, F.fiber b
  Hom := fun x y => { f : B.Hom x.1 y.1 // F.transport f y.2 = x.2 }
  id := fun x => ⟨B.id x.1, (F.transportId x.1 x.2).toEq⟩
  comp := fun f g => ⟨B.comp f.1 g.1, by rw [(F.transportComp _ _ _).toEq, g.2, f.2]⟩
  id_comp := fun f => Path.stepChain (Subtype.ext (B.id_comp f.1).toEq)
  comp_id := fun f => Path.stepChain (Subtype.ext (B.comp_id f.1).toEq)
  assoc := fun f g h => Path.stepChain (Subtype.ext (B.assoc f.1 g.1 h.1).toEq)

/-- The projection to the base. -/
noncomputable def projection {B : Cat.{u, v}} (F : Presheaf.{u, v, u₁} B) :
    Funct (elements F) B where
  obj := fun x => x.1
  map := fun f => f.1
  map_id := fun _ => Path.refl _
  map_comp := fun _ _ => Path.refl _

/-- Every morphism of the category of elements is cartesian. -/
theorem elements_cartesian {B : Cat.{u, v}} (F : Presheaf.{u, v, u₁} B) {x y : (elements F).Obj}
    (φ : (elements F).Hom x y) : IsCartesian (projection F) φ := by
  intro z g h hg
  have hg' : B.comp h φ.1 = g.1 := hg
  refine ⟨⟨h, ?_⟩, ⟨Subtype.ext hg', rfl⟩, fun χ hχ => Subtype.ext hχ.2⟩
  exact (_root_.congrArg (F.transport h) φ.2.symm).trans
    ((F.transportComp h φ.1 y.2).toEq.symm.trans
      ((_root_.congrArg (fun k => F.transport k y.2) hg').trans g.2))

/-! ## The codomain functor -/

/-- The category of types and functions. -/
noncomputable def types : Cat.{1, 0} where
  Obj := Type
  Hom := fun X Y => X → Y
  id := fun _ x => x
  comp := fun f g x => g (f x)
  id_comp := fun _ => Path.refl _
  comp_id := fun _ => Path.refl _
  assoc := fun _ _ _ => Path.refl _

/-- A function as an object. -/
structure Arrow where
  /-- The domain. -/
  dom : Type
  /-- The codomain. -/
  cod : Type
  /-- The function. -/
  map : dom → cod

/-- A commutative square. -/
@[ext] structure Square (s t : Arrow) where
  /-- The function of the domains. -/
  top : s.dom → t.dom
  /-- The function of the codomains. -/
  bottom : s.cod → t.cod
  /-- The square commutes. -/
  comm : ∀ x, t.map (top x) = bottom (s.map x)

/-- The category of functions and commutative squares. -/
noncomputable def arrows : Cat.{1, 0} where
  Obj := Arrow
  Hom := Square
  id := fun _ => ⟨fun x => x, fun y => y, fun _ => rfl⟩
  comp := fun f g => ⟨fun x => g.top (f.top x), fun y => g.bottom (f.bottom y), fun x => by
    rw [g.comm, f.comm]⟩
  id_comp := fun _ => Path.refl _
  comp_id := fun _ => Path.refl _
  assoc := fun _ _ _ => Path.refl _

/-- The codomain functor. -/
noncomputable def codomain : Funct arrows types where
  obj := Arrow.cod
  map := Square.bottom
  map_id := fun _ => Path.refl _
  map_comp := fun _ _ => Path.refl _

/-- A pullback square: the fibre over `y` is the fibre over its image. -/
def IsPullback {s t : Arrow} (φ : Square s t) : Prop :=
  ∀ (y : s.cod) (x' : t.dom), t.map x' = φ.bottom y → ∃! x, s.map x = y ∧ φ.top x = x'

/-- The cartesian morphisms of the codomain functor are the pullback squares. -/
theorem arrow_cartesian_iff {s t : Arrow} (φ : Square s t) :
    IsCartesian codomain (show arrows.Hom s t from φ) ↔ IsPullback φ := by
  constructor
  · intro h y x' hx
    obtain ⟨χ, ⟨h1, h2⟩, u⟩ := h ⟨Unit, Unit, fun x => x⟩
      ⟨fun _ => x', fun _ => φ.bottom y, fun _ => hx⟩ (fun _ => y) rfl
    have h1' : (fun z => φ.top (χ.top z)) = fun _ => x' := _root_.congrArg Square.top h1
    have h2' : χ.bottom = fun _ => y := h2
    refine ⟨χ.top (), ⟨?_, congrFun h1' ()⟩, ?_⟩
    · rw [χ.comm, h2']
    · rintro x ⟨h3, h4⟩
      have h5 := u ⟨fun _ => x, fun _ => y, fun _ => h3⟩
        ⟨Square.ext (funext (fun _ => h4)) rfl, rfl⟩
      exact congrFun (_root_.congrArg Square.top h5) ()
  · intro h r g k hk
    have hk' : (fun y => φ.bottom (k y)) = g.bottom := hk
    have h1 : ∀ z, t.map (g.top z) = φ.bottom (k (r.map z)) := fun z => by
      rw [g.comm, ← hk']
    choose c hc uc using fun z => h (k (r.map z)) (g.top z) (h1 z)
    refine ⟨⟨c, k, fun z => (hc z).1⟩,
      ⟨Square.ext (funext (fun z => (hc z).2)) hk', rfl⟩, ?_⟩
    rintro χ ⟨h2, h3⟩
    have h3' : χ.bottom = k := h3
    refine Square.ext (funext (fun z => uc z _ ⟨?_, ?_⟩)) h3'
    · rw [χ.comm, h3']
    · exact congrFun (_root_.congrArg Square.top h2) z

/-- The square that folds two points to one over a single point commutes, and it isn't a
pullback. -/
theorem folding_not_cartesian :
    ¬ IsCartesian codomain (show arrows.Hom ⟨Bool, Unit, fun _ => ()⟩ ⟨Unit, Unit, fun x => x⟩ from
      ⟨fun _ => (), fun x => x, fun _ => rfl⟩) := by
  intro h
  obtain ⟨_, _, u⟩ := (arrow_cartesian_iff _).1 h () () rfl
  exact Bool.noConfusion ((u true ⟨rfl, rfl⟩).trans (u false ⟨rfl, rfl⟩).symm)

/-! ## Homomorphisms of groups -/

/-- A group as a category with one object. -/
noncomputable def oneObject (G : Type v) [AddGroup G] : Cat.{0, v} where
  Obj := Unit
  Hom := fun _ _ => G
  id := fun _ => 0
  comp := fun f g => f + g
  id_comp := fun f => Path.stepChain (zero_add f)
  comp_id := fun f => Path.stepChain (add_zero f)
  assoc := fun f g h => Path.stepChain (add_assoc f g h)

/-- A homomorphism as a functor. -/
noncomputable def ofHom {G H : Type v} [AddGroup G] [AddGroup H] (f : G →+ H) :
    Funct (oneObject G) (oneObject H) where
  obj := fun x => x
  map := fun g => f g
  map_id := fun _ => Path.stepChain f.map_zero
  map_comp := fun g h => Path.stepChain (f.map_add g h)

/-- Every morphism is cartesian for this functor.  So the functor is a fibration if the
homomorphism is surjective. -/
theorem ofHom_cartesian {G H : Type v} [AddGroup G] [AddGroup H] (f : G →+ H) (φ : G) :
    IsCartesian (ofHom f) (show (oneObject G).Hom () () from φ) := by
  intro x g h hg
  have hg' : (show H from h) + f φ = f g := hg
  refine ⟨(show G from g) - φ, ⟨sub_add_cancel (show G from g) φ, ?_⟩, ?_⟩
  · show f ((show G from g) - φ) = h
    rw [map_sub, ← hg']
    exact add_sub_cancel_right (show H from h) (f φ)
  · rintro χ ⟨h1, _⟩
    exact @eq_sub_of_add_eq G _ _ _ _ h1

/-- A splitting of the functor of a homomorphism: a cartesian lift for every morphism of the
base, such that the lifts respect identities and composition.  There is only one object, so the
lifts have no choice of a source. -/
@[ext] structure Splitting {G H : Type v} [AddGroup G] [AddGroup H] (f : G →+ H) where
  /-- The chosen lift. -/
  lift : (oneObject H).Hom () () → (oneObject G).Hom () ()
  /-- It lies over the given morphism. -/
  over : ∀ h, (ofHom f).map (lift h) = h
  /-- It is cartesian. -/
  cartesian : ∀ h, IsCartesian (ofHom f) (lift h)
  /-- The lift of the identity is the identity. -/
  lift_id : lift ((oneObject H).id ()) = (oneObject G).id ()
  /-- The lift of a composite is the composite of the lifts. -/
  lift_comp : ∀ h k, lift ((oneObject H).comp h k) = (oneObject G).comp (lift h) (lift k)

/-- The splittings are the sections that are homomorphisms. -/
noncomputable def splittingEquiv {G H : Type v} [AddGroup G] [AddGroup H] (f : G →+ H) :
    Splitting f ≃ { s : H →+ G // ∀ h, f (s h) = h } where
  toFun := fun c => ⟨{ toFun := c.lift, map_zero' := c.lift_id, map_add' := c.lift_comp }, c.over⟩
  invFun := fun s =>
    { lift := fun h => s.1 h
      over := s.2
      cartesian := fun h => ofHom_cartesian f (s.1 h)
      lift_id := s.1.map_zero
      lift_comp := s.1.map_add }
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The reduction from the integers modulo 4 to those modulo 2 is surjective, so every morphism
has a cartesian lift.  It has no splitting: no choice of the lifts respects composition. -/
theorem no_splitting :
    Function.Surjective (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)) ∧
      IsEmpty (Splitting (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom) := by
  refine ⟨by decide, ⟨fun c => ?_⟩⟩
  obtain ⟨s, hs'⟩ := splittingEquiv _ c
  have hs : ∀ a, ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (s a) = a := hs'
  have h1 : s 1 + s 1 = 0 := by
    rw [← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
  have key : ∀ y : ZMod 4, y + y = 0 → ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) y = 0 := by
    decide
  exact absurd ((hs 1).symm.trans (key _ h1)) (by decide)

end FiberedCategoryDeep
end ComputationalPaths
