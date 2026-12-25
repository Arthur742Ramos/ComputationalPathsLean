/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Stacks and Gerbes

This module gives a lightweight formalization of stacks and gerbes using
computational paths. We provide descent data for torsors, and gerbes over the
classifying space of a group, which are given by 2-cocycles. Their
classification by the second cohomology group is proved.

## Mathematical Background

Stacks encode descent for gluing objects and morphisms across covers. Gerbes
are stacks fibered in groupoids that are locally non-empty and connected in
their fibers. The classical classification of gerbes is by H^2 of the base.

## Main results

- `descent_effective`: on a cover whose members all meet, descent data for a torsor is
  trivial
- `Cocycle.category`, `Cocycle.gerbe`: the category of a gerbe, with its groupoid structure
  and its functor to the base, for which every morphism of the base has a cartesian lift
- `splitting_iff`: a gerbe has a global section exactly if its cocycle is a coboundary
- `gerbes_classified_by_H2`: two gerbes are equivalent exactly if they have the same class
- `cyclicFour_not_split`: the group of order 4 gives a gerbe over the group of order 2 that
  is not trivial

## References

- Giraud, "Cohomologie non abelienne"
- Laumon and Moret-Bailly, "Champs algebriques"
- Brylinski, "Loop spaces, characteristic classes and geometric quantization"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace StacksAndGerbes

universe u v

/-! ## Categories -/

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- A category. -/
structure Category where
  /-- The objects. -/
  Obj : Type u
  /-- The morphisms. -/
  Hom : Obj → Obj → Type v
  /-- The identities. -/
  id : (a : Obj) → Hom a a
  /-- Composition. -/
  comp : {a b c : Obj} → Hom a b → Hom b c → Hom a c
  /-- The identity is neutral on the left. -/
  id_left : ∀ {a b} (f : Hom a b), Path (comp (id a) f) f
  /-- The identity is neutral on the right. -/
  id_right : ∀ {a b} (f : Hom a b), Path (comp f (id b)) f
  /-- Composition is associative. -/
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    Path (comp (comp f g) h) (comp f (comp g h))

/-- Inverses in a category. -/
structure GroupoidStructure (C : Category.{u, v}) where
  /-- The inverse. -/
  inv : {a b : C.Obj} → C.Hom a b → C.Hom b a
  /-- It is a left inverse. -/
  left_inv : ∀ {a b} (f : C.Hom a b), Path (C.comp (inv f) f) (C.id b)
  /-- It is a right inverse. -/
  right_inv : ∀ {a b} (f : C.Hom a b), Path (C.comp f (inv f)) (C.id a)

/-- The category with one object of a group. -/
noncomputable def classifying (G : Type v) [Group G] : Category.{0, v} where
  Obj := Unit
  Hom := fun _ _ => G
  id := fun _ => 1
  comp := fun f g => f * g
  id_left := fun f => Path.stepChain (one_mul f)
  id_right := fun f => Path.stepChain (mul_one f)
  assoc := fun f g h => Path.stepChain (mul_assoc f g h)

/-! ## Descent for torsors -/

/-- Descent data for a torsor under a group, on a cover whose members all meet. -/
structure DescentData (ι : Type u) (G : Type v) [Group G] where
  /-- The gluing maps. -/
  glue : ι → ι → G
  /-- The cocycle condition. -/
  cocycle : ∀ i j k, Path (glue i j * glue j k) (glue i k)

/-- Gluing a member with itself does nothing. -/
theorem DescentData.glue_self {ι : Type u} {G : Type v} [Group G] (D : DescentData ι G)
    (i : ι) : D.glue i i = 1 :=
  mul_eq_left.1 (D.cocycle i i i).toEq

/-- Descent is effective: the gluing maps come from a change of the local sections. -/
theorem descent_effective {ι : Type u} {G : Type v} [Group G] (D : DescentData ι G) (i₀ : ι) :
    ∃ h : ι → G, ∀ i j, D.glue i j = (h i)⁻¹ * h j :=
  ⟨D.glue i₀, fun i j => by rw [← (D.cocycle i₀ i j).toEq, inv_mul_cancel_left]⟩

/-- Without the cocycle condition it isn't: maps with `g₀₁ = g₁₀ = 1` and `g₀₀ = -1` don't
come from local sections. -/
theorem cocycle_needed : ¬ ∃ h : Bool → ℤˣ, ∀ i j,
    (if i = false ∧ j = false then (-1 : ℤˣ) else 1) = (h i)⁻¹ * h j := by
  rintro ⟨h, hh⟩
  have h1 := hh false false
  rw [inv_mul_cancel] at h1
  exact absurd h1 (by decide)

/-! ## Gerbes -/

section Gerbes

variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]

/-- A 2-cocycle of a group with values in an abelian group, on which the group acts
trivially.  It describes a gerbe over the classifying space with the band `A`. -/
structure Cocycle (G : Type u) [Group G] (A : Type v) [AddCommGroup A] where
  /-- The values. -/
  val : G → G → A
  /-- The cocycle condition. -/
  cocycle : ∀ g h k, Path (val g h + val (g * h) k) (val h k + val g (h * k))
  /-- It is normalised on the left. -/
  one_left : ∀ g, Path (val 1 g) 0
  /-- It is normalised on the right. -/
  one_right : ∀ g, Path (val g 1) 0

/-- The category of the gerbe: a morphism is a group element with an element of the band. -/
noncomputable def Cocycle.category (c : Cocycle G A) : Category.{0, max u v} where
  Obj := Unit
  Hom := fun _ _ => G × A
  id := fun _ => (1, 0)
  comp := fun f g => (f.1 * g.1, f.2 + g.2 + c.val f.1 g.1)
  id_left := fun f => Path.stepChain (Prod.ext (one_mul f.1) (by
    show 0 + f.2 + c.val 1 f.1 = f.2
    rw [(c.one_left f.1).toEq, zero_add, add_zero]))
  id_right := fun f => Path.stepChain (Prod.ext (mul_one f.1) (by
    show f.2 + 0 + c.val f.1 1 = f.2
    rw [(c.one_right f.1).toEq, add_zero, add_zero]))
  assoc := fun f g h => Path.stepChain (Prod.ext (mul_assoc f.1 g.1 h.1) (by
    show f.2 + g.2 + c.val f.1 g.1 + h.2 + c.val (f.1 * g.1) h.1 =
      f.2 + (g.2 + h.2 + c.val g.1 h.1) + c.val f.1 (g.1 * h.1)
    have e := (c.cocycle f.1 g.1 h.1).toEq
    calc f.2 + g.2 + c.val f.1 g.1 + h.2 + c.val (f.1 * g.1) h.1
        = f.2 + g.2 + h.2 + (c.val f.1 g.1 + c.val (f.1 * g.1) h.1) := by abel
      _ = f.2 + g.2 + h.2 + (c.val g.1 h.1 + c.val f.1 (g.1 * h.1)) := by rw [e]
      _ = _ := by abel))

/-- The values at inverse elements agree. -/
theorem Cocycle.val_inv (c : Cocycle G A) (g : G) : c.val g⁻¹ g = c.val g g⁻¹ := by
  have e := (c.cocycle g g⁻¹ g).toEq
  rw [mul_inv_cancel, inv_mul_cancel, (c.one_left g).toEq, (c.one_right g).toEq, add_zero,
    add_zero] at e
  exact e.symm

/-- The category is a groupoid. -/
noncomputable def Cocycle.groupoid (c : Cocycle G A) : GroupoidStructure c.category where
  inv := fun f : G × A => (f.1⁻¹, -f.2 - c.val f.1 f.1⁻¹)
  left_inv := fun f : G × A => Path.stepChain (Prod.ext (inv_mul_cancel f.1) (by
    show -f.2 - c.val f.1 f.1⁻¹ + f.2 + c.val f.1⁻¹ f.1 = 0
    rw [c.val_inv]
    abel))
  right_inv := fun f : G × A => Path.stepChain (Prod.ext (mul_inv_cancel f.1) (by
    show f.2 + (-f.2 - c.val f.1 f.1⁻¹) + c.val f.1 f.1⁻¹ = 0
    abel))

/-- A category with a functor to a base category. -/
structure CategoryOver (C : Category.{0, u}) where
  /-- The total category. -/
  total : Category.{0, max u v}
  /-- The functor on objects. -/
  proj_obj : total.Obj → C.Obj
  /-- The functor on morphisms. -/
  proj_hom : {a b : total.Obj} → total.Hom a b → C.Hom (proj_obj a) (proj_obj b)
  /-- It keeps identities. -/
  proj_id : ∀ a, Path (proj_hom (total.id a)) (C.id (proj_obj a))
  /-- It keeps compositions. -/
  proj_comp : ∀ {a b c} (f : total.Hom a b) (g : total.Hom b c),
    Path (proj_hom (total.comp f g)) (C.comp (proj_hom f) (proj_hom g))

/-- A morphism `e : a ⟶ b` is cartesian if every morphism `g : d ⟶ b` factors through it in
exactly one way over each factorisation of its image in the base. -/
def CategoryOver.IsCartesian {C : Category.{0, u}} (E : CategoryOver.{u, v} C) {a b : E.total.Obj}
    (e : E.total.Hom a b) : Prop :=
  ∀ {d : E.total.Obj} (g : E.total.Hom d b) (h : C.Hom (E.proj_obj d) (E.proj_obj a)),
    C.comp h (E.proj_hom e) = E.proj_hom g →
    ∃ k : E.total.Hom d a, (E.proj_hom k = h ∧ E.total.comp k e = g) ∧
      ∀ k' : E.total.Hom d a, E.proj_hom k' = h → E.total.comp k' e = g → k' = k

/-- A fibered category: a morphism of the base with a chosen object over its target has a
cartesian lift.  The object over the source is part of the lift. -/
structure FiberedCategory (C : Category.{0, u}) extends CategoryOver.{u, v} C where
  /-- Morphisms can be lifted. -/
  lift : ∀ (b : total.Obj) {x : C.Obj} (f : C.Hom x (proj_obj b)),
    ∃ (a : total.Obj) (e : total.Hom a b),
      (⟨proj_obj a, proj_hom e⟩ : (y : C.Obj) × C.Hom y (proj_obj b)) = ⟨x, f⟩ ∧
        toCategoryOver.IsCartesian e

/-- The gerbe over the classifying space of the group. -/
noncomputable def Cocycle.gerbe (c : Cocycle G A) : FiberedCategory.{u, v} (classifying G) where
  total := c.category
  proj_obj := fun _ => ()
  proj_hom := fun f : G × A => f.1
  proj_id := fun _ => Path.refl _
  proj_comp := fun _ _ => Path.refl _
  lift := fun _ _ f => ⟨(), ((f, 0) : G × A), rfl, fun {_} g h hg => by
    refine ⟨((h, g.2 - c.val h f) : G × A), ⟨rfl, Prod.ext hg ?_⟩, fun k' hk hc => ?_⟩
    · show g.2 - c.val h f + 0 + c.val h f = g.2
      rw [add_zero, sub_add_cancel]
    · have h1 : k'.1 = h := hk
      have h2 : k'.2 + 0 + c.val k'.1 f = g.2 := _root_.congrArg Prod.snd hc
      refine Prod.ext h1 ?_
      show k'.2 = g.2 - c.val h f
      rw [← h2, h1, add_zero, add_sub_cancel_right]⟩

/-- A global section of the gerbe: a functor from the base that is a section of the
projection. -/
structure Splitting (c : Cocycle G A) where
  /-- The band component of the section. -/
  section' : G → A
  /-- The section respects composition. -/
  split_comp : ∀ g h, Path (section' g + section' h + c.val g h) (section' (g * h))

/-- Two cocycles that differ by a coboundary. -/
def Cohomologous (c d : Cocycle G A) : Prop :=
  ∃ b : G → A, ∀ g h, d.val g h = c.val g h + (b g + b h - b (g * h))

/-- This is an equivalence relation. -/
def cohomologousSetoid (G : Type u) [Group G] (A : Type v) [AddCommGroup A] :
    Setoid (Cocycle G A) where
  r := Cohomologous
  iseqv :=
    { refl := fun c => ⟨fun _ => 0, fun g h => by simp⟩
      symm := fun ⟨b, hb⟩ => ⟨fun g => -b g, fun g h => by
        rw [hb]
        beta_reduce
        abel⟩
      trans := fun ⟨b, hb⟩ ⟨b', hb'⟩ => ⟨fun g => b g + b' g, fun g h => by
        rw [hb', hb]
        beta_reduce
        abel⟩ }

/-- The second cohomology group, as a set of classes. -/
def H2 (G : Type u) [Group G] (A : Type v) [AddCommGroup A] : Type (max u v) :=
  Quotient (cohomologousSetoid G A)

/-- The class of a gerbe. -/
def gerbe_class (c : Cocycle G A) : H2 G A :=
  Quotient.mk (cohomologousSetoid G A) c

/-- The trivial gerbe. -/
noncomputable def trivialCocycle (G : Type u) [Group G] (A : Type v) [AddCommGroup A] :
    Cocycle G A where
  val := fun _ _ => 0
  cocycle := fun _ _ _ => Path.refl _
  one_left := fun _ => Path.refl _
  one_right := fun _ => Path.refl _

/-- A gerbe has a global section exactly if its class is that of the trivial gerbe. -/
theorem splitting_iff (c : Cocycle G A) :
    Nonempty (Splitting c) ↔ gerbe_class c = gerbe_class (trivialCocycle G A) := by
  constructor
  · rintro ⟨s⟩
    refine Quotient.sound ⟨s.section', fun g h => ?_⟩
    show (0 : A) = _
    rw [← (s.split_comp g h).toEq]
    abel
  · intro h
    obtain ⟨b, hb⟩ : Cohomologous c (trivialCocycle G A) := Quotient.exact h
    refine ⟨⟨b, fun g h => Path.stepChain ?_⟩⟩
    have e : (0 : A) = c.val g h + (b g + b h - b (g * h)) := hb g h
    calc b g + b h + c.val g h = c.val g h + (b g + b h - b (g * h)) + b (g * h) := by abel
      _ = b (g * h) := by rw [← e, zero_add]

/-- An equivalence of gerbes: a functor over the base that is the identity on the band. -/
structure GerbeEquivalence (c d : Cocycle G A) where
  /-- The functor on morphisms. -/
  map : G × A → G × A
  /-- It lies over the base. -/
  over_base : ∀ f, Path (map f).1 f.1
  /-- It commutes with the band. -/
  band : ∀ g a, Path (map (g, a)).2 ((map (g, 0)).2 + a)
  /-- It respects composition. -/
  map_comp : ∀ f g, Path (map (c.category.comp (a := ()) (b := ()) (c := ()) f g))
    (d.category.comp (a := ()) (b := ()) (c := ()) (map f) (map g))

/-- Two gerbes are equivalent exactly if they have the same class. -/
theorem gerbes_classified_by_H2 (c d : Cocycle G A) :
    Nonempty (GerbeEquivalence c d) ↔ gerbe_class c = gerbe_class d := by
  constructor
  · rintro ⟨F⟩
    refine Quotient.sound ⟨fun g => -(F.map (g, 0)).2, fun g h => ?_⟩
    have e : F.map (g * h, 0 + 0 + c.val g h) =
        ((F.map (g, 0)).1 * (F.map (h, 0)).1,
          (F.map (g, 0)).2 + (F.map (h, 0)).2 + d.val (F.map (g, 0)).1 (F.map (h, 0)).1) :=
      (F.map_comp (g, 0) (h, 0)).toEq
    have e2 := _root_.congrArg Prod.snd e
    rw [(F.band (g * h) _).toEq, (F.over_base (g, 0)).toEq, (F.over_base (h, 0)).toEq] at e2
    have e3 : (F.map (g * h, 0)).2 + (0 + 0 + c.val g h) =
        (F.map (g, 0)).2 + (F.map (h, 0)).2 + d.val g h := e2
    calc d.val g h = (F.map (g, 0)).2 + (F.map (h, 0)).2 + d.val g h -
          ((F.map (g, 0)).2 + (F.map (h, 0)).2) := by abel
      _ = (F.map (g * h, 0)).2 + (0 + 0 + c.val g h) -
          ((F.map (g, 0)).2 + (F.map (h, 0)).2) := by rw [e3]
      _ = _ := by
          beta_reduce
          abel
  · intro h
    obtain ⟨b, hb⟩ : Cohomologous c d := Quotient.exact h
    refine ⟨⟨fun f => (f.1, f.2 - b f.1), fun _ => Path.refl _, fun g a => Path.stepChain ?_,
      fun f g => Path.stepChain (Prod.ext rfl ?_)⟩⟩
    · show a - b g = 0 - b g + a
      abel
    · show f.2 + g.2 + c.val f.1 g.1 - b (f.1 * g.1) =
        f.2 - b f.1 + (g.2 - b g.1) + d.val f.1 g.1
      rw [hb]
      abel

end Gerbes

/-! ## The group of order four -/

/-- The cocycle of the extension of the group of order 2 by itself with the cyclic group of
order 4: it is 1 where both arguments are the generator. -/
noncomputable def cyclicFour : Cocycle ℤˣ (ZMod 2) where
  val := fun g h => if g = -1 ∧ h = -1 then 1 else 0
  cocycle := fun g h k => Path.stepChain (by
    revert g h k
    decide)
  one_left := fun g => Path.stepChain (by
    revert g
    decide)
  one_right := fun g => Path.stepChain (by
    revert g
    decide)

/-- It has no section, because the generator lifts only to elements of order 4. -/
theorem cyclicFour_not_split : IsEmpty (Splitting cyclicFour) := by
  constructor
  intro s
  have h1 := (s.split_comp 1 1).toEq
  have h2 := (s.split_comp (-1) (-1)).toEq
  have e1 : cyclicFour.val 1 1 = 0 := by decide +kernel
  have e2 : cyclicFour.val (-1) (-1) = 1 := by decide +kernel
  rw [e1, mul_one, add_zero] at h1
  rw [e2, show (-1 : ℤˣ) * -1 = 1 by decide] at h2
  have h3 : ∀ x y : ZMod 2, x + x = x → y + y + 1 = x → False := by decide
  exact h3 _ _ h1 h2

/-- So there are at least two classes. -/
theorem h2_nontrivial :
    gerbe_class cyclicFour ≠ gerbe_class (trivialCocycle ℤˣ (ZMod 2)) := by
  intro h
  obtain ⟨s⟩ := (splitting_iff cyclicFour).2 h
  exact cyclicFour_not_split.false s

end StacksAndGerbes
end Topology
end Path
end ComputationalPaths
