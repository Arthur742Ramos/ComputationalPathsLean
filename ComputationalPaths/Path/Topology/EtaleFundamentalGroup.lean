/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Data.Finite.Sum
import Mathlib.SetTheory.Cardinal.Finite
import ComputationalPaths.Path.Basic.Core

/-!
# Finite covers, their fiber functor, and profinite completion

A scheme is modelled here by its set of points, and a finite étale cover by a function with finite
fibers. What this gives is the theory of finite covers of a discrete space.

## Main results

- `geometricFiberFunctor`: the fiber over a point, as a functor on covers
- `degree_sum`, `degree_product`: the degree of a disjoint union and of a fiber product
- `no_hom_to_half_cover`: two covers of two points without a morphism between them
- `GrothendieckPi1`: the endomorphisms of the fiber functor, which is Grothendieck's definition
- `grothendieckPi1_trivial`, `grothendieckPi1_eq_one`: every endomorphism acts as the identity, so
  there is only one. A set has no nontrivial connected covers, so the model can't show an étale
  fundamental group
- `profiniteCompletion`: every group has a profinite completion, from Mathlib
- `ComparisonWithTopologicalPi1`: the statement that a group is the profinite completion of a
  topological fundamental group. `comparison_unique` shows that it determines the group

## Not formalized

Étale morphisms of schemes, the tame fundamental group, and the comparison theorem itself.

## References

- Grothendieck, SGA 1
- Milne, "Etale Cohomology"
- Szamuely, "Galois Groups and Fundamental Groups"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace EtaleFundamentalGroup

universe u v

/-! ## Schemes and geometric points -/

/-- A scheme, recorded by its points only. -/
structure Scheme where
  /-- The points. -/
  carrier : Type u

/-- A point of a scheme. -/
structure GeometricPoint (X : Scheme.{u}) where
  /-- The point. -/
  point : X.carrier

/-! ## Finite covers -/

/-- A cover with finite fibers. -/
structure FiniteEtaleCover (X : Scheme.{u}) where
  /-- Points of the cover. -/
  carrier : Type u
  /-- The projection. -/
  map : carrier → X.carrier
  /-- The fibers are finite. -/
  finite : ∀ x, Finite { y // map y = x }

/-- A morphism of covers. -/
structure EtaleCoverHom {X : Scheme.{u}} (Y Z : FiniteEtaleCover X) where
  /-- The function on points. -/
  toFun : Y.carrier → Z.carrier
  /-- It lies over the base. -/
  comm : ∀ y, Path (Z.map (toFun y)) (Y.map y)

/-- The identity. -/
noncomputable def coverId {X : Scheme.{u}} (Y : FiniteEtaleCover X) : EtaleCoverHom Y Y :=
  { toFun := fun y => y, comm := fun _ => Path.refl _ }

/-- Composition. -/
noncomputable def coverComp {X : Scheme.{u}} {Y Z W : FiniteEtaleCover X}
    (f : EtaleCoverHom Y Z) (g : EtaleCoverHom Z W) : EtaleCoverHom Y W :=
  { toFun := fun y => g.toFun (f.toFun y)
    comm := fun y => Path.trans (g.comm (f.toFun y)) (f.comm y) }

/-! ## The fiber functor -/

/-- The fiber of a cover over a point. -/
def fiber {X : Scheme.{u}} (x : GeometricPoint X) (Y : FiniteEtaleCover X) : Type u :=
  { y : Y.carrier // Y.map y = x.point }

instance {X : Scheme.{u}} (x : GeometricPoint X) (Y : FiniteEtaleCover X) : Finite (fiber x Y) :=
  Y.finite x.point

/-- A functor from finite covers to types. -/
structure FiberFunctor (X : Scheme.{u}) (x : GeometricPoint X) where
  /-- Action on covers. -/
  onObj : FiniteEtaleCover X → Type u
  /-- Action on morphisms. -/
  onHom : {Y Z : FiniteEtaleCover X} → EtaleCoverHom Y Z → onObj Y → onObj Z
  /-- Identities. -/
  map_id : ∀ (Y : FiniteEtaleCover X) (y : onObj Y), onHom (coverId Y) y = y
  /-- Composites. -/
  map_comp : ∀ {Y Z W : FiniteEtaleCover X} (f : EtaleCoverHom Y Z) (g : EtaleCoverHom Z W)
    (y : onObj Y), onHom (coverComp f g) y = onHom g (onHom f y)

/-- The fiber over a point as a functor. -/
noncomputable def geometricFiberFunctor (X : Scheme.{u}) (x : GeometricPoint X) :
    FiberFunctor X x :=
  { onObj := fiber x
    onHom := fun {_ _} f y => ⟨f.toFun y.1, (f.comm y.1).toEq.trans y.2⟩
    map_id := fun _ _ => rfl
    map_comp := fun _ _ _ => rfl }

/-- The action of a morphism on fibers. -/
noncomputable abbrev fiberMap {X : Scheme.{u}} (x : GeometricPoint X) {Y Z : FiniteEtaleCover X}
    (f : EtaleCoverHom Y Z) : fiber x Y → fiber x Z :=
  (geometricFiberFunctor X x).onHom f

/-- A path between two base points moves the fibers. -/
def specialize {X : Scheme.{u}} {x y : GeometricPoint X} (p : Path x.point y.point)
    (Y : FiniteEtaleCover X) : fiber x Y ≃ fiber y Y where
  toFun a := ⟨a.1, a.2.trans p.toEq⟩
  invFun b := ⟨b.1, b.2.trans p.toEq.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## Degrees -/

/-- The number of points over `x`. -/
noncomputable def degree {X : Scheme.{u}} (x : GeometricPoint X) (Y : FiniteEtaleCover X) : Nat :=
  Nat.card (fiber x Y)

/-- The disjoint union of two covers. -/
def coverSum {X : Scheme.{u}} (Y Z : FiniteEtaleCover X) : FiniteEtaleCover X where
  carrier := Y.carrier ⊕ Z.carrier
  map := Sum.elim Y.map Z.map
  finite x := by
    have := Y.finite x
    have := Z.finite x
    exact Finite.of_equiv ({ y // Y.map y = x } ⊕ { z // Z.map z = x })
      (Equiv.subtypeSum (p := fun a => Sum.elim Y.map Z.map a = x)).symm

/-- The fiber product of two covers. -/
def coverProduct {X : Scheme.{u}} (Y Z : FiniteEtaleCover X) : FiniteEtaleCover X where
  carrier := { a : Y.carrier × Z.carrier // Y.map a.1 = Z.map a.2 }
  map a := Y.map a.1.1
  finite x := by
    have := Y.finite x
    have := Z.finite x
    refine Finite.of_injective
      (fun a => ((⟨a.1.1.1, a.2⟩, ⟨a.1.1.2, a.1.2.symm.trans a.2⟩) :
        { y // Y.map y = x } × { z // Z.map z = x })) ?_
    rintro ⟨⟨⟨y, z⟩, h⟩, hx⟩ ⟨⟨⟨y', z'⟩, h'⟩, hx'⟩ e
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rfl

/-- The degree of a disjoint union is the sum of the degrees. -/
noncomputable def degree_sum {X : Scheme.{u}} (x : GeometricPoint X) (Y Z : FiniteEtaleCover X) :
    Path (degree x (coverSum Y Z)) (degree x Y + degree x Z) :=
  Path.stepChain <|
    (Nat.card_congr (Equiv.subtypeSum (p := fun a => Sum.elim Y.map Z.map a = x.point))).trans
      (Nat.card_sum (α := fiber x Y) (β := fiber x Z))

/-- The degree of a fiber product is the product of the degrees. -/
noncomputable def degree_product {X : Scheme.{u}} (x : GeometricPoint X)
    (Y Z : FiniteEtaleCover X) :
    Path (degree x (coverProduct Y Z)) (degree x Y * degree x Z) :=
  Path.stepChain <| (Nat.card_congr
    { toFun := fun a => (⟨a.1.1.1, a.2⟩, ⟨a.1.1.2, a.1.2.symm.trans a.2⟩)
      invFun := fun b => ⟨⟨(b.1.1, b.2.1), b.1.2.trans b.2.2.symm⟩, b.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans
    (Nat.card_prod (fiber x Y) (fiber x Z))

/-! ## Two covers of two points -/

/-- The scheme with two points. -/
def twoPoints : Scheme.{0} := ⟨Bool⟩

/-- The identity cover. -/
def fullCover : FiniteEtaleCover twoPoints :=
  ⟨Bool, fun b => b, fun x => Subtype.finite (α := Bool) (p := fun b => b = x)⟩

/-- A cover with one point over `true` and none over `false`. -/
def halfCover : FiniteEtaleCover twoPoints :=
  ⟨Unit, fun _ => true, fun x => Subtype.finite (α := Unit) (p := fun _ => true = x)⟩

/-- The half cover maps to the full one. -/
noncomputable def halfToFull : EtaleCoverHom halfCover fullCover :=
  ⟨fun _ => true, fun _ => Path.refl true⟩

/-- There is no morphism the other way, because the fiber over `false` would have no image. -/
theorem no_hom_to_half_cover : ¬ Nonempty (EtaleCoverHom fullCover halfCover) := by
  rintro ⟨f⟩
  exact Bool.noConfusion ((f.comm false).toEq : true = false)

/-- The degrees of the half cover are one and zero, so it is not of constant degree. -/
theorem halfCover_degree :
    degree (X := twoPoints) ⟨true⟩ halfCover = 1 ∧
      degree (X := twoPoints) ⟨false⟩ halfCover = 0 := by
  constructor
  · exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext rfl⟩, ⟨⟨(), rfl⟩⟩⟩
  · have : IsEmpty (fiber (X := twoPoints) ⟨false⟩ halfCover) :=
      ⟨fun y => Bool.noConfusion (y.2 : true = false)⟩
    exact Nat.card_of_isEmpty

/-! ## Endomorphisms of the fiber functor -/

/-- Grothendieck's fundamental group: the natural endomorphisms of the fiber functor. Naturality is
a property, not a choice of paths, so an element is determined by its action. -/
structure GrothendieckPi1 (X : Scheme.{u}) (x : GeometricPoint X) where
  /-- The action on each fiber. -/
  act : (Y : FiniteEtaleCover X) → fiber x Y → fiber x Y
  /-- It commutes with morphisms of covers. -/
  natural : ∀ {Y Z : FiniteEtaleCover X} (f : EtaleCoverHom Y Z) (y : fiber x Y),
    Nonempty (Path (act Z (fiberMap x f y)) (fiberMap x f (act Y y)))

/-- Two elements with the same action are equal. -/
theorem GrothendieckPi1.ext {X : Scheme.{u}} {x : GeometricPoint X} {g h : GrothendieckPi1 X x}
    (e : ∀ (Y : FiniteEtaleCover X) (y : fiber x Y), g.act Y y = h.act Y y) : g = h := by
  cases g
  cases h
  congr
  funext Y y
  exact e Y y

/-- Shorthand for the étale fundamental group. -/
abbrev EtalePi1 (X : Scheme.{u}) (x : GeometricPoint X) :=
  GrothendieckPi1 X x

/-- The identity. -/
noncomputable def GrothendieckPi1.one (X : Scheme.{u}) (x : GeometricPoint X) :
    GrothendieckPi1 X x :=
  ⟨fun _ y => y, fun _ _ => ⟨Path.refl _⟩⟩

/-- Composition. -/
noncomputable def GrothendieckPi1.mul {X : Scheme.{u}} {x : GeometricPoint X}
    (g h : GrothendieckPi1 X x) : GrothendieckPi1 X x :=
  ⟨fun Y y => g.act Y (h.act Y y), fun f y =>
    (h.natural f y).elim fun p => (g.natural f (h.act _ y)).elim fun q =>
      ⟨Path.trans (Path.congrArg (g.act _) p) q⟩⟩

/-- The cover with one point, over `x`. -/
def pointCover {X : Scheme.{u}} (x : GeometricPoint X) : FiniteEtaleCover X :=
  ⟨PUnit.{u + 1}, fun _ => x.point,
    fun a => Subtype.finite (α := PUnit.{u + 1}) (p := fun _ => x.point = a)⟩

/-- A point of a fiber is a morphism from the cover with one point. -/
noncomputable def pointHom {X : Scheme.{u}} {x : GeometricPoint X} {Y : FiniteEtaleCover X}
    (y : fiber x Y) : EtaleCoverHom (pointCover x) Y :=
  ⟨fun _ => y.1, fun _ => Path.stepChain y.2⟩

/-- Every element of the fundamental group acts as the identity. -/
theorem grothendieckPi1_trivial {X : Scheme.{u}} {x : GeometricPoint X} (g : GrothendieckPi1 X x)
    (Y : FiniteEtaleCover X) (y : fiber x Y) : g.act Y y = y := by
  obtain ⟨p⟩ := g.natural (pointHom y) ⟨PUnit.unit, rfl⟩
  exact p.toEq

/-- Every element of the fundamental group is the identity. -/
theorem grothendieckPi1_eq_one {X : Scheme.{u}} {x : GeometricPoint X} (g : GrothendieckPi1 X x) :
    g = GrothendieckPi1.one X x :=
  GrothendieckPi1.ext fun Y y => grothendieckPi1_trivial g Y y

/-- The fundamental group has exactly one element. -/
noncomputable instance {X : Scheme.{u}} {x : GeometricPoint X} : Unique (GrothendieckPi1 X x) where
  default := GrothendieckPi1.one X x
  uniq := grothendieckPi1_eq_one

/-- Naturality is what forces this: exchanging the two points of a trivial double cover of the
point is not part of any natural family. -/
theorem swap_not_natural :
    ¬ ∃ g : GrothendieckPi1 (⟨Unit⟩ : Scheme.{0}) ⟨()⟩,
      (g.act ⟨Bool, fun _ => (), fun _ => inferInstance⟩ ⟨true, rfl⟩).1 = false := by
  rintro ⟨g, h⟩
  exact Bool.noConfusion
    ((_root_.congrArg Subtype.val (grothendieckPi1_trivial g _ _)).symm.trans h : true = false)

/-! ## Groupoids over the points -/

/-- A groupoid whose objects are the points of a scheme. -/
structure EtalePathGroupoid (X : Scheme.{u}) where
  /-- Morphisms between points. -/
  Hom : GeometricPoint X → GeometricPoint X → Type v
  /-- Identities. -/
  id : (x : GeometricPoint X) → Hom x x
  /-- Composition. -/
  comp : {x y z : GeometricPoint X} → Hom x y → Hom y z → Hom x z
  /-- Inverses. -/
  inv : {x y : GeometricPoint X} → Hom x y → Hom y x
  /-- Left unit. -/
  id_left : ∀ {x y} (f : Hom x y), Path (comp (id x) f) f
  /-- Right unit. -/
  id_right : ∀ {x y} (f : Hom x y), Path (comp f (id y)) f
  /-- Associativity. -/
  assoc : ∀ {x y z w} (f : Hom x y) (g : Hom y z) (h : Hom z w),
    Path (comp (comp f g) h) (comp f (comp g h))
  /-- Inverses cancel. -/
  inv_right : ∀ {x y} (f : Hom x y), Path (comp f (inv f)) (id x)

/-- The groupoid of bijections between the fibers of one cover. -/
noncomputable def fiberGroupoid {X : Scheme.{u}} (Y : FiniteEtaleCover X) :
    EtalePathGroupoid.{u, u} X where
  Hom x y := fiber x Y ≃ fiber y Y
  id _ := Equiv.refl _
  comp f g := f.trans g
  inv f := f.symm
  id_left _ := Path.refl _
  id_right _ := Path.refl _
  assoc _ _ _ := Path.refl _
  inv_right f := Path.stepChain f.self_trans_symm

/-- In the groupoid of the half cover the two points are not joined. -/
theorem halfCover_not_joined : IsEmpty ((fiberGroupoid halfCover).Hom ⟨true⟩ ⟨false⟩) :=
  ⟨fun e =>
    let e' : fiber (X := twoPoints) ⟨true⟩ halfCover ≃ fiber (X := twoPoints) ⟨false⟩ halfCover := e
    Bool.noConfusion ((e' ⟨(), rfl⟩).2 : true = false)⟩

/-! ## Profinite completion -/

/-- A profinite completion: every homomorphism to a profinite group factors in one way through a
continuous homomorphism. -/
structure ProfiniteCompletion (G : Type u) [Group G] where
  /-- The profinite group. -/
  profinite : ProfiniteGrp.{u}
  /-- The canonical homomorphism. -/
  repr : G →* profinite
  /-- The universal property. -/
  universal : ∀ (Q : ProfiniteGrp.{u}) (f : G →* Q),
    ∃! φ : profinite →ₜ* Q, ∀ g, φ (repr g) = f g

open CategoryTheory in
/-- Every group has a profinite completion. -/
noncomputable def profiniteCompletion (G : Type u) [Group G] : ProfiniteCompletion G where
  profinite := ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)
  repr := (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom
  universal Q f := by
    have h := ProfiniteGrp.ProfiniteCompletion.lift_eta (P := Q) (GrpCat.ofHom f)
    refine ⟨(ProfiniteGrp.ProfiniteCompletion.lift (P := Q) (GrpCat.ofHom f)).hom, fun g => ?_, ?_⟩
    · exact ConcreteCategory.congr_hom h g
    · intro φ hφ
      have := ProfiniteGrp.ProfiniteCompletion.lift_unique (P := Q) (ProfiniteGrp.ofHom φ)
        (ProfiniteGrp.ProfiniteCompletion.lift (P := Q) (GrpCat.ofHom f)) (by
          rw [h]
          ext g
          exact hφ g)
      exact _root_.congrArg ProfiniteGrp.Hom.hom this

/-- The canonical map to the completion from Mathlib is injective exactly if the group is
residually finite. -/
theorem profiniteCompletion_injective_iff (G : Type u) [Group G] :
    Function.Injective (profiniteCompletion G).repr ↔ Group.ResiduallyFinite G :=
  ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite (GrpCat.of G)

/-! ## Comparison with a topological fundamental group -/

/-- The conclusion of the comparison theorem for a complex variety with topological fundamental
group `π`: the étale fundamental group is the profinite completion of `π`. -/
abbrev ComparisonWithTopologicalPi1 (π : Type u) [Group π] := ProfiniteCompletion π

/-- Two groups that satisfy the comparison for the same `π` have continuous homomorphisms in both
directions that are inverse to each other. -/
theorem comparison_unique {π : Type u} [Group π] (C D : ComparisonWithTopologicalPi1 π) :
    ∃ (φ : C.profinite →ₜ* D.profinite) (ψ : D.profinite →ₜ* C.profinite),
      (∀ c, Nonempty (Path (ψ (φ c)) c)) ∧ ∀ d, Nonempty (Path (φ (ψ d)) d) := by
  obtain ⟨φ, hφ, -⟩ := C.universal D.profinite D.repr
  obtain ⟨ψ, hψ, -⟩ := D.universal C.profinite C.repr
  refine ⟨φ, ψ, fun c => ⟨Path.stepChain ?_⟩, fun d => ⟨Path.stepChain ?_⟩⟩
  · have h := (C.universal C.profinite C.repr).unique (y₁ := ψ.comp φ)
      (y₂ := ContinuousMonoidHom.id _) (fun g => (_root_.congrArg ψ (hφ g)).trans (hψ g))
      fun _ => rfl
    exact DFunLike.congr_fun h c
  · have h := (D.universal D.profinite D.repr).unique (y₁ := φ.comp ψ)
      (y₂ := ContinuousMonoidHom.id _) (fun g => (_root_.congrArg φ (hψ g)).trans (hφ g))
      fun _ => rfl
    exact DFunLike.congr_fun h d

/-- If the completion has one element, every homomorphism to a profinite group is trivial. So a
point is not the completion of a group with a nontrivial finite quotient. -/
theorem trivial_completion {G : Type u} [Group G] (C : ProfiniteCompletion G)
    (hC : ∀ a b : C.profinite, a = b) (Q : ProfiniteGrp.{u}) (f : G →* Q) (g : G) : f g = 1 := by
  obtain ⟨φ, hφ, -⟩ := C.universal Q f
  rw [← hφ g, hC (C.repr g) 1, map_one]

end EtaleFundamentalGroup
end Topology
end Path
end ComputationalPaths
