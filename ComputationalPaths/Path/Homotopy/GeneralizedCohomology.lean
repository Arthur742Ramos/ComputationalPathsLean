/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.SuspensionLoop
import ComputationalPaths.Path.Homotopy.CofiberSequence
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs

/-!
# Generalized cohomology theories (computational paths)

A reduced cohomology theory, after Eilenberg-Steenrod: graded abelian groups `Hⁿ(X)`,
contravariant in pointed maps, with a natural isomorphism `Hⁿ⁺¹(ΣX) ≅ Hⁿ(X)`, exactness for
cofibre sequences and the wedge axiom.  Degrees are natural numbers.

The axioms need a notion of space with suspensions, cofibres and wedges.  This is a parameter,
`SpaceModel`.  Its default value is `pointedTypes`: pointed types without a topology.  Homotopic
maps are equal there, and the suspension of a pointed type is a point, so every theory on
pointed types is zero (`ReducedCohomologyTheory.eq_zero`).  Theories that are not zero live on
other models.  `cellWedges` is a small one: wedges of spheres, given by the pointed set of
their `m`-spheres for each `m`.  It carries ordinary cohomology and periodic theories.

## Key Results

- `PathSimpleEquiv`, `SpaceModel`, `ReducedCohomologyTheory`
- `ReducedCohomologyTheory.trivial`
- `ReducedCohomologyTheory.eq_zero`: on pointed types without a topology all groups vanish
- `homotopy_invariant`: there, pointwise homotopic maps induce the same map
- `cellCohomology`: a theory on wedges of spheres; `cellCohomology_sphere` computes it
- `no_shifted_suspension`: ordinary cohomology does not satisfy `Hⁿ(ΣX) ≅ Hⁿ⁺¹(X)`

## References

- Eilenberg and Steenrod, "Foundations of Algebraic Topology"
- Adams, "Stable Homotopy and Generalised Homology", Part III
- HoTT Book, Chapter 8
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace GeneralizedCohomology

open SuspensionLoop
open CofiberSequence

universe u v

/-! ## Path-valued equivalences -/

/-- Path-based equivalence structure. -/
structure PathSimpleEquiv (α : Type u) (β : Type u) where
  /-- Forward map. -/
  toFun : α → β
  /-- Inverse map. -/
  invFun : β → α
  /-- Left inverse law witnessed by a path. -/
  left_inv : ∀ x : α, Path (invFun (toFun x)) x
  /-- Right inverse law witnessed by a path. -/
  right_inv : ∀ y : β, Path (toFun (invFun y)) y

/-- Identity path equivalence. -/
noncomputable def pathSimpleEquivRefl (α : Type u) : PathSimpleEquiv α α :=
  { toFun := _root_.id
    invFun := _root_.id
    left_inv := fun x => Path.refl x
    right_inv := fun x => Path.refl x }

/-- Composition of path equivalences. -/
noncomputable def pathSimpleEquivComp {α β γ : Type u} (e : PathSimpleEquiv α β)
    (f : PathSimpleEquiv β γ) : PathSimpleEquiv α γ :=
  { toFun := fun x => f.toFun (e.toFun x)
    invFun := fun z => e.invFun (f.invFun z)
    left_inv := fun x =>
      Path.trans
        (Path.congrArg e.invFun (f.left_inv (e.toFun x)))
        (e.left_inv x)
    right_inv := fun z =>
      Path.trans
        (Path.congrArg f.toFun (e.right_inv (f.invFun z)))
        (f.right_inv z) }

/-! ## Models of spaces -/

/-- What the axioms of a cohomology theory need to know about spaces: a category with
suspensions, cofibres of maps and wedges.  The names are not axioms: that the operations are the
suspension, the cofibre and the wedge is meant, not required. -/
structure SpaceModel where
  /-- Pointed spaces. -/
  Obj : Type (u + 1)
  /-- Pointed maps. -/
  Hom : Obj → Obj → Type u
  /-- The identity. -/
  id : (X : Obj) → Hom X X
  /-- Composition: `comp g f` is `f` followed by `g`. -/
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  /-- Left unit law. -/
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  /-- Right unit law. -/
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  /-- Associativity. -/
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  /-- The suspension `ΣX`. -/
  susp : Obj → Obj
  /-- Suspension of maps. -/
  suspMap : {X Y : Obj} → Hom X Y → Hom (susp X) (susp Y)
  /-- The cofibre of a map. -/
  cofibre : {A X : Obj} → Hom A X → Obj
  /-- The inclusion of the target in the cofibre. -/
  cofibreIncl : {A X : Obj} → (f : Hom A X) → Hom X (cofibre f)
  /-- The wedge of a family. -/
  wedge : {I : Type u} → (I → Obj) → Obj
  /-- The inclusions into the wedge. -/
  wedgeIncl : {I : Type u} → (X : I → Obj) → (i : I) → Hom (X i) (wedge X)

/-! ### Pointed types -/

/-- The cofibre of a pointed map of types, with the cone point as basepoint. -/
noncomputable def cofibrePointed {A X : Pointed.{u}} (f : PointedMap A X) : Pointed.{u} where
  carrier := Cofiber f.toFun
  pt := Cofiber.basepoint f.toFun

/-- The inclusion of `X` in the cofibre of `f : A → X`. -/
noncomputable def cofibrePointedIncl {A X : Pointed.{u}} (f : PointedMap A X) :
    PointedMap X (cofibrePointed f) where
  toFun := Cofiber.inl f.toFun
  map_pt := by
    have h := (Cofiber.glue f.toFun A.pt).toEq
    rw [f.map_pt] at h
    exact h

/-- A pointed map that is constant on the image of `f` extends to the cofibre. -/
noncomputable def cofibreExtend {A X Y : Pointed.{u}} (f : PointedMap A X) (g : PointedMap X Y)
    (h : ∀ a, g.toFun (f.toFun a) = Y.pt) : PointedMap (cofibrePointed f) Y where
  toFun := Quot.lift
    (fun s => match s with
      | Sum.inl x => g.toFun x
      | Sum.inr _ => Y.pt)
    (by
      intro x y hxy
      cases hxy with
      | glue a => exact h a)
  map_pt := rfl

/-- The basepoints in a disjoint sum of pointed types are identified with one new point. -/
inductive WedgeRel {I : Type u} (X : I → Pointed.{u}) :
    Option (Σ i, (X i).carrier) → Option (Σ i, (X i).carrier) → Prop
  | base (i : I) : WedgeRel X (some ⟨i, (X i).pt⟩) none

/-- The wedge of a family of pointed types. -/
def wedgePointed {I : Type u} (X : I → Pointed.{u}) : Pointed.{u} where
  carrier := Quot (WedgeRel X)
  pt := Quot.mk _ none

/-- The inclusion of a summand. -/
def wedgePointedIncl {I : Type u} (X : I → Pointed.{u}) (i : I) :
    PointedMap (X i) (wedgePointed X) where
  toFun := fun x => Quot.mk _ (some ⟨i, x⟩)
  map_pt := Quot.sound (WedgeRel.base i)

/-- A family of pointed maps gives a pointed map out of the wedge. -/
def wedgeDesc {I : Type u} (X : I → Pointed.{u}) {Y : Pointed.{u}}
    (g : ∀ i, PointedMap (X i) Y) : PointedMap (wedgePointed X) Y where
  toFun := Quot.lift
    (fun s => match s with
      | some ⟨i, x⟩ => (g i).toFun x
      | none => Y.pt)
    (by
      intro x y hxy
      cases hxy with
      | base i => exact (g i).map_pt)
  map_pt := rfl

/-- The suspension of a pointed map: poles go to poles. -/
noncomputable def suspPointedMap {X Y : Pointed.{u}} (f : PointedMap X Y) :
    PointedMap (suspPointed X.carrier) (suspPointed Y.carrier) where
  toFun := Quot.lift
    (fun s => match s with
      | Sum.inl _ => Suspension.north
      | Sum.inr _ => Suspension.south)
    (by
      intro x y hxy
      cases hxy with
      | glue a => exact (Suspension.merid (f.toFun a)).toEq)
  map_pt := rfl

/-- Pointed types, with the quotients of the library as suspensions, cofibres and wedges. -/
@[reducible] noncomputable def pointedTypes : SpaceModel.{u} where
  Obj := Pointed.{u}
  Hom := PointedMap
  id := PointedMap.id
  comp := fun g f => PointedMap.comp g f
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl
  susp := fun X => suspPointed X.carrier
  suspMap := suspPointedMap
  cofibre := cofibrePointed
  cofibreIncl := cofibrePointedIncl
  wedge := wedgePointed
  wedgeIncl := wedgePointedIncl

/-! ## Reduced generalized cohomology theories -/

/-- A reduced generalized cohomology theory on a model of spaces, by default on pointed types.
These are the Eilenberg-Steenrod axioms without the dimension axiom: groups, functoriality,
suspension, exactness and wedges.

Degrees are natural numbers, so nothing is said about `H⁰(ΣX)`.  Homotopy invariance is an axiom
only through the model: maps of `pointedTypes` that are pointwise homotopic are equal
(`homotopy_invariant`), and in a model of topological spaces the maps have to be homotopy
classes. -/
structure ReducedCohomologyTheory.{u_1} (C : SpaceModel.{u_1} := pointedTypes.{u_1}) where
  /-- Graded cohomology groups. -/
  cohomology : Nat → C.Obj → Type u
  /-- Zero class in each degree. -/
  zero : ∀ (n : Nat) (X : C.Obj), cohomology n X
  /-- Addition of classes. -/
  add : ∀ (n : Nat) (X : C.Obj), cohomology n X → cohomology n X → cohomology n X
  /-- Negation of classes. -/
  neg : ∀ (n : Nat) (X : C.Obj), cohomology n X → cohomology n X
  /-- Addition is associative. -/
  add_assoc : ∀ (n : Nat) (X : C.Obj) (x y z : cohomology n X),
    Path (add n X (add n X x y) z) (add n X x (add n X y z))
  /-- Addition is commutative. -/
  add_comm : ∀ (n : Nat) (X : C.Obj) (x y : cohomology n X), Path (add n X x y) (add n X y x)
  /-- Zero is neutral. -/
  zero_add : ∀ (n : Nat) (X : C.Obj) (x : cohomology n X), Path (add n X (zero n X) x) x
  /-- Negatives. -/
  neg_add : ∀ (n : Nat) (X : C.Obj) (x : cohomology n X), Path (add n X (neg n X x) x) (zero n X)
  /-- Contravariant action on pointed maps. -/
  map : ∀ (n : Nat) {X Y : C.Obj}, C.Hom X Y → cohomology n Y → cohomology n X
  /-- Induced maps are homomorphisms. -/
  map_add : ∀ (n : Nat) {X Y : C.Obj} (f : C.Hom X Y) (x y : cohomology n Y),
    Path (map n f (add n Y x y)) (add n X (map n f x) (map n f y))
  /-- Functoriality on identities. -/
  mapId : ∀ (n : Nat) (X : C.Obj) (x : cohomology n X), Path (map n (C.id X) x) x
  /-- Functoriality on compositions. -/
  mapComp :
    ∀ (n : Nat) {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) (x : cohomology n Z),
      Path (map n f (map n g x)) (map n (C.comp g f) x)
  /-- Suspension isomorphism `Hⁿ⁺¹(ΣX) ≅ Hⁿ(X)`. -/
  suspIso :
    ∀ (n : Nat) (X : C.Obj), PathSimpleEquiv (cohomology (n + 1) (C.susp X)) (cohomology n X)
  /-- It is a homomorphism. -/
  suspIso_add : ∀ (n : Nat) (X : C.Obj) (x y : cohomology (n + 1) (C.susp X)),
    Path ((suspIso n X).toFun (add (n + 1) (C.susp X) x y))
      (add n X ((suspIso n X).toFun x) ((suspIso n X).toFun y))
  /-- It is natural. -/
  suspIso_natural : ∀ (n : Nat) {X Y : C.Obj} (f : C.Hom X Y)
      (x : cohomology (n + 1) (C.susp Y)),
    Path ((suspIso n X).toFun (map (n + 1) (C.suspMap f) x)) (map n f ((suspIso n Y).toFun x))
  /-- Exactness of `Hⁿ(C_f) → Hⁿ(X) → Hⁿ(A)` for `f : A → X` with cofibre `C_f`. -/
  exact : ∀ (n : Nat) {A X : C.Obj} (f : C.Hom A X) (x : cohomology n X),
    map n f x = zero n A ↔ ∃ y, map n (C.cofibreIncl f) y = x
  /-- Wedge axiom, first half: a class on a wedge is determined by its restrictions. -/
  wedge_injective : ∀ (n : Nat) {I : Type u_1} (X : I → C.Obj)
      (x y : cohomology n (C.wedge X)),
    (∀ i, map n (C.wedgeIncl X i) x = map n (C.wedgeIncl X i) y) → x = y
  /-- Wedge axiom, second half: every family of classes comes from the wedge. -/
  wedge_surjective : ∀ (n : Nat) {I : Type u_1} (X : I → C.Obj)
      (x : ∀ i, cohomology n (X i)),
    ∃ y, ∀ i, map n (C.wedgeIncl X i) y = x i

namespace ReducedCohomologyTheory

/-- The zero theory. -/
noncomputable def trivial : ReducedCohomologyTheory :=
  { cohomology := fun _ _ => PUnit
    zero := fun _ _ => PUnit.unit
    add := fun _ _ _ _ => PUnit.unit
    neg := fun _ _ _ => PUnit.unit
    add_assoc := fun _ _ _ _ _ => Path.refl _
    add_comm := fun _ _ _ _ => Path.refl _
    zero_add := fun _ _ _ => Path.refl _
    neg_add := fun _ _ _ => Path.refl _
    map := by intro _ _ _ _ _; exact PUnit.unit
    map_add := fun _ {_ _} _ _ _ => Path.refl _
    mapId := by
      intro n X x
      cases x
      exact Path.refl PUnit.unit
    mapComp := by
      intro n _ _ _ g f x
      cases x
      exact Path.refl PUnit.unit
    suspIso := fun _ _ => pathSimpleEquivRefl PUnit
    suspIso_add := fun _ _ _ _ => Path.refl _
    suspIso_natural := fun _ {_ _} _ _ => Path.refl _
    exact := fun _ {_ _} _ _ => ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩
    wedge_injective := fun _ {_} _ _ _ _ => rfl
    wedge_surjective := fun _ {_} _ _ => ⟨PUnit.unit, fun _ => rfl⟩ }

section General

variable {C : SpaceModel.{v}} (E : ReducedCohomologyTheory.{u, v} C)

/-- Zero is also neutral on the right. -/
theorem add_zero (n : Nat) (X : C.Obj) (x : E.cohomology n X) : E.add n X x (E.zero n X) = x :=
  (E.add_comm n X x (E.zero n X)).toEq.trans (E.zero_add n X x).toEq

/-- An element that equals its double is zero. -/
theorem eq_zero_of_add_self (n : Nat) (X : C.Obj) (x : E.cohomology n X)
    (h : E.add n X x x = x) : x = E.zero n X := by
  have h1 := _root_.congrArg (E.add n X (E.neg n X x)) h
  rw [← (E.add_assoc n X _ x x).toEq, (E.neg_add n X x).toEq, (E.zero_add n X x).toEq] at h1
  exact h1

/-- Induced maps send zero to zero. -/
theorem map_zero (n : Nat) {X Y : C.Obj} (f : C.Hom X Y) :
    E.map n f (E.zero n Y) = E.zero n X := by
  apply E.eq_zero_of_add_self
  rw [← (E.map_add n f _ _).toEq, (E.zero_add n Y _).toEq]

/-- The suspension isomorphism sends zero to zero. -/
theorem suspIso_zero (n : Nat) (X : C.Obj) :
    (E.suspIso n X).toFun (E.zero (n + 1) (C.susp X)) = E.zero n X := by
  apply E.eq_zero_of_add_self
  rw [← (E.suspIso_add n X _ _).toEq, (E.zero_add _ _ _).toEq]

/-- The composite `Hⁿ(C_f) → Hⁿ(X) → Hⁿ(A)` is zero. -/
theorem map_map_cofibre (n : Nat) {A X : C.Obj} (f : C.Hom A X)
    (y : E.cohomology n (C.cofibre f)) :
    E.map n f (E.map n (C.cofibreIncl f) y) = E.zero n A :=
  (E.exact n f _).2 ⟨y, rfl⟩

end General

/-! ### On pointed types every theory is zero -/

/-- A pointed type whose elements are all equal has no reduced cohomology.  This is the reduced
form of the statement that a theory vanishes on a point. -/
theorem eq_zero_of_subsingleton (E : ReducedCohomologyTheory.{u, v}) (n : Nat) (P : Pointed.{v})
    (hP : ∀ x : P.carrier, x = P.pt) (x : E.cohomology n P) : x = E.zero n P := by
  let j : PointedMap (cofibrePointed (PointedMap.id P)) P :=
    { toFun := fun _ => P.pt, map_pt := rfl }
  have hj : PointedMap.comp j (cofibrePointedIncl (PointedMap.id P)) = PointedMap.id P := by
    have h : (PointedMap.comp j (cofibrePointedIncl (PointedMap.id P))).toFun =
        (PointedMap.id P).toFun := funext fun x => (hP x).symm
    cases hc : PointedMap.comp j (cofibrePointedIncl (PointedMap.id P)) with
    | mk f hf =>
        rw [hc] at h
        cases h
        rfl
  have hx : E.map n (cofibrePointedIncl (PointedMap.id P)) (E.map n j x) = x := by
    rw [(E.mapComp n j (cofibrePointedIncl (PointedMap.id P)) x).toEq]
    exact (_root_.congrArg (fun f => E.map n f x) hj).trans (E.mapId n P x).toEq
  exact (E.mapId n P x).toEq.symm.trans ((E.exact n (PointedMap.id P) x).2 ⟨_, hx⟩)

/-- Every cohomology theory on pointed types is zero.  Indeed the suspension of a pointed type is
a point, and `Hⁿ(X) ≅ Hⁿ⁺¹(ΣX)`.  Cohomology needs spaces with more structure. -/
theorem eq_zero (E : ReducedCohomologyTheory.{u, v}) (n : Nat) (X : Pointed.{v})
    (x : E.cohomology n X) : x = E.zero n X := by
  have h := E.eq_zero_of_subsingleton (n + 1) (suspPointed X.carrier)
    (fun z => suspMap_eq_const X.pt (PointedMap.id (suspPointed X.carrier)) z)
    ((E.suspIso n X).invFun x)
  rw [← ((E.suspIso n X).right_inv x).toEq, h]
  exact E.suspIso_zero n X

end ReducedCohomologyTheory

/-- Pointwise homotopic maps of pointed types induce the same map in cohomology. -/
theorem homotopy_invariant (E : ReducedCohomologyTheory.{u, v}) (n : Nat) {X Y : Pointed.{v}}
    (f g : PointedMap X Y) (h : ∀ x, Path (f.toFun x) (g.toFun x)) (y : E.cohomology n Y) :
    E.map n f y = E.map n g y := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  obtain rfl : f = g := funext fun x => (h x).toEq
  rfl

/-! ## Wedges of spheres

A graded pointed set `X₀, X₁, X₂, …` stands for the space `⋁ₘ ⋁_{x ∈ Xₘ, x ≠ *} Sᵐ`, and a
graded pointed map for a map that sends each sphere to a sphere or to the basepoint. -/

/-- The point. -/
def onePoint : Pointed.{v} := ⟨PUnit, PUnit.unit⟩

/-- The suspension of a wedge of spheres: each sphere goes up by one dimension. -/
def shiftCells (X : Nat → Pointed.{v}) : Nat → Pointed.{v}
  | 0 => onePoint
  | m + 1 => X m

/-- The suspension of a map. -/
noncomputable def shiftCellsMap {X Y : Nat → Pointed.{v}} (f : ∀ m, PointedMap (X m) (Y m)) :
    ∀ m, PointedMap (shiftCells X m) (shiftCells Y m)
  | 0 => PointedMap.id onePoint
  | m + 1 => f m

/-- Wedges of spheres, with maps that send spheres to spheres.

The cofibre here is the quotient of the target by the image.  For an inclusion of spheres that is
the cofibre.  For a map that is not injective the cofibre of topology has more cells, coming from
`ΣA`.  The exactness axiom concerns only `A → X → C_f` and holds with both. -/
@[reducible] noncomputable def cellWedges : SpaceModel.{v} where
  Obj := Nat → Pointed.{v}
  Hom := fun X Y => ∀ m, PointedMap (X m) (Y m)
  id := fun X m => PointedMap.id (X m)
  comp := fun g f m => PointedMap.comp (g m) (f m)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl
  susp := shiftCells
  suspMap := shiftCellsMap
  cofibre := fun f m => cofibrePointed (f m)
  cofibreIncl := fun f m => cofibrePointedIncl (f m)
  wedge := fun X m => wedgePointed fun i => X i m
  wedgeIncl := fun X i m => wedgePointedIncl (fun i => X i m) i

/-- The sphere `Sᵏ`: one cell in dimension `k`. -/
def sphereCells (k : Nat) : Nat → Pointed.{0} :=
  fun m => ⟨{ b : Bool // b = true → m = k }, ⟨false, fun h => nomatch h⟩⟩

section CellCohomology

variable (A : Type u) [AddCommGroup A] (R : Nat → Nat → Prop)

/-- Classes of degree `n`: a value in `A` for each sphere.  The value is zero on spheres of
dimension `m` unless `R n m` holds. -/
abbrev CellClass (n : Nat) (X : Nat → Pointed.{v}) : Type (max u v) :=
  { φ : ∀ m, (X m).carrier → A // (∀ m, φ m (X m).pt = 0) ∧ ∀ m x, ¬ R n m → φ m x = 0 }

variable {A R}

theorem CellClass.ext {n : Nat} {X : Nat → Pointed.{v}} {φ ψ : CellClass A R n X}
    (h : ∀ m x, φ.1 m x = ψ.1 m x) : φ = ψ :=
  Subtype.ext (funext fun m => funext fun x => h m x)

variable (A R)

/-- A cohomology theory on wedges of spheres, for an abelian group `A` and a relation `R n m`
that says whether the `m`-sphere has cohomology in degree `n`.

- With `n = m` for `R` this is ordinary cohomology with coefficients in `A`.
- With `n ≡ m` modulo `d` it is periodic with period `d`. -/
noncomputable def cellCohomology (hR : ∀ n m, R (n + 1) (m + 1) ↔ R n m) :
    ReducedCohomologyTheory.{max u v, v} cellWedges.{v} where
  cohomology := CellClass A R
  zero := fun _ _ => ⟨fun _ _ => 0, fun _ => rfl, fun _ _ _ => rfl⟩
  add := fun _ _ φ ψ => ⟨fun m x => φ.1 m x + ψ.1 m x,
    fun m => by simp only [φ.2.1, ψ.2.1, _root_.add_zero],
    fun m x h => by simp only [φ.2.2 m x h, ψ.2.2 m x h, _root_.add_zero]⟩
  neg := fun _ _ φ => ⟨fun m x => - φ.1 m x, fun m => by simp only [φ.2.1]; exact _root_.neg_zero,
    fun m x h => by simp only [φ.2.2 m x h]; exact _root_.neg_zero⟩
  add_assoc := fun _ _ _ _ _ => Path.stepChain (CellClass.ext fun _ _ => _root_.add_assoc _ _ _)
  add_comm := fun _ _ _ _ => Path.stepChain (CellClass.ext fun _ _ => _root_.add_comm _ _)
  zero_add := fun _ _ _ => Path.stepChain (CellClass.ext fun _ _ => _root_.zero_add _)
  neg_add := fun _ _ _ => Path.stepChain (CellClass.ext fun _ _ => neg_add_cancel _)
  map := fun _ {_ _} f φ => ⟨fun m x => φ.1 m ((f m).toFun x),
    fun m => by simp only [(f m).map_pt, φ.2.1], fun m x h => φ.2.2 m _ h⟩
  map_add := fun _ {_ _} _ _ _ => Path.stepChain (CellClass.ext fun _ _ => rfl)
  mapId := fun _ _ _ => Path.stepChain (CellClass.ext fun _ _ => rfl)
  mapComp := fun _ {_ _ _} _ _ _ => Path.stepChain (CellClass.ext fun _ _ => rfl)
  suspIso := fun n X =>
    { toFun := fun φ => ⟨fun m x => φ.1 (m + 1) x, fun m => φ.2.1 (m + 1),
        fun m x h => φ.2.2 (m + 1) x (fun h' => h ((hR n m).1 h'))⟩
      invFun := fun ψ => ⟨fun m => match m with
          | 0 => fun _ => 0
          | m + 1 => fun x => ψ.1 m x,
        fun m => match m with
          | 0 => rfl
          | m + 1 => ψ.2.1 m,
        fun m => match m with
          | 0 => fun _ _ => rfl
          | m + 1 => fun x h => ψ.2.2 m x (fun h' => h ((hR n m).2 h'))⟩
      left_inv := fun φ => Path.stepChain (CellClass.ext fun m x => by
        cases m with
        | zero => exact (φ.2.1 0).symm
        | succ m => rfl)
      right_inv := fun _ => Path.stepChain (CellClass.ext fun _ _ => rfl) }
  suspIso_add := fun _ _ _ _ => Path.stepChain (CellClass.ext fun _ _ => rfl)
  suspIso_natural := fun _ {_ _} _ _ => Path.stepChain (CellClass.ext fun _ _ => rfl)
  exact := fun n {_ X} f φ => by
    constructor
    · intro h
      have h' : ∀ m a, φ.1 m ((f m).toFun a) = 0 := fun m a =>
        _root_.congrArg (fun χ : CellClass A R n _ => χ.1 m a) h
      let g : ∀ m, (cofibrePointed (f m)).carrier → A := fun m => Quot.lift
        (fun s => match s with
          | Sum.inl x => φ.1 m x
          | Sum.inr _ => 0)
        (by
          intro x y hxy
          cases hxy with
          | glue a => exact h' m a)
      refine ⟨⟨g, fun _ => rfl, fun m x hx => ?_⟩, CellClass.ext fun _ _ => rfl⟩
      induction x using Quot.ind with
      | _ s =>
        cases s with
        | inl x => exact φ.2.2 m x hx
        | inr _ => rfl
    · rintro ⟨ψ, rfl⟩
      refine CellClass.ext fun m a => ?_
      show ψ.1 m (Cofiber.inl (f m).toFun ((f m).toFun a)) = 0
      rw [(Cofiber.glue (f m).toFun a).toEq]
      exact ψ.2.1 m
  wedge_injective := fun n {_} X φ ψ h => CellClass.ext fun m x => by
    induction x using Quot.ind with
    | _ s =>
      cases s with
      | none => exact (φ.2.1 m).trans (ψ.2.1 m).symm
      | some s => exact _root_.congrArg (fun χ : CellClass A R n (X s.1) => χ.1 m s.2) (h s.1)
  wedge_surjective := fun n {_} X φ => by
    let g : ∀ m, (wedgePointed fun i => X i m).carrier → A := fun m => Quot.lift
      (fun s => match s with
        | some s => (φ s.1).1 m s.2
        | none => 0)
      (by
        intro x y hxy
        cases hxy with
        | base i => exact (φ i).2.1 m)
    refine ⟨⟨g, fun _ => rfl, fun m x hx => ?_⟩, fun _ => CellClass.ext fun _ _ => rfl⟩
    induction x using Quot.ind with
    | _ s =>
      cases s with
      | none => rfl
      | some s => exact (φ s.1).2.2 m s.2 hx

/-- The class on the `k`-sphere with a given value. -/
def sphereClass (n k : Nat) (h : R n k) (a : A) : CellClass A R n (sphereCells k) :=
  ⟨fun _ x => if x.1 = true then a else 0, fun _ => rfl, fun m x hm => by
    by_cases hx : x.1 = true
    · exact absurd (x.2 hx ▸ h) hm
    · exact if_neg hx⟩

/-- The cohomology of the `k`-sphere in degree `n` is `A` if `R n k` holds. -/
noncomputable def cellCohomology_sphere (hR : ∀ n m, R (n + 1) (m + 1) ↔ R n m) (n k : Nat)
    (h : R n k) :
    PathSimpleEquiv ((cellCohomology A R hR).cohomology n (sphereCells k)) (ULift.{0} A) where
  toFun := fun φ => ⟨φ.1 k ⟨true, fun _ => rfl⟩⟩
  invFun := fun a => sphereClass A R n k h a.down
  left_inv := fun φ => Path.stepChain (CellClass.ext fun m x => by
    obtain ⟨b, hb⟩ := x
    cases b with
    | false => exact (φ.2.1 m).symm
    | true =>
        obtain rfl := hb rfl
        rfl)
  right_inv := fun _ => Path.stepChain rfl

/-- And it is zero if `R n k` does not hold. -/
theorem cellCohomology_sphere_zero (hR : ∀ n m, R (n + 1) (m + 1) ↔ R n m) (n k : Nat)
    (h : ¬ R n k) (x : (cellCohomology A R hR).cohomology n (sphereCells k)) :
    x = (cellCohomology A R hR).zero n (sphereCells k) :=
  CellClass.ext fun m y => by
    obtain ⟨b, hb⟩ := y
    cases b with
    | false => exact x.2.1 m
    | true =>
        obtain rfl := hb rfl
        exact x.2.2 m _ h

end CellCohomology

/-- Ordinary cohomology of wedges of spheres, with integer coefficients. -/
noncomputable def ordinaryCohomology : ReducedCohomologyTheory.{0, 0} cellWedges.{0} :=
  cellCohomology Int (fun n m => n = m) (fun _ _ => Nat.succ_inj)

/-- The suspension isomorphism can't go the other way: for ordinary cohomology and the circle,
`H¹(S¹)` is not zero, and `H⁰(ΣS¹)` is.  So there is no injection of `Hⁿ⁺¹(X)` in `Hⁿ(ΣX)`. -/
theorem no_shifted_suspension :
    ¬ ∃ f : ordinaryCohomology.cohomology 1 (sphereCells 1) →
        ordinaryCohomology.cohomology 0 (shiftCells (sphereCells 1)),
      ∀ x y, f x = f y → x = y := by
  rintro ⟨f, hf⟩
  have h0 : ∀ x y : ordinaryCohomology.cohomology 0 (shiftCells (sphereCells 1)), x = y := by
    intro x y
    refine CellClass.ext fun m z => ?_
    cases m with
    | zero => exact (x.2.1 0).trans (y.2.1 0).symm
    | succ m =>
        exact (x.2.2 (m + 1) z (Nat.succ_ne_zero m).symm).trans
          (y.2.2 (m + 1) z (Nat.succ_ne_zero m).symm).symm
  have h := hf (sphereClass Int (fun n m => n = m) 1 1 rfl 1)
    (sphereClass Int (fun n m => n = m) 1 1 rfl 0) (h0 _ _)
  have h1 : (1 : Int) = 0 := _root_.congrArg
    (fun φ : CellClass Int (fun n m => n = m) 1 (sphereCells 1) =>
      φ.1 1 ⟨true, fun _ => rfl⟩) h
  exact absurd h1 (by decide)

/-! ## Theorems -/

/-- The identity path equivalence has trivial left inverse. -/
theorem pathSimpleEquiv_refl_left_inv (α : Type u) (x : α) :
    (pathSimpleEquivRefl α).left_inv x = Path.refl x := by
  rfl

/-- The identity path equivalence has trivial right inverse. -/
theorem pathSimpleEquiv_refl_right_inv (α : Type u) (x : α) :
    (pathSimpleEquivRefl α).right_inv x = Path.refl x := by
  rfl

/-- Composition of path equivalences has the correct forward map. -/
theorem pathSimpleEquiv_comp_toFun {α β γ : Type u}
    (e : PathSimpleEquiv α β) (f : PathSimpleEquiv β γ) (x : α) :
    (pathSimpleEquivComp e f).toFun x = f.toFun (e.toFun x) := by
  rfl

/-- Composition of path equivalences has the correct inverse map. -/
theorem pathSimpleEquiv_comp_invFun {α β γ : Type u}
    (e : PathSimpleEquiv α β) (f : PathSimpleEquiv β γ) (z : γ) :
    (pathSimpleEquivComp e f).invFun z = e.invFun (f.invFun z) := by
  rfl

/-- The trivial theory maps everything to PUnit.unit. -/
@[simp] theorem trivial_cohomology_unit (n : Nat) (X : Pointed) :
    ReducedCohomologyTheory.trivial.zero n X = PUnit.unit := by
  rfl

/-- The trivial theory's map is the identity on PUnit. -/
@[simp] theorem trivial_map_unit (n : Nat) {X Y : Pointed} (f : PointedMap X Y)
    (x : ReducedCohomologyTheory.trivial.cohomology n Y) :
    ReducedCohomologyTheory.trivial.map n f x = PUnit.unit := by
  cases x; rfl

/-- Functoriality: map id is identity witnessed by Path. -/
noncomputable def cohomology_mapId_path (E : ReducedCohomologyTheory) (n : Nat) (X : Pointed)
    (x : E.cohomology n X) :
    Path (E.map n (PointedMap.id X) x) x :=
  E.mapId n X x

/-- Functoriality: composition law witnessed by Path. -/
noncomputable def cohomology_mapComp_path (E : ReducedCohomologyTheory) (n : Nat)
    {X Y Z : Pointed} (g : PointedMap Y Z) (f : PointedMap X Y)
    (x : E.cohomology n Z) :
    Path (E.map n f (E.map n g x)) (E.map n (PointedMap.comp g f) x) :=
  E.mapComp n g f x

/-- The suspension isomorphism round-trips via path equivalence. -/
noncomputable def cohomology_suspIso_left_inv (E : ReducedCohomologyTheory) (n : Nat) (X : Pointed)
    (x : E.cohomology (n + 1) (suspPointed X.carrier)) :
    Path ((E.suspIso n X).invFun ((E.suspIso n X).toFun x)) x :=
  (E.suspIso n X).left_inv x

/-- Composing refl with any path equivalence yields the same equivalence. -/
theorem pathSimpleEquiv_comp_refl_left {α β : Type u} (e : PathSimpleEquiv α β) (x : α) :
    (pathSimpleEquivComp (pathSimpleEquivRefl α) e).toFun x = e.toFun x := by
  rfl

/-! ## Cohomology-theory computational path addenda -/

/-- The zero class is its own double.  In a group this characterizes it. -/
noncomputable def zero_class_path (E : ReducedCohomologyTheory) (n : Nat) (X : Pointed) :
    Path (E.add n X (E.zero n X) (E.zero n X)) (E.zero n X) :=
  E.zero_add n X (E.zero n X)

/-- Identity functoriality on the zero class, recorded as a computational path. -/
noncomputable def map_zero_id_path (E : ReducedCohomologyTheory) (n : Nat) (X : Pointed) :
    Path (E.map n (PointedMap.id X) (E.zero n X)) (E.zero n X) :=
  E.mapId n X (E.zero n X)

/-- Left suspension round-trip for any class. -/
noncomputable def suspIso_left_path (E : ReducedCohomologyTheory) (n : Nat) (X : Pointed)
    (x : E.cohomology (n + 1) (suspPointed X.carrier)) :
    Path ((E.suspIso n X).invFun ((E.suspIso n X).toFun x)) x :=
  (E.suspIso n X).left_inv x

/-- Right suspension round-trip for any class. -/
noncomputable def suspIso_right_path (E : ReducedCohomologyTheory) (n : Nat) (X : Pointed)
    (y : E.cohomology n X) :
    Path ((E.suspIso n X).toFun ((E.suspIso n X).invFun y)) y :=
  (E.suspIso n X).right_inv y

/-- Right identity for composition of path equivalences. -/
theorem pathSimpleEquiv_comp_refl_right {α β : Type u} (e : PathSimpleEquiv α β) (x : α) :
    (pathSimpleEquivComp e (pathSimpleEquivRefl β)).toFun x = e.toFun x := by
  rfl

/-- In the trivial theory, mapped zero classes are computationally reflexive. -/
noncomputable def trivial_zero_map_path (n : Nat) {X Y : Pointed} (f : PointedMap X Y) :
    Path
      (ReducedCohomologyTheory.trivial.map n f (ReducedCohomologyTheory.trivial.zero n Y))
      (ReducedCohomologyTheory.trivial.zero n X) :=
  Path.refl _

end GeneralizedCohomology
end Homotopy
end Path
end ComputationalPaths
