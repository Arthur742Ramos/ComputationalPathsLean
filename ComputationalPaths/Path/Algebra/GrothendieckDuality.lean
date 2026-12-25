/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.HomotopyTheory.ChainComplexes
import ComputationalPaths.Path.Algebra.GroupComplex

/-!
# Grothendieck duality for complexes of abelian groups

The first part is about chain complexes in the degrees `n ≥ 0`: chain maps, homotopies, mapping
cones and, at the end of the file, exact triangles. The second part is about complexes in all
integer degrees, the `GroupComplex`es: functors that keep quasi-isomorphisms, and adjunctions
between them in the form of Grothendieck and Serre duality.

## Key Results

- `ChainHomotopy`: `d h + h d = f - g`; homotopic maps agree on homology
  (`ChainHomotopy.homologyMap_eq`)
- `ExactTriangle`: triangles that are homotopy equivalent to a mapping cone;
  `ExactTriangle.homology_exact` says that they are exact on homology, and
  `exactTriangle_ne_point` is about sequences with composite zero that aren't exact
- `GrothendieckDualityData.homEquiv`: the bijection between maps `f_* C → D` and `C → f^! D`
- `squareDuality`: a duality whose functors aren't invertible
- `shiftDuality`, `SerreDualityData.ofDim`: for each `d` a duality whose dualizing complex is `ℤ`
  in degree `d`, so `SerreDualityData` has examples of every dimension
- `SerreDualityData.dim_eq`: the duality determines the dimension

The derived category isn't constructed, and no duality for a map of schemes is proved. In
particular no `SerreDualityData` is constructed from a variety.

## References

- Hartshorne, "Residues and Duality"
- Weibel, "An Introduction to Homological Algebra", Chapters 1 and 10
-/

namespace ComputationalPaths.GrothendieckDuality
universe u

open ComputationalPaths.Path.Homological
open ComputationalPaths.Path.Algebra.DerivedCategoriesDeep

/-! ## Chain Complexes -/

/-- A chain complex of abelian groups in the degrees `n ≥ 0`, with `d² = 0`. -/
structure ChainComplex where
  /-- Objects at each degree. -/
  obj : Nat → Type u
  [grp : ∀ n, AddCommGroup (obj n)]
  /-- The differential. -/
  diff : (n : Nat) → obj (n + 1) →+ obj n
  /-- d² = 0. -/
  diff_sq : ∀ n (x : obj (n + 2)), diff n (diff (n + 1) x) = 0

attribute [instance] ChainComplex.grp

namespace ChainComplex

/-- Zero element at each degree. -/
def zero (C : ChainComplex.{u}) (n : Nat) : C.obj n := 0

/-- d preserves zero. -/
theorem diff_zero (C : ChainComplex.{u}) (n : Nat) : C.diff n (C.zero (n + 1)) = C.zero n :=
  map_zero _

/-- The complex with its terms as a parameter. -/
noncomputable def toData (C : ChainComplex.{u}) : ChainComplexData C.obj where
  diff := C.diff
  ddZero := fun n x => ComputationalPaths.Path.stepChain (C.diff_sq n x)

/-- Homology: cycles modulo boundaries. -/
abbrev Homology (C : ChainComplex.{u}) (n : Nat) : Type u := C.toData.Homology n

/-- The trivial chain complex. -/
noncomputable def trivial : ChainComplex.{u} where
  obj := fun _ => PUnit
  diff := fun _ => 0
  diff_sq := fun _ _ => rfl

/-- The terms of the complex with `ℤ` in degree 0. -/
def PointTerm : Nat → Type u
  | 0 => ULift Int
  | _ + 1 => PUnit

noncomputable instance : ∀ n, AddCommGroup (PointTerm.{u} n)
  | 0 => inferInstanceAs (AddCommGroup (ULift Int))
  | _ + 1 => inferInstanceAs (AddCommGroup PUnit)

/-- The integers in degree 0. -/
noncomputable def point : ChainComplex.{u} where
  obj := PointTerm
  diff := fun _ => 0
  diff_sq := fun _ _ => rfl

/-- In positive degrees the homology of `point` is zero. -/
theorem point_homology (n : Nat) (hn : n ≠ 0) (z : point.{u}.Homology n) : z = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  induction z using QuotientAddGroup.induction_on with
  | H x => exact (point.toData.homologyClass_eq_zero_iff x.2).2 ⟨PUnit.unit, rfl⟩

/-- In degree 0 the class of 1 isn't zero. -/
theorem point_homology_zero : point.{u}.toData.homologyClass 0 (ULift.up 1) True.intro ≠ 0 := by
  intro h
  obtain ⟨y, hy⟩ := (point.toData.homologyClass_eq_zero_iff _).1 h
  have h1 : (0 : ULift.{u} Int) = ULift.up 1 := hy
  exact absurd (_root_.congrArg ULift.down h1) (by decide)

end ChainComplex

/-! ## Chain Maps -/

/-- A chain map between chain complexes. -/
structure ChainMap (C D : ChainComplex.{u}) where
  /-- The homomorphism at each degree. -/
  map : (n : Nat) → C.obj n →+ D.obj n
  /-- Commutes with differential. -/
  comm : ∀ n (x : C.obj (n + 1)), map n (C.diff n x) = D.diff n (map (n + 1) x)

/-- Preserves zero. -/
theorem ChainMap.map_zero {C D : ChainComplex.{u}} (f : ChainMap C D) (n : Nat) :
    f.map n (C.zero n) = D.zero n := _root_.map_zero _

theorem ChainMap.ext {C D : ChainComplex.{u}} {f g : ChainMap C D}
    (h : ∀ n x, f.map n x = g.map n x) : f = g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  obtain rfl : f = g := funext fun n => AddMonoidHom.ext (h n)
  rfl

/-- The chain map between the complexes with their terms as parameters. -/
noncomputable def ChainMap.toData {C D : ChainComplex.{u}} (f : ChainMap C D) :
    ChainMapData C.toData D.toData where
  f := f.map
  naturality := fun n x => ComputationalPaths.Path.stepChain (f.comm n x)

/-- The map on homology. -/
noncomputable def ChainMap.homologyMap {C D : ChainComplex.{u}} (f : ChainMap C D) (n : Nat) :
    C.Homology n →+ D.Homology n := f.toData.homologyMap n

/-- Identity chain map. -/
noncomputable def ChainMap.id (C : ChainComplex.{u}) : ChainMap C C where
  map := fun n => AddMonoidHom.id (C.obj n)
  comm := fun _ _ => rfl

/-- Composition of chain maps. -/
noncomputable def ChainMap.comp {C D E : ChainComplex.{u}} (g : ChainMap D E) (f : ChainMap C D) :
    ChainMap C E where
  map := fun n => (g.map n).comp (f.map n)
  comm := fun n x => by
    show g.map n (f.map n (C.diff n x)) = E.diff n (g.map (n + 1) (f.map (n + 1) x))
    rw [f.comm, g.comm]

/-- Composition preserves a chain-complex zero in two computational stages:
first through `f`, then through `g`. -/
noncomputable def ChainMap.compZeroPath
    {C D E : ChainComplex.{u}}
    (g : ChainMap D E) (f : ChainMap C D) (n : Nat) :
    ComputationalPaths.Path
      ((ChainMap.comp g f).map n (C.zero n))
      (E.zero n) :=
  ComputationalPaths.Path.trans
    (ComputationalPaths.Path.congrArg (g.map n)
      (ComputationalPaths.Path.stepChain (f.map_zero n)))
    (ComputationalPaths.Path.stepChain (g.map_zero n))

/-- The composed zero-preservation trace cancels coherently. -/
noncomputable def ChainMap.compZeroCancel
    {C D E : ChainComplex.{u}}
    (g : ChainMap D E) (f : ChainMap C D) (n : Nat) :
    ComputationalPaths.Path.RwEq
      (ComputationalPaths.Path.trans (ChainMap.compZeroPath g f n)
        (ComputationalPaths.Path.symm (ChainMap.compZeroPath g f n)))
      (ComputationalPaths.Path.refl
        ((ChainMap.comp g f).map n (C.zero n))) :=
  ComputationalPaths.Path.rweq_cmpA_inv_right
    (ChainMap.compZeroPath g f n)

/-- id ∘ f = f. -/
theorem ChainMap.id_comp {C D : ChainComplex.{u}} (f : ChainMap C D) :
    ChainMap.comp (ChainMap.id D) f = f := by cases f; rfl

/-- f ∘ id = f. -/
theorem ChainMap.comp_id {C D : ChainComplex.{u}} (f : ChainMap C D) :
    ChainMap.comp f (ChainMap.id C) = f := by cases f; rfl

/-- Composition is associative. -/
theorem ChainMap.comp_assoc {B C D E : ChainComplex.{u}} (h : ChainMap D E) (g : ChainMap C D)
    (f : ChainMap B C) : ChainMap.comp (ChainMap.comp h g) f =
    ChainMap.comp h (ChainMap.comp g f) :=
  rfl

/-- The zero chain map. -/
noncomputable def ChainMap.zero (A C : ChainComplex.{u}) : ChainMap A C where
  map := fun _ => 0
  comm := fun n _ => (_root_.map_zero (C.diff n)).symm

theorem ChainMap.homologyMap_comp {C D E : ChainComplex.{u}} (g : ChainMap D E) (f : ChainMap C D)
    (n : Nat) (z : C.Homology n) :
    (ChainMap.comp g f).homologyMap n z = g.homologyMap n (f.homologyMap n z) :=
  ChainMapData.homologyMap_comp f.toData g.toData n z

theorem ChainMap.homologyMap_id (C : ChainComplex.{u}) (n : Nat) (z : C.Homology n) :
    (ChainMap.id C).homologyMap n z = z :=
  ChainMapData.homologyMap_id n z

/-- A quasi-isomorphism: a chain map that is bijective on homology. -/
def QuasiIso {C D : ChainComplex.{u}} (f : ChainMap C D) : Prop :=
  ∀ n, Function.Bijective (f.homologyMap n)

theorem QuasiIso.id (C : ChainComplex.{u}) : QuasiIso (ChainMap.id C) := fun n =>
  ⟨fun x y h => by rwa [ChainMap.homologyMap_id, ChainMap.homologyMap_id] at h,
    fun z => ⟨z, ChainMap.homologyMap_id C n z⟩⟩

/-- The map from `point` to the trivial complex isn't a quasi-isomorphism. -/
theorem not_quasiIso_point : ¬ QuasiIso (ChainMap.zero ChainComplex.point.{u}
    ChainComplex.trivial) := fun h =>
  ChainComplex.point_homology_zero ((h 0).1 rfl)

/-! ## Chain Homotopy -/

/-- A chain homotopy from `f` to `g`: `d h + h d = f - g`. In degree 0 the second term is
missing. -/
structure ChainHomotopy {C D : ChainComplex.{u}} (f g : ChainMap C D) where
  /-- The homotopy operator. -/
  homotopy : (n : Nat) → C.obj n →+ D.obj (n + 1)
  /-- The equation in degree 0. -/
  eq_zero : ∀ x, D.diff 0 (homotopy 0 x) = f.map 0 x - g.map 0 x
  /-- The equation in positive degrees. -/
  eq_succ : ∀ n x, D.diff (n + 1) (homotopy (n + 1) x) + homotopy n (C.diff n x) =
    f.map (n + 1) x - g.map (n + 1) x

namespace ChainHomotopy

variable {C D E : ChainComplex.{u}}

/-- Homotopy preserves zero. -/
theorem homotopy_zero {f g : ChainMap C D} (H : ChainHomotopy f g) (n : Nat) :
    H.homotopy n (C.zero n) = D.zero (n + 1) := map_zero _

/-- Homotopic maps agree on homology. -/
theorem homologyMap_eq {f g : ChainMap C D} (H : ChainHomotopy f g) (n : Nat)
    (z : C.Homology n) : f.homologyMap n z = g.homologyMap n z :=
  ChainHomotopyData.homologyMap_eq (f := f.toData) (g := g.toData)
    ⟨H.homotopy, fun x => ComputationalPaths.Path.stepChain (H.eq_zero x),
      fun n x => ComputationalPaths.Path.stepChain (H.eq_succ n x)⟩ n z

/-- Reflexive chain homotopy. -/
noncomputable def refl (f : ChainMap C D) : ChainHomotopy f f where
  homotopy := fun _ => 0
  eq_zero := fun x => by
    rw [sub_self]
    exact map_zero _
  eq_succ := fun n x => by
    rw [sub_self]
    exact (add_zero _).trans (map_zero _)

/-- The identity of `point` isn't homotopic to zero. -/
theorem point_not_contractible : IsEmpty (ChainHomotopy (ChainMap.id ChainComplex.point.{u})
    (ChainMap.zero _ _)) := ⟨fun H => ChainComplex.point_homology_zero
      ((ChainMap.homologyMap_id _ 0 _).symm.trans (H.homologyMap_eq 0 _))⟩

/-- Reversed chain homotopy. -/
noncomputable def symm {f g : ChainMap C D} (H : ChainHomotopy f g) : ChainHomotopy g f where
  homotopy := fun n => -H.homotopy n
  eq_zero := fun x => by
    show D.diff 0 (-H.homotopy 0 x) = _
    rw [map_neg, H.eq_zero, neg_sub]
  eq_succ := fun n x => by
    show D.diff (n + 1) (-H.homotopy (n + 1) x) + -H.homotopy n (C.diff n x) = _
    rw [map_neg, ← neg_add, H.eq_succ, neg_sub]

/-- Composite of chain homotopies. -/
noncomputable def trans {f g h : ChainMap C D} (H : ChainHomotopy f g) (K : ChainHomotopy g h) :
    ChainHomotopy f h where
  homotopy := fun n => H.homotopy n + K.homotopy n
  eq_zero := fun x => by
    show D.diff 0 (H.homotopy 0 x + K.homotopy 0 x) = _
    rw [map_add, H.eq_zero, K.eq_zero, sub_add_sub_cancel]
  eq_succ := fun n x => by
    show D.diff (n + 1) (H.homotopy (n + 1) x + K.homotopy (n + 1) x) +
      (H.homotopy n (C.diff n x) + K.homotopy n (C.diff n x)) = _
    rw [map_add, add_add_add_comm, H.eq_succ, K.eq_succ, sub_add_sub_cancel]

/-- A homotopy followed by a chain map. -/
noncomputable def compLeft {f g : ChainMap C D} (k : ChainMap D E) (H : ChainHomotopy f g) :
    ChainHomotopy (ChainMap.comp k f) (ChainMap.comp k g) where
  homotopy := fun n => (k.map (n + 1)).comp (H.homotopy n)
  eq_zero := fun x => by
    show E.diff 0 (k.map 1 (H.homotopy 0 x)) = k.map 0 (f.map 0 x) - k.map 0 (g.map 0 x)
    rw [← k.comm, H.eq_zero, map_sub]
  eq_succ := fun n x => by
    show E.diff (n + 1) (k.map (n + 2) (H.homotopy (n + 1) x)) +
      k.map (n + 1) (H.homotopy n (C.diff n x)) =
      k.map (n + 1) (f.map (n + 1) x) - k.map (n + 1) (g.map (n + 1) x)
    rw [← k.comm, ← map_add, H.eq_succ, map_sub]

/-- A homotopy after a chain map. -/
noncomputable def compRight {f g : ChainMap D E} (H : ChainHomotopy f g) (k : ChainMap C D) :
    ChainHomotopy (ChainMap.comp f k) (ChainMap.comp g k) where
  homotopy := fun n => (H.homotopy n).comp (k.map n)
  eq_zero := fun x => H.eq_zero (k.map 0 x)
  eq_succ := fun n x => by
    show E.diff (n + 1) (H.homotopy (n + 1) (k.map (n + 1) x)) +
      H.homotopy n (k.map n (C.diff n x)) = _
    rw [k.comm]
    exact H.eq_succ n (k.map (n + 1) x)

end ChainHomotopy

/-! ## Mapping cones and the shift -/

/-- The mapping cone of a chain map: `D 0` in degree 0 and `C n × D (n + 1)` in degree `n + 1`, with
the differential `(c, d) ↦ (-∂ c, f c + ∂ d)`. -/
noncomputable def cone {C D : ChainComplex.{u}} (f : ChainMap C D) : ChainComplex.{u} where
  obj := ConeTerm C.obj D.obj
  diff := (MappingConeData.mk C.toData D.toData f.toData).coneDiff
  diff_sq := fun n x => ((MappingConeData.mk C.toData D.toData f.toData).coneDdZero n x).toEq

/-- The terms of the shift: zero in degree 0 and `C n` in degree `n + 1`. -/
def ShiftTerm (C : Nat → Type u) : Nat → Type u
  | 0 => PUnit
  | n + 1 => C n

noncomputable instance {C : Nat → Type u} [∀ n, AddCommGroup (C n)] :
    ∀ n, AddCommGroup (ShiftTerm C n)
  | 0 => inferInstanceAs (AddCommGroup PUnit)
  | n + 1 => inferInstanceAs (AddCommGroup (C n))

/-- The shift `C[1]`, with the differential `-∂`. -/
noncomputable def shift (C : ChainComplex.{u}) : ChainComplex.{u} where
  obj := ShiftTerm C.obj
  diff := fun n => match n with
    | 0 => 0
    | n + 1 => -C.diff n
  diff_sq := fun n x => match n, x with
    | 0, _ => rfl
    | n + 1, x => by
      show -C.diff n (-C.diff (n + 1) x) = 0
      rw [map_neg, neg_neg]
      exact C.diff_sq n x

/-- The inclusion of the target in the cone. -/
noncomputable def coneIncl {C D : ChainComplex.{u}} (f : ChainMap C D) : ChainMap D (cone f) where
  map := fun n => match n with
    | 0 => AddMonoidHom.id (D.obj 0)
    | n + 1 => AddMonoidHom.inr (C.obj n) (D.obj (n + 1))
  comm := fun n x => match n, x with
    | 0, x => by
      show D.diff 0 x = f.map 0 0 + D.diff 0 x
      exact ((_root_.congrArg (· + D.diff 0 x) (map_zero (f.map 0))).trans (zero_add _)).symm
    | n + 1, x => Prod.ext (by
        show (0 : C.obj n) = -C.diff n 0
        rw [map_zero, neg_zero]) (by
        show D.diff (n + 1) x = f.map (n + 1) 0 + D.diff (n + 1) x
        rw [map_zero, zero_add])

/-- The projection of the cone to the shift of the source. -/
noncomputable def coneProj {C D : ChainComplex.{u}} (f : ChainMap C D) :
    ChainMap (cone f) (shift C) where
  map := fun n => match n with
    | 0 => 0
    | n + 1 => AddMonoidHom.fst (C.obj n) (D.obj (n + 1))
  comm := fun n _ => match n with
    | 0 => rfl
    | _ + 1 => rfl

/-- The composite of `f` with the inclusion in its cone is homotopic to zero. -/
noncomputable def coneInclNull {C D : ChainComplex.{u}} (f : ChainMap C D) :
    ChainHomotopy (ChainMap.comp (coneIncl f) f) (ChainMap.zero C (cone f)) where
  homotopy := fun n => AddMonoidHom.inl (C.obj n) (D.obj (n + 1))
  eq_zero := fun x => by
    show f.map 0 x + D.diff 0 0 = f.map 0 x - 0
    rw [map_zero, add_zero, sub_zero]
  eq_succ := fun n x => Prod.ext (by
      show -C.diff n x + C.diff n x = 0 - 0
      rw [neg_add_cancel, sub_zero]) (by
      show f.map (n + 1) x + D.diff (n + 1) 0 + 0 = f.map (n + 1) x - 0
      rw [map_zero, add_zero, add_zero, sub_zero])

/-- On homology the kernel of the inclusion in the cone is the image of `f`. -/
theorem cone_homology_exact {C D : ChainComplex.{u}} (f : ChainMap C D) (n : Nat)
    (z : D.Homology n) (h : (coneIncl f).homologyMap n z = 0) :
    ∃ w, f.homologyMap n w = z := by
  induction z using QuotientAddGroup.induction_on with
  | H y =>
    obtain ⟨y, hy⟩ := y
    obtain ⟨b, hb⟩ := ((cone f).toData.homologyClass_eq_zero_iff
      ((coneIncl f).toData.map_cycles n hy)).1 h
    cases n with
    | zero =>
      have hb' : f.map 0 b.1 + D.diff 0 b.2 = y := hb
      exact ⟨C.toData.homologyClass 0 b.1 True.intro,
        (D.toData.homologyClass_eq_iff _ hy).2 ⟨b.2, eq_sub_of_add_eq' hb'⟩⟩
    | succ n =>
      have h1 : -C.diff n b.1 = 0 := _root_.congrArg Prod.fst hb
      have h2 : f.map (n + 1) b.1 + D.diff (n + 1) b.2 = y := _root_.congrArg Prod.snd hb
      exact ⟨C.toData.homologyClass (n + 1) b.1 (neg_eq_zero.1 h1),
        (D.toData.homologyClass_eq_iff _ hy).2 ⟨b.2, eq_sub_of_add_eq' h2⟩⟩

/-! ## Derived functors on complexes in all integer degrees

From here to the exact triangles the complexes are the `GroupComplex`es, with terms in all integer
degrees. In the degrees `n ≥ 0` alone there is no room for a dimension: `Hⁱ(X, F)` is the homology
of the pushforward in degree `-i`, and the dualizing complex of a smooth variety of dimension `d`
has its homology in degree `d`. -/

/-- A functor on complexes that keeps quasi-isomorphisms. Such a functor induces one on the derived
category; that it is the derived functor of a functor on groups isn't recorded. -/
structure RDerivedFunctorData where
  /-- Object map. -/
  mapObj : GroupComplex.{u} → GroupComplex.{u}
  /-- Morphism map. -/
  mapMor : {C D : GroupComplex.{u}} → GroupComplexMap C D → GroupComplexMap (mapObj C) (mapObj D)
  /-- Preserves identity. -/
  map_id : ∀ C, mapMor (GroupComplexMap.id C) = GroupComplexMap.id (mapObj C)
  /-- Preserves composition. -/
  map_comp : ∀ {C D E} (f : GroupComplexMap C D) (g : GroupComplexMap D E),
    mapMor (f.comp g) = (mapMor f).comp (mapMor g)
  /-- Preserves quasi-isomorphisms. -/
  map_quasiIso : ∀ {C D} (f : GroupComplexMap C D), f.IsQuasiIso → (mapMor f).IsQuasiIso

namespace RDerivedFunctorData

/-- The identity derived functor. -/
def id : RDerivedFunctorData.{u} where
  mapObj := _root_.id
  mapMor := _root_.id
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  map_quasiIso := fun _ h => h

/-- The shift by `k`. -/
def shift (k : Int) : RDerivedFunctorData.{u} where
  mapObj := GroupComplex.shift k
  mapMor := GroupComplexMap.shift k
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  map_quasiIso := fun f h => (GroupComplexMap.isQuasiIso_shift_iff k f).2 h

end RDerivedFunctorData

/-! ## Grothendieck Duality -/

/-- Grothendieck duality data: an adjunction between a pushforward and an exceptional pullback, on
the level of complexes. Both functors go from complexes of groups to complexes of groups. So this
has the form of the duality for a map of schemes, but no category of sheaves on a scheme. -/
structure GrothendieckDualityData where
  /-- The pushforward functor. -/
  pushForward : RDerivedFunctorData.{u}
  /-- The exceptional pullback functor. -/
  exceptionalPullback : RDerivedFunctorData.{u}
  /-- Unit of the adjunction. -/
  unit : ∀ C : GroupComplex.{u},
    GroupComplexMap C (exceptionalPullback.mapObj (pushForward.mapObj C))
  /-- Counit of the adjunction. -/
  counit : ∀ D : GroupComplex.{u},
    GroupComplexMap (pushForward.mapObj (exceptionalPullback.mapObj D)) D
  /-- The unit is natural. -/
  unit_natural : ∀ {C D} (f : GroupComplexMap C D),
    f.comp (unit D) = (unit C).comp (exceptionalPullback.mapMor (pushForward.mapMor f))
  /-- The counit is natural. -/
  counit_natural : ∀ {C D} (f : GroupComplexMap C D),
    (pushForward.mapMor (exceptionalPullback.mapMor f)).comp (counit D) = (counit C).comp f
  /-- The first triangle identity. -/
  triangle_left : ∀ C, (pushForward.mapMor (unit C)).comp (counit (pushForward.mapObj C)) =
    GroupComplexMap.id _
  /-- The second triangle identity. -/
  triangle_right : ∀ D, (unit (exceptionalPullback.mapObj D)).comp
    (exceptionalPullback.mapMor (counit D)) = GroupComplexMap.id _

namespace GrothendieckDualityData

/-- The dualizing complex: the exceptional pullback of the integers in degree 0. -/
def dualizingComplex (G : GrothendieckDualityData.{u}) : GroupComplex.{u} :=
  G.exceptionalPullback.mapObj (GroupComplex.single 0)

/-- The duality: chain maps `f_* C → D` correspond to chain maps `C → f^! D`. -/
def homEquiv (G : GrothendieckDualityData.{u}) (C D : GroupComplex.{u}) :
    GroupComplexMap (G.pushForward.mapObj C) D ≃
      GroupComplexMap C (G.exceptionalPullback.mapObj D) where
  toFun := fun g => (G.unit C).comp (G.exceptionalPullback.mapMor g)
  invFun := fun h => (G.pushForward.mapMor h).comp (G.counit D)
  left_inv := fun g => by
    show (G.pushForward.mapMor ((G.unit C).comp (G.exceptionalPullback.mapMor g))).comp
      (G.counit D) = g
    rw [G.pushForward.map_comp, GroupComplexMap.comp_assoc, G.counit_natural,
      ← GroupComplexMap.comp_assoc, G.triangle_left, GroupComplexMap.id_comp]
  right_inv := fun h => by
    show (G.unit C).comp (G.exceptionalPullback.mapMor
      ((G.pushForward.mapMor h).comp (G.counit D))) = h
    rw [G.exceptionalPullback.map_comp, ← GroupComplexMap.comp_assoc, ← G.unit_natural,
      GroupComplexMap.comp_assoc, G.triangle_right, GroupComplexMap.comp_id]

/-- The trivial duality data. -/
def trivial : GrothendieckDualityData.{u} where
  pushForward := RDerivedFunctorData.id
  exceptionalPullback := RDerivedFunctorData.id
  unit := fun C => GroupComplexMap.id C
  counit := fun D => GroupComplexMap.id D
  unit_natural := fun _ => rfl
  counit_natural := fun _ => rfl
  triangle_left := fun _ => rfl
  triangle_right := fun _ => rfl

end GrothendieckDualityData

/-- For trivial duality, counit ∘ unit = id. -/
theorem trivial_duality_unit_counit : ∀ C : GroupComplex.{u},
    (GrothendieckDualityData.trivial.unit C).comp (GrothendieckDualityData.trivial.counit C) =
      GroupComplexMap.id C := by
  intro _; rfl

/-! ### A duality whose functors aren't invertible -/

/-- The product of a complex with itself. -/
def square (C : GroupComplex.{u}) : GroupComplex.{u} where
  obj := fun n => C.obj n × C.obj n
  diff := fun n => (C.diff n).prodMap (C.diff n)
  diff_sq := fun n x => Prod.ext (C.diff_sq n x.1) (C.diff_sq n x.2)

/-- The product of a map with itself. -/
def squareMap {C D : GroupComplex.{u}} (f : GroupComplexMap C D) :
    GroupComplexMap (square C) (square D) where
  map := fun n => (f.map n).prodMap (f.map n)
  comm := fun n x => Prod.ext (f.comm n x.1) (f.comm n x.2)

/-- A pair is a boundary exactly if both components are. -/
theorem square_isBoundary_iff (C : GroupComplex.{u}) (n : Int) (x : C.obj n × C.obj n) :
    (square C).IsBoundary n x ↔ C.IsBoundary n x.1 ∧ C.IsBoundary n x.2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m - 1 := ⟨n + 1, by omega⟩
  refine ((square C).isBoundary_iff m x).trans ?_
  rw [C.isBoundary_iff, C.isBoundary_iff]
  exact ⟨fun ⟨y, h⟩ => ⟨⟨y.1, _root_.congrArg Prod.fst h⟩, ⟨y.2, _root_.congrArg Prod.snd h⟩⟩,
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨(a, b), Prod.ext ha hb⟩⟩

/-- The square of a quasi-isomorphism is a quasi-isomorphism. -/
theorem squareMap_quasiIso {C D : GroupComplex.{u}} (f : GroupComplexMap C D)
    (h : f.IsQuasiIso) : (squareMap f).IsQuasiIso := by
  obtain ⟨hinj, hsurj⟩ := f.isQuasiIso_iff.1 h
  refine (squareMap f).isQuasiIso_iff.2 ⟨fun n x hx hb => ?_, fun n y hy => ?_⟩
  · have hb' := (square_isBoundary_iff D n _).1 hb
    exact (square_isBoundary_iff C n x).2 ⟨hinj n x.1 (_root_.congrArg Prod.fst hx) hb'.1,
      hinj n x.2 (_root_.congrArg Prod.snd hx) hb'.2⟩
  · obtain ⟨a, ha, h1⟩ := hsurj n y.1 (_root_.congrArg Prod.fst hy)
    obtain ⟨b, hb, h2⟩ := hsurj n y.2 (_root_.congrArg Prod.snd hy)
    exact ⟨(a, b), Prod.ext ha hb, (square_isBoundary_iff D n _).2 ⟨h1, h2⟩⟩

/-- The functor `C ↦ C × C`. -/
def squareFunctor : RDerivedFunctorData.{u} where
  mapObj := square
  mapMor := squareMap
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  map_quasiIso := squareMap_quasiIso

/-- The functor `C ↦ C × C` is its own right adjoint: a map from `C × C` to `D` is a pair of maps
from `C` to `D`. -/
def squareDuality : GrothendieckDualityData.{u} where
  pushForward := squareFunctor
  exceptionalPullback := squareFunctor
  unit := fun C =>
    { map := fun n => (AddMonoidHom.inl (C.obj n) (C.obj n)).prod
        (AddMonoidHom.inr (C.obj n) (C.obj n))
      comm := fun n _ => Prod.ext (Prod.ext rfl (map_zero (C.diff n)).symm)
        (Prod.ext (map_zero (C.diff n)).symm rfl) }
  counit := fun D =>
    { map := fun n => (AddMonoidHom.fst (D.obj n) (D.obj n)).coprod
        (AddMonoidHom.snd (D.obj n) (D.obj n))
      comm := fun n _ => (map_add (D.diff n) _ _).symm }
  unit_natural := fun f => GroupComplexMap.ext fun n _ =>
    Prod.ext (Prod.ext rfl (map_zero (f.map n)).symm) (Prod.ext (map_zero (f.map n)).symm rfl)
  counit_natural := fun f => GroupComplexMap.ext fun n _ => (map_add (f.map n) _ _).symm
  triangle_left := fun _ => GroupComplexMap.ext fun _ x => Prod.ext (add_zero x.1) (zero_add x.2)
  triangle_right := fun _ => GroupComplexMap.ext fun _ x => Prod.ext (add_zero x.1) (zero_add x.2)

/-! ### The duality of dimension `d` -/

/-- The shift by `-d` has the shift by `d` as its right adjoint. For `d ≥ 0` and
complexes of constant sheaves on `ℝᵈ` this is the shape of Verdier duality: cohomology with compact
support raises the cohomological degree by `d`, and the dualizing complex is `ℤ` in homological
degree `d`. No sheaves are defined here. -/
def shiftDuality (d : Int) : GrothendieckDualityData.{u} where
  pushForward := RDerivedFunctorData.shift (-d)
  exceptionalPullback := RDerivedFunctorData.shift d
  unit := fun C =>
    { map := fun n => (C.castDeg (show n = n - d - -d by omega)).toAddMonoidHom
      comm := fun n x => by
        refine Eq.trans ?_ (C.shift_shift_diff rfl n _).symm
        show C.castDeg _ (C.diff n x) = C.castDeg _ (C.diff (n - d - -d) (C.castDeg _ x))
        rw [C.diff_castDeg, C.castDeg_castDeg] }
  counit := fun D =>
    { map := fun n => (D.castDeg (show n - -d - d = n by omega)).toAddMonoidHom
      comm := fun n x => by
        refine (_root_.congrArg (D.castDeg (show n - 1 - -d - d = n - 1 by omega))
          (D.shift_shift_diff (neg_neg d).symm n x)).trans ?_
        exact (D.castDeg_castDeg _ _ _).trans (D.diff_castDeg _ _).symm }
  unit_natural := fun f => GroupComplexMap.ext fun _ x => (f.map_castDeg _ x).symm
  counit_natural := fun f => GroupComplexMap.ext fun _ x => (f.map_castDeg _ x).symm
  triangle_left := fun C => GroupComplexMap.ext fun n x =>
    ((C.shift_castDeg (-d) _ _).trans (C.castDeg_castDeg _ _ x)).trans (C.castDeg_rfl _ x)
  triangle_right := fun D => GroupComplexMap.ext fun n x =>
    (_root_.congrArg _ (D.shift_castDeg d _ x)).trans ((D.castDeg_castDeg _ _ x).trans
      (D.castDeg_rfl _ x))

/-! ## Serre Duality -/

/-- A duality whose dualizing complex has homology only in the degree `dim`, where it isn't zero. The
dualizing complex of a smooth variety has this shape, and there the homology is the canonical
sheaf. Nothing more is asked of the homology here: `squareDuality` has the dimension 0 with
homology `ℤ × ℤ`. Every dimension occurs; see `SerreDualityData.ofDim`. -/
structure SerreDualityData where
  /-- The dimension. -/
  dim : Nat
  /-- The underlying duality. -/
  duality : GrothendieckDualityData.{u}
  /-- Outside the degree `dim` the dualizing complex has no homology. -/
  homology_eq_zero : ∀ n : Int, n ≠ dim → ∀ z : duality.dualizingComplex.Homology n, z = 0
  /-- In the degree `dim` it has some. -/
  homology_ne_zero : ∃ z : duality.dualizingComplex.Homology dim, z ≠ 0

namespace SerreDualityData

/-- The duality determines the dimension. -/
theorem dim_eq (S T : SerreDualityData.{u}) (hST : S.duality = T.duality) : S.dim = T.dim := by
  by_contra hne
  obtain ⟨z, hz⟩ := T.homology_ne_zero
  have h0 := S.homology_eq_zero T.dim (fun h => hne (Int.ofNat.inj h).symm)
  rw [hST] at h0
  exact hz (h0 z)

/-- Serre duality for a point. -/
def point : SerreDualityData.{u} where
  dim := 0
  duality := GrothendieckDualityData.trivial
  homology_eq_zero := fun _ h => GroupComplex.single_homology_eq_zero h
  homology_ne_zero := ⟨_, GroupComplex.single_homology_ne_zero 0⟩

/-- A duality of dimension `d`: its dualizing complex is `ℤ` in degree `d`. -/
def ofDim (d : Nat) : SerreDualityData.{u} where
  dim := d
  duality := shiftDuality d
  homology_eq_zero := fun n hn z => by
    induction z using QuotientAddGroup.induction_on with
    | H x =>
      refine (GroupComplex.homologyClass_eq_zero_iff _ n x.1 x.2).2 ?_
      refine ((GroupComplex.single 0).shift_isBoundary_iff d n x.1).2 ?_
      exact (GroupComplex.single_isBoundary_iff 0 _ _).2
        (GroupComplex.single_eq_zero (fun h => hn (by omega)) _)
  homology_ne_zero := by
    refine ⟨GroupComplex.homologyClass _ d (fun _ : PLift ((d : Int) - d = 0) => ULift.up 1)
      (((GroupComplex.single 0).shift_diff_eq_zero_iff d d _).2 rfl), fun h => ?_⟩
    have h1 := (GroupComplex.single_isBoundary_iff 0 _ _).1
      (((GroupComplex.single 0).shift_isBoundary_iff d d _).1
        ((GroupComplex.homologyClass_eq_zero_iff _ d _ _).1 h))
    have h2 : (1 : Int) = 0 := _root_.congrArg ULift.down (congrFun h1 ⟨by omega⟩)
    exact absurd h2 (by decide)

/-- A duality of positive dimension isn't the one of a point. -/
theorem shiftDuality_ne_trivial {d : Nat} (hd : d ≠ 0) :
    shiftDuality.{u} d ≠ GrothendieckDualityData.trivial :=
  fun h => hd (dim_eq (ofDim d) point h)

end SerreDualityData

/-! ## Exact Triangles -/

/-- An exact triangle `A → B → C → A[1]` in the homotopy category of complexes: a triangle that is
isomorphic there to `A → B → cone f → A[1]`. -/
structure ExactTriangle where
  /-- First vertex. -/
  A : ChainComplex.{u}
  /-- Second vertex. -/
  B : ChainComplex.{u}
  /-- Third vertex. -/
  C : ChainComplex.{u}
  /-- First map. -/
  f : ChainMap A B
  /-- Second map. -/
  g : ChainMap B C
  /-- Third map. -/
  h : ChainMap C (shift A)
  /-- The map from the cone. -/
  fromCone : ChainMap (cone f) C
  /-- Its inverse up to homotopy. -/
  toCone : ChainMap C (cone f)
  from_to : ChainHomotopy (ChainMap.comp fromCone toCone) (ChainMap.id C)
  to_from : ChainHomotopy (ChainMap.comp toCone fromCone) (ChainMap.id (cone f))
  /-- The second map is the inclusion in the cone. -/
  g_eq : ChainHomotopy g (ChainMap.comp fromCone (coneIncl f))
  /-- The third map is the projection of the cone. -/
  h_eq : ChainHomotopy (ChainMap.comp h fromCone) (coneProj f)

namespace ExactTriangle

/-- The composite `g ∘ f` is homotopic to zero. -/
noncomputable def exact (T : ExactTriangle.{u}) :
    ChainHomotopy (ChainMap.comp T.g T.f) (ChainMap.zero T.A T.C) := by
  have h1 := ChainHomotopy.compRight T.g_eq T.f
  have h2 := ChainHomotopy.compLeft T.fromCone (coneInclNull T.f)
  have h3 : ChainMap.comp T.fromCone (ChainMap.zero T.A (cone T.f)) = ChainMap.zero T.A T.C :=
    ChainMap.ext fun n _ => map_zero (T.fromCone.map n)
  exact h1.trans (h3 ▸ h2)

/-- A triangle is exact on homology at the second vertex. -/
theorem homology_exact (T : ExactTriangle.{u}) (n : Nat) (z : T.B.Homology n) :
    T.g.homologyMap n z = 0 ↔ ∃ w, T.f.homologyMap n w = z := by
  constructor
  · intro hz
    refine cone_homology_exact T.f n z ?_
    have h1 := T.g_eq.homologyMap_eq n z
    rw [hz, ChainMap.homologyMap_comp] at h1
    have h2 := T.to_from.homologyMap_eq n ((coneIncl T.f).homologyMap n z)
    rw [ChainMap.homologyMap_comp, ← h1, map_zero, ChainMap.homologyMap_id] at h2
    exact h2.symm
  · rintro ⟨w, rfl⟩
    rw [← ChainMap.homologyMap_comp, T.exact.homologyMap_eq]
    induction w using QuotientAddGroup.induction_on with
    | H x => rfl

/-- The triangle of a mapping cone. -/
noncomputable def ofMap {A B : ChainComplex.{u}} (f : ChainMap A B) : ExactTriangle.{u} where
  A := A
  B := B
  C := cone f
  f := f
  g := coneIncl f
  h := coneProj f
  fromCone := ChainMap.id _
  toCone := ChainMap.id _
  from_to := ChainHomotopy.refl _
  to_from := ChainHomotopy.refl _
  g_eq := ChainHomotopy.refl _
  h_eq := ChainHomotopy.refl _

/-- The trivial exact triangle: the triangle of the identity of the trivial complex. -/
noncomputable def trivial : ExactTriangle.{u} := ofMap (ChainMap.id ChainComplex.trivial)

end ExactTriangle

/-- The composite of `A → 0 → ℤ` is zero, but the sequence isn't part of an exact triangle: if
the second vertex is zero, the third isn't the complex with `ℤ` in degree 0. -/
theorem exactTriangle_ne_point (T : ExactTriangle.{u}) (hB : ∀ n (x : T.B.obj n), x = 0) :
    T.C ≠ ChainComplex.point := by
  intro hC
  have key : ∀ z : T.C.Homology 0, z = 0 := by
    intro z
    have h1 := T.from_to.homologyMap_eq 0 z
    rw [ChainMap.homologyMap_comp, ChainMap.homologyMap_id] at h1
    rw [← h1]
    have h2 : ∀ w : (cone T.f).Homology 0, w = 0 := by
      intro w
      induction w using QuotientAddGroup.induction_on with
      | H x =>
        exact _root_.congrArg QuotientAddGroup.mk (Subtype.ext (hB 0 x.1) : x = 0)
    exact (_root_.congrArg _ (h2 (T.toCone.homologyMap 0 z))).trans (map_zero _)
  rw [hC] at key
  exact ChainComplex.point_homology_zero (key _)

end ComputationalPaths.GrothendieckDuality
