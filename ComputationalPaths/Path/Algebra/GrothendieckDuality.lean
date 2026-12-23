/-
# Grothendieck duality for complexes of abelian groups

Chain complexes in the degrees `n ≥ 0`, chain maps, homotopies, mapping cones, exact triangles,
functors that keep quasi-isomorphisms, and adjunctions between them in the form of Grothendieck
and Serre duality.

## Key Results

- `ChainHomotopy`: `d h + h d = f - g`; homotopic maps agree on homology
  (`ChainHomotopy.homologyMap_eq`)
- `ExactTriangle`: triangles that are homotopy equivalent to a mapping cone;
  `ExactTriangle.homology_exact` says that they are exact on homology, and
  `exactTriangle_ne_point` is about sequences with composite zero that aren't exact
- `GrothendieckDualityData.homEquiv`: the bijection between maps `f_* C → D` and `C → f^! D`
- `squareDuality`: a duality in which the functors aren't the identity
- `GrothendieckDualityData.dualizingComplex_eq_zero` and `SerreDualityData.dim_eq_zero`: for
  complexes in the degrees `n ≥ 0` the dualizing complex is zero in positive degrees, so only
  dimension 0 occurs in `SerreDualityData`

The derived category isn't constructed, and no duality for a map of schemes is proved. Serre duality
for a variety of positive dimension needs complexes with terms in negative degrees, because
`Hⁱ(X, F)` is the homology of the pushforward in degree `-i`. They aren't treated here.

## References

- Hartshorne, "Residues and Duality"
- Weibel, "An Introduction to Homological Algebra", Chapters 1 and 10
-/
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Homological.PathInfrastructure

namespace ComputationalPaths.GrothendieckDuality
universe u

open ComputationalPaths.Path.Homological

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
    (f : ChainMap B C) : ChainMap.comp (ChainMap.comp h g) f = ChainMap.comp h (ChainMap.comp g f) :=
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

/-! ## Derived Functors -/

/-- A functor on complexes that keeps quasi-isomorphisms. Such a functor induces one on the derived
category; that it is the derived functor of a functor on groups isn't recorded. -/
structure RDerivedFunctorData where
  /-- Object map. -/
  mapObj : ChainComplex.{u} → ChainComplex.{u}
  /-- Morphism map. -/
  mapMor : {C D : ChainComplex.{u}} → ChainMap C D → ChainMap (mapObj C) (mapObj D)
  /-- Preserves identity. -/
  map_id : ∀ C, mapMor (ChainMap.id C) = ChainMap.id (mapObj C)
  /-- Preserves composition. -/
  map_comp : ∀ {C D E} (g : ChainMap D E) (f : ChainMap C D),
    mapMor (ChainMap.comp g f) = ChainMap.comp (mapMor g) (mapMor f)
  /-- Preserves quasi-isomorphisms. -/
  map_quasiIso : ∀ {C D} (f : ChainMap C D), QuasiIso f → QuasiIso (mapMor f)

/-- The identity derived functor. -/
noncomputable def RDerivedFunctorData.id : RDerivedFunctorData.{u} where
  mapObj := _root_.id
  mapMor := _root_.id
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  map_quasiIso := fun _ h => h

/-! ## Grothendieck Duality -/

/-- Grothendieck duality data: an adjunction between a pushforward and an exceptional pullback, on
the level of complexes. -/
structure GrothendieckDualityData where
  /-- The pushforward functor. -/
  pushForward : RDerivedFunctorData.{u}
  /-- The exceptional pullback functor. -/
  exceptionalPullback : RDerivedFunctorData.{u}
  /-- Unit of the adjunction. -/
  unit : ∀ C : ChainComplex.{u}, ChainMap C (exceptionalPullback.mapObj (pushForward.mapObj C))
  /-- Counit of the adjunction. -/
  counit : ∀ D : ChainComplex.{u}, ChainMap (pushForward.mapObj (exceptionalPullback.mapObj D)) D
  /-- The unit is natural. -/
  unit_natural : ∀ {C D} (f : ChainMap C D),
    ChainMap.comp (unit D) f =
      ChainMap.comp (exceptionalPullback.mapMor (pushForward.mapMor f)) (unit C)
  /-- The counit is natural. -/
  counit_natural : ∀ {C D} (f : ChainMap C D),
    ChainMap.comp (counit D) (pushForward.mapMor (exceptionalPullback.mapMor f)) =
      ChainMap.comp f (counit C)
  /-- The first triangle identity. -/
  triangle_left : ∀ C, ChainMap.comp (counit (pushForward.mapObj C)) (pushForward.mapMor (unit C)) =
    ChainMap.id _
  /-- The second triangle identity. -/
  triangle_right : ∀ D, ChainMap.comp (exceptionalPullback.mapMor (counit D))
    (unit (exceptionalPullback.mapObj D)) = ChainMap.id _

namespace GrothendieckDualityData

/-- The dualizing complex: the exceptional pullback of the integers in degree 0. -/
noncomputable def dualizingComplex (G : GrothendieckDualityData.{u}) : ChainComplex.{u} :=
  G.exceptionalPullback.mapObj ChainComplex.point

/-- The duality: chain maps `f_* C → D` correspond to chain maps `C → f^! D`. -/
noncomputable def homEquiv (G : GrothendieckDualityData.{u}) (C D : ChainComplex.{u}) :
    ChainMap (G.pushForward.mapObj C) D ≃ ChainMap C (G.exceptionalPullback.mapObj D) where
  toFun := fun g => ChainMap.comp (G.exceptionalPullback.mapMor g) (G.unit C)
  invFun := fun h => ChainMap.comp (G.counit D) (G.pushForward.mapMor h)
  left_inv := fun g => by
    show ChainMap.comp (G.counit D) (G.pushForward.mapMor
      (ChainMap.comp (G.exceptionalPullback.mapMor g) (G.unit C))) = g
    rw [G.pushForward.map_comp, ← ChainMap.comp_assoc, G.counit_natural, ChainMap.comp_assoc,
      G.triangle_left, ChainMap.comp_id]
  right_inv := fun h => by
    show ChainMap.comp (G.exceptionalPullback.mapMor
      (ChainMap.comp (G.counit D) (G.pushForward.mapMor h))) (G.unit C) = h
    rw [G.exceptionalPullback.map_comp, ChainMap.comp_assoc, ← G.unit_natural,
      ← ChainMap.comp_assoc, G.triangle_right, ChainMap.id_comp]

/-- The trivial duality data. -/
noncomputable def trivial : GrothendieckDualityData.{u} where
  pushForward := RDerivedFunctorData.id
  exceptionalPullback := RDerivedFunctorData.id
  unit := fun C => ChainMap.id C
  counit := fun D => ChainMap.id D
  unit_natural := fun _ => rfl
  counit_natural := fun _ => rfl
  triangle_left := fun _ => rfl
  triangle_right := fun _ => rfl

end GrothendieckDualityData

/-- For trivial duality, counit ∘ unit = id. -/
theorem trivial_duality_unit_counit : ∀ C : ChainComplex.{u},
    ChainMap.comp (GrothendieckDualityData.trivial.counit C)
      (GrothendieckDualityData.trivial.unit C) = ChainMap.id C := by
  intro _; rfl

/-! ### A duality that isn't trivial -/

/-- The product of a complex with itself. -/
noncomputable def square (C : ChainComplex.{u}) : ChainComplex.{u} where
  obj := fun n => C.obj n × C.obj n
  diff := fun n => (C.diff n).prodMap (C.diff n)
  diff_sq := fun n x => Prod.ext (C.diff_sq n x.1) (C.diff_sq n x.2)

/-- The product of a chain map with itself. -/
noncomputable def squareMap {C D : ChainComplex.{u}} (f : ChainMap C D) :
    ChainMap (square C) (square D) where
  map := fun n => (f.map n).prodMap (f.map n)
  comm := fun n x => Prod.ext (f.comm n x.1) (f.comm n x.2)

theorem square_mem_cycles (C : ChainComplex.{u}) : ∀ (n : Nat) (x : C.obj n × C.obj n),
    x ∈ (square C).toData.cycles n ↔ x.1 ∈ C.toData.cycles n ∧ x.2 ∈ C.toData.cycles n
  | 0, _ => ⟨fun _ => ⟨True.intro, True.intro⟩, fun _ => True.intro⟩
  | _ + 1, _ => ⟨fun h => ⟨_root_.congrArg Prod.fst h, _root_.congrArg Prod.snd h⟩,
      fun h => Prod.ext h.1 h.2⟩

/-- The square of a quasi-isomorphism is a quasi-isomorphism. -/
theorem squareMap_quasiIso {C D : ChainComplex.{u}} (f : ChainMap C D) (h : QuasiIso f) :
    QuasiIso (squareMap f) := by
  intro n
  have hinj : ∀ x, ∀ hx : x ∈ C.toData.cycles n, (∃ b, D.diff n b = f.map n x) →
      ∃ a, C.diff n a = x := fun x hx hb =>
    (C.toData.homologyClass_eq_zero_iff hx).1 ((h n).1
      ((((D.toData.homologyClass_eq_zero_iff (f.toData.map_cycles n hx)).2 hb)).trans
        (map_zero (f.homologyMap n)).symm))
  have hsurj : ∀ y, ∀ hy : y ∈ D.toData.cycles n, ∃ x ∈ C.toData.cycles n,
      ∃ b, D.diff n b = y - f.map n x := fun y hy => by
    obtain ⟨z, hz⟩ := (h n).2 (D.toData.homologyClass n y hy)
    induction z using QuotientAddGroup.induction_on with
    | H x => exact ⟨x.1, x.2, (D.toData.homologyClass_eq_iff
        (f.toData.map_cycles n x.2) hy).1 hz⟩
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    induction z using QuotientAddGroup.induction_on with
    | H x =>
      obtain ⟨x, hx⟩ := x
      obtain ⟨b, hb⟩ := ((square D).toData.homologyClass_eq_zero_iff
        ((squareMap f).toData.map_cycles n hx)).1 hz
      have hx' := (square_mem_cycles C n x).1 hx
      obtain ⟨a1, h1⟩ := hinj x.1 hx'.1 ⟨b.1, _root_.congrArg Prod.fst hb⟩
      obtain ⟨a2, h2⟩ := hinj x.2 hx'.2 ⟨b.2, _root_.congrArg Prod.snd hb⟩
      exact ((square C).toData.homologyClass_eq_zero_iff hx).2 ⟨(a1, a2), Prod.ext h1 h2⟩
  · intro z
    induction z using QuotientAddGroup.induction_on with
    | H y =>
      obtain ⟨y, hy⟩ := y
      have hy' := (square_mem_cycles D n y).1 hy
      obtain ⟨x1, hx1, b1, h1⟩ := hsurj y.1 hy'.1
      obtain ⟨x2, hx2, b2, h2⟩ := hsurj y.2 hy'.2
      exact ⟨(square C).toData.homologyClass n (x1, x2) ((square_mem_cycles C n _).2 ⟨hx1, hx2⟩),
        ((square D).toData.homologyClass_eq_iff _ hy).2 ⟨(b1, b2), Prod.ext h1 h2⟩⟩

/-- The functor `C ↦ C × C`. -/
noncomputable def squareFunctor : RDerivedFunctorData.{u} where
  mapObj := square
  mapMor := squareMap
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  map_quasiIso := squareMap_quasiIso

/-- The functor `C ↦ C × C` is its own right adjoint: a map from `C × C` to `D` is a pair of maps from
`C` to `D`. -/
noncomputable def squareDuality : GrothendieckDualityData.{u} where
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
  unit_natural := fun f => ChainMap.ext fun n _ =>
    Prod.ext (Prod.ext rfl (map_zero (f.map n)).symm) (Prod.ext (map_zero (f.map n)).symm rfl)
  counit_natural := fun f => ChainMap.ext fun n _ => (map_add (f.map n) _ _).symm
  triangle_left := fun _ => ChainMap.ext fun _ x => Prod.ext (add_zero x.1) (zero_add x.2)
  triangle_right := fun _ => ChainMap.ext fun _ x => Prod.ext (add_zero x.1) (zero_add x.2)

/-! ## The dualizing complex in positive degrees -/

namespace ChainComplex

/-- The complex without its term of degree 0, moved down by one, with the differential `-∂`. -/
noncomputable def tail (D : ChainComplex.{u}) : ChainComplex.{u} where
  obj := fun n => D.obj (n + 1)
  diff := fun n => -D.diff (n + 1)
  diff_sq := fun n x => by
    show -D.diff (n + 1) (-D.diff (n + 2) x) = 0
    rw [map_neg, neg_neg]
    exact D.diff_sq (n + 1) x

/-- A complex without homology that covers the terms of `D` in positive degrees: the cone of the
identity of `D.tail`. -/
noncomputable def cover (D : ChainComplex.{u}) : ChainComplex.{u} := cone (ChainMap.id D.tail)

/-- The map from the cover: `∂` in degree 0, and the first component in positive degrees. -/
noncomputable def coverMap (D : ChainComplex.{u}) : ChainMap D.cover D where
  map := fun n => match n with
    | 0 => D.diff 0
    | n + 1 => AddMonoidHom.fst (D.obj (n + 1)) (D.obj (n + 2))
  comm := fun n x => match n, x with
    | 0, x => by
      let a : D.obj 1 := x.1
      let b : D.obj 2 := x.2
      show D.diff 0 (a + -D.diff 1 b) = D.diff 0 a
      rw [map_add, map_neg, D.diff_sq, neg_zero, add_zero]
    | n + 1, x => by
      show -(-D.diff (n + 1) x.1) = D.diff (n + 1) x.1
      exact neg_neg _

/-- A cycle `(a, b)` of the cover is the boundary of `(b, 0)`. -/
theorem cover_homology (D : ChainComplex.{u}) (n : Nat) (z : D.cover.Homology n) : z = 0 := by
  have hsnd : ∀ n (a : D.obj (n + 1)) (b : D.obj (n + 2)),
      D.cover.diff n ((a, b) : D.obj (n + 1) × D.obj (n + 2)) = 0 → a + -D.diff (n + 1) b = 0
    | 0, _, _, h => h
    | _ + 1, _, _, h => _root_.congrArg Prod.snd h
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    obtain ⟨x, hx⟩ := x
    refine (D.cover.toData.homologyClass_eq_zero_iff hx).2 ?_
    match n, x, hx with
    | 0, x, _ =>
      let b : D.obj 1 := x
      refine ⟨((b, 0) : D.obj 1 × D.obj 2), ?_⟩
      show b + -D.diff 1 0 = b
      rw [map_zero, neg_zero, add_zero]
    | n + 1, x, hx =>
      let a : D.obj (n + 1) := x.1
      let b : D.obj (n + 2) := x.2
      have h : a + -D.diff (n + 1) b = 0 := hsnd n a b hx
      refine ⟨((b, 0) : D.obj (n + 2) × D.obj (n + 3)), Prod.ext ?_ ?_⟩
      · show -(-D.diff (n + 1) b) = a
        rw [neg_neg]
        exact (add_neg_eq_zero.1 h).symm
      · show b + -D.diff (n + 2) 0 = b
        rw [map_zero, neg_zero, add_zero]

/-- If a complex has no homology in degree 0, there is only one chain map to the integers in
degree 0. -/
theorem eq_of_homology_zero {X : ChainComplex.{u}} (h : ∀ z : X.Homology 0, z = 0)
    (f g : ChainMap X point) : f = g := by
  have key : ∀ (k : ChainMap X point) (x : X.obj 0), k.map 0 x = 0 := fun k x => by
    obtain ⟨y, rfl⟩ := (X.toData.homologyClass_eq_zero_iff (n := 0) (x := x) True.intro).1 (h _)
    exact k.comm 0 y
  refine ChainMap.ext fun n x => ?_
  cases n with
  | zero => rw [key, key]
  | succ n => rfl

end ChainComplex

/-- The dualizing complex is zero in positive degrees. The map to it from its cover corresponds
to a map from the pushforward of the cover to `ℤ`, which is zero because that pushforward has no
homology. -/
theorem GrothendieckDualityData.dualizingComplex_eq_zero (G : GrothendieckDualityData.{u}) (n : Nat)
    (x : G.dualizingComplex.obj (n + 1)) : x = 0 := by
  let D := G.dualizingComplex
  -- the pushforward of the trivial complex is trivial
  have h0 : ∀ z : (G.pushForward.mapObj ChainComplex.trivial).Homology 0, z = 0 := fun z => by
    have h1 : ChainMap.id (G.pushForward.mapObj ChainComplex.trivial) = ChainMap.zero _ _ :=
      (G.homEquiv _ _).injective (ChainMap.ext fun n x => by
        obtain rfl : x = 0 := rfl
        rw [_root_.map_zero, _root_.map_zero])
    rw [← ChainMap.homologyMap_id _ 0 z, h1]
    induction z using QuotientAddGroup.induction_on with
    | H x => rfl
  have hq : QuasiIso (ChainMap.zero D.cover ChainComplex.trivial) := fun n =>
    ⟨fun a b _ => (D.cover_homology n a).trans (D.cover_homology n b).symm,
      fun z => ⟨0, by
        induction z using QuotientAddGroup.induction_on with
        | H x => rfl⟩⟩
  have h2 : ∀ z : (G.pushForward.mapObj D.cover).Homology 0, z = 0 := fun z =>
    (G.pushForward.map_quasiIso _ hq 0).1 ((h0 _).trans (h0 _).symm)
  have h3 : D.coverMap = ChainMap.zero D.cover D :=
    (G.homEquiv D.cover ChainComplex.point).symm.injective
      (ChainComplex.eq_of_homology_zero h2 _ _)
  exact _root_.congrArg (fun k : ChainMap D.cover D =>
    k.map (n + 1) ((x, 0) : D.obj (n + 1) × D.obj (n + 2))) h3

/-! ## Serre Duality -/

/-- Serre duality data in the shape that it has for a smooth projective variety: a duality whose
dualizing complex has homology only in the degree `dim`, where it isn't zero. For a smooth variety
this homology is the canonical sheaf. With the complexes of this file, which start in degree 0, the
only possible dimension is 0; see `SerreDualityData.dim_eq_zero`. -/
structure SerreDualityData where
  /-- Dimension of the variety. -/
  dim : Nat
  /-- The underlying duality. -/
  duality : GrothendieckDualityData.{u}
  /-- Outside the degree `dim` the dualizing complex has no homology. -/
  homology_eq_zero : ∀ n, n ≠ dim → ∀ z : duality.dualizingComplex.Homology n, z = 0
  /-- In the degree `dim` it has some. -/
  homology_ne_zero : ∃ z : duality.dualizingComplex.Homology dim, z ≠ 0

/-- The duality determines the dimension. -/
theorem SerreDualityData.dim_eq (S T : SerreDualityData.{u}) (hST : S.duality = T.duality) :
    S.dim = T.dim := by
  by_contra hne
  obtain ⟨z, hz⟩ := T.homology_ne_zero
  have h0 := S.homology_eq_zero T.dim (Ne.symm hne)
  rw [hST] at h0
  exact hz (h0 z)

/-- The dimension is 0. For complexes that start in degree 0 the dualizing complex has no homology
in positive degrees, so varieties of positive dimension aren't covered. -/
theorem SerreDualityData.dim_eq_zero (S : SerreDualityData.{u}) : S.dim = 0 := by
  obtain ⟨n, d, h, h'⟩ := S
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨z, hz⟩ := h'
    refine absurd ?_ hz
    induction z using QuotientAddGroup.induction_on with
    | H x =>
      obtain rfl : x = 0 := Subtype.ext (d.dualizingComplex_eq_zero n x.1)
      rfl

/-- Serre duality for a point. -/
noncomputable def SerreDualityData.point : SerreDualityData.{u} where
  dim := 0
  duality := GrothendieckDualityData.trivial
  homology_eq_zero := ChainComplex.point_homology
  homology_ne_zero := ⟨_, ChainComplex.point_homology_zero⟩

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
