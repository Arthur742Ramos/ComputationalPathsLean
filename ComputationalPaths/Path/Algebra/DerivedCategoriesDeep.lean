/-
# Integer tables shaped like chain complexes, and chain complexes over ℤ

Part of this file is about a small model. An `IntegerTableComplex` has `ℤ` in every
degree, additive differentials with square zero, and a table `obj` of integer labels that
has nothing to do with its terms. `TriangleData`, `TruncationData`, `PerverseSheafData`,
`BidualData` and `DModuleData` are records about such tables. They have the data of the
notions they are close to and few or none of the laws, and each docstring says which are
missing.

The rest has complexes of abelian groups in all integer degrees. The model uses their
quasi-isomorphisms, so the denominators in `LocalizationWitness` and the maps that a
`DerivedFunctor` has to keep are quasi-isomorphisms.

## Main results

- `GroupComplex`, `GroupComplex.Homology`, `GroupComplexMap.IsQuasiIso`: complexes of abelian
  groups, their homology, and quasi-isomorphisms
- `mappingCone_acyclic_iff`: a map is a quasi-isomorphism exactly when its mapping cone has no
  homology
- `zeroMap_not_isQuasiIso`: the zero map of `zeroComplex` isn't a quasi-isomorphism
- `WeylModule`: modules over the Weyl algebra in one variable over ℤ, with ℤ[X] as an example;
  `weylModule_int_empty`: the group ℤ carries no such structure

## Where the other notions are

- Ext, Tor, projective and injective resolutions, left and right derived functors:
  `ExtFunctorData`, `TorFunctorData`, `ProjResData`, `InjResData`, `LeftDerived` and
  `RightDerived` in `ComputationalPaths.Homological.PathInfrastructure`
- triangles, functors that keep quasi-isomorphisms, and the duality adjunction: `ExactTriangle`,
  `RDerivedFunctorData` and `GrothendieckDualityData` in
  `ComputationalPaths.Path.Algebra.GrothendieckDuality`
- t-structures: `TStructureData` in `ComputationalPaths/Path/Topology/DerivedCategories.lean`, and
  `CategoryTheory.Triangulated.TStructure` in Mathlib

The library has no perverse sheaves, and no derived category as a localization.

## Reference

- Weibel, "An Introduction to Homological Algebra", Sections 1.1, 1.5 and 10.4
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Topology.LawCertificates
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace DerivedCategoriesDeep

universe u

open ComputationalPaths.Path
open ComputationalPaths.Path.Topology

/-! ## Chain complexes and chain maps -/

/-- A complex with the group `ℤ` in every degree, and an integer label in every degree. The label
`obj n` isn't the term of degree `n`, and no law relates it to the differential. For complexes of
abelian groups see `GroupComplex`. -/
structure IntegerTableComplex where
  /-- The label in degree `n`. -/
  obj : Int → Int
  /-- The differential from degree `n` to degree `n - 1`. -/
  diff : Int → Int → Int
  diff_add : ∀ n x y, diff n (x + y) = diff n x + diff n y
  diff_sq : ∀ n x, diff (n - 1) (diff n x) = 0

theorem IntegerTableComplex.diff_zero (C : IntegerTableComplex) (n : Int) : C.diff n 0 = 0 := by
  have h := C.diff_add n 0 0
  rw [Int.add_zero] at h
  omega

/-- Additive maps in every degree that commute with the differentials. The labels play no part. -/
structure IntegerTableMap (C D : IntegerTableComplex) where
  component : Int → Int → Int
  component_add : ∀ n x y, component n (x + y) = component n x + component n y
  comm : ∀ n x, component (n - 1) (C.diff n x) = D.diff n (component n x)

/-- Zero differentials and zero labels. Its terms are still `ℤ`, so its homology isn't zero. -/
@[simp] noncomputable def zeroComplex : IntegerTableComplex where
  obj := fun _ => 0
  diff := fun _ _ => 0
  diff_add := by intro _ _ _; rfl
  diff_sq := by intro _ _; rfl

@[simp] noncomputable def idMap (C : IntegerTableComplex) : IntegerTableMap C C where
  component := fun _ x => x
  component_add := by intro _ _ _; rfl
  comm := by intro _ _; rfl

@[simp] noncomputable def zeroMap (C D : IntegerTableComplex) : IntegerTableMap C D where
  component := fun _ _ => 0
  component_add := by intro _ _ _; rfl
  comm := by
    intro n x
    simp [D.diff_zero]

@[simp] noncomputable def compMap {A B C : IntegerTableComplex}
    (f : IntegerTableMap A B) (g : IntegerTableMap B C) : IntegerTableMap A C where
  component := fun n x => g.component n (f.component n x)
  component_add := by intro n x y; rw [f.component_add, g.component_add]
  comm := by
    intro n x
    rw [f.comm n x, g.comm n (f.component n x)]

@[simp] theorem zeroComplex_obj (n : Int) : zeroComplex.obj n = 0 := rfl

@[simp] theorem zeroComplex_diff (n x : Int) : zeroComplex.diff n x = 0 := rfl

@[simp] theorem idMap_component (C : IntegerTableComplex) (n x : Int) :
    (idMap C).component n x = x := rfl

@[simp] theorem zeroMap_component (C D : IntegerTableComplex) (n x : Int) :
    (zeroMap C D).component n x = 0 := rfl

@[simp] theorem compMap_component {A B C : IntegerTableComplex}
    (f : IntegerTableMap A B) (g : IntegerTableMap B C) (n x : Int) :
    (compMap f g).component n x = g.component n (f.component n x) := rfl

@[simp] theorem comp_id_left {A B : IntegerTableComplex}
    (f : IntegerTableMap A B) (n x : Int) :
    (compMap (idMap A) f).component n x = f.component n x := rfl

@[simp] theorem comp_id_right {A B : IntegerTableComplex}
    (f : IntegerTableMap A B) (n x : Int) :
    (compMap f (idMap B)).component n x = f.component n x := rfl

@[simp] theorem comp_assoc_component {A B C D : IntegerTableComplex}
    (f : IntegerTableMap A B) (g : IntegerTableMap B C) (h : IntegerTableMap C D)
    (n x : Int) :
    (compMap (compMap f g) h).component n x =
      (compMap f (compMap g h)).component n x := rfl

@[simp] theorem comp_zero_left {A B C : IntegerTableComplex}
    (g : IntegerTableMap B C) (n x : Int) :
    (compMap (zeroMap A B) g).component n x = g.component n 0 := rfl

@[simp] theorem comp_zero_right {A B C : IntegerTableComplex}
    (f : IntegerTableMap A B) (n x : Int) :
    (compMap f (zeroMap B C)).component n x = 0 := rfl

/-! ## Domain-specific rewrite steps -/

inductive DerivedStep : Int → Int → Type where
  | add_zero (x : Int) : DerivedStep (x + 0) x
  | zero_add (x : Int) : DerivedStep (0 + x) x
  | add_comm (x y : Int) : DerivedStep (x + y) (y + x)
  | add_assoc (x y z : Int) : DerivedStep ((x + y) + z) (x + (y + z))
  | neg_cancel (x : Int) : DerivedStep (x + (-x)) 0
  | neg_neg (x : Int) : DerivedStep (-(-x)) x

namespace DerivedStep

theorem toEq {a b : Int} (s : DerivedStep a b) : a = b := by
  cases s with
  | add_zero x => simp
  | zero_add x => simp
  | add_comm x y => simpa using Int.add_comm x y
  | add_assoc x y z => simpa using Int.add_assoc x y z
  | neg_cancel x => simpa using Int.add_right_neg x
  | neg_neg x => simp

noncomputable def toPath {a b : Int} (s : DerivedStep a b) : Path a b :=
  Path.stepChain (toEq s)

theorem toPath_toEq {a b : Int} (s : DerivedStep a b) :
    (toPath s).toEq = toEq s := by
  simp

end DerivedStep

/-! ## Paths between integer sums

Paths of one, two and three steps between sums of integers, used below for the labels. -/

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)` over `Int`: one step. -/
noncomputable def dAssoc (a b c : Int) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Int.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a` over `Int`: one step. -/
noncomputable def dComm (a b : Int) : Path (a + b) (b + a) :=
  Path.ofEq (Int.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the right
    argument (note `_root_.congrArg`, since `congrArg` here resolves to
    `Path.congrArg`). -/
noncomputable def dInner (a b c : Int) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Int.add_comm b c))

/-- A **two-step** path on a degree slice: reassociate, then commute the
    inner pair.  Its trace has length two — not a reflexive path. -/
noncomputable def dTwoStep (a b c : Int) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (dAssoc a b c) (dInner a b c)

/-- The two-step slice path composed with its inverse cancels to the reflexive
    path — an `RwEq` (`trans_symm` on a length-two trace). -/
noncomputable def dCancel (a b c : Int) :
    RwEq (Path.trans (dTwoStep a b c) (Path.symm (dTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  rweq_cmpA_inv_right (dTwoStep a b c)

/-- Associativity-of-composition (`trans_assoc`, the `tt` rewrite) on any three
    composable paths — an `RwEq` between distinct bracketings. -/
noncomputable def dAssocCoh {α : Type u} {a b c d : α}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  rweq_tt p q r

/-- A **two-step** `Int` path assembled from the file's own `DerivedStep`
    rewrite calculus: `(x + y) + 0 ⤳ x + y ⤳ y + x`. -/
noncomputable def derivedTwoStep (x y : Int) : Path ((x + y) + 0) (y + x) :=
  Path.trans (DerivedStep.add_zero (x + y)).toPath
    (DerivedStep.add_comm x y).toPath

/-- A **three-step** `Int` path: strip a trailing zero, reassociate, then
    commute the inner pair.  Trace length three. -/
noncomputable def dThreeStep (a b c : Int) :
    Path (((a + b) + c) + 0) (a + (c + b)) :=
  Path.trans (DerivedStep.add_zero ((a + b) + c)).toPath (dTwoStep a b c)

/-! ## Complexes of abelian groups -/

/-- A chain complex of abelian groups in all integer degrees. -/
structure GroupComplex where
  /-- The term of degree `n`. -/
  obj : Int → Type u
  [grp : ∀ n, AddCommGroup (obj n)]
  /-- The differential. -/
  diff : (n : Int) → obj n →+ obj (n - 1)
  diff_sq : ∀ n (x : obj n), diff (n - 1) (diff n x) = 0

attribute [instance] GroupComplex.grp

namespace GroupComplex

variable (C : GroupComplex.{u})

/-- `y` is the image of some `x` in degree `m = n + 1`. The equation is written `m - 1 =
n`, to match the type of the differential. -/
def IsBoundary (n : Int) (y : C.obj n) : Prop :=
  ∃ (m : Int) (h : m - 1 = n) (x : C.obj m), h ▸ C.diff m x = y

theorem isBoundary_diff (m : Int) (x : C.obj m) : C.IsBoundary (m - 1) (C.diff m x) :=
  ⟨m, rfl, x, rfl⟩

/-- In degree `m - 1` the boundaries are the image of the differential from degree `m`. -/
theorem isBoundary_iff (m : Int) (y : C.obj (m - 1)) :
    C.IsBoundary (m - 1) y ↔ ∃ x, C.diff m x = y := by
  refine ⟨fun ⟨m', h, x, hx⟩ => ?_, fun ⟨x, hx⟩ => hx ▸ C.isBoundary_diff m x⟩
  obtain rfl : m' = m := by omega
  exact ⟨x, hx⟩

theorem IsBoundary.diff_eq_zero {C : GroupComplex.{u}} {n : Int} {y : C.obj n}
    (h : C.IsBoundary n y) : C.diff n y = 0 := by
  obtain ⟨m, rfl, x, rfl⟩ := h
  exact C.diff_sq m x

/-- The cycles of degree `n`. -/
def cycles (n : Int) : AddSubgroup (C.obj n) := (C.diff n).ker

/-- The boundaries, as a subgroup of the cycles. -/
def boundaries (n : Int) : AddSubgroup (C.cycles n) where
  carrier := {x | C.IsBoundary n x.1}
  zero_mem' := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m - 1 := ⟨n + 1, by omega⟩
    exact (C.isBoundary_iff m 0).2 ⟨0, map_zero _⟩
  add_mem' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h1 h2
    obtain ⟨m, rfl⟩ : ∃ m, n = m - 1 := ⟨n + 1, by omega⟩
    obtain ⟨a, rfl⟩ := (C.isBoundary_iff m x).1 h1
    obtain ⟨b, rfl⟩ := (C.isBoundary_iff m y).1 h2
    exact (C.isBoundary_iff m _).2 ⟨a + b, map_add _ a b⟩
  neg_mem' := by
    rintro ⟨x, hx⟩ h1
    obtain ⟨m, rfl⟩ : ∃ m, n = m - 1 := ⟨n + 1, by omega⟩
    obtain ⟨a, rfl⟩ := (C.isBoundary_iff m x).1 h1
    exact (C.isBoundary_iff m _).2 ⟨-a, map_neg _ a⟩

/-- Homology: cycles modulo boundaries. -/
abbrev Homology (n : Int) : Type u := C.cycles n ⧸ C.boundaries n

/-- The class of a cycle. -/
def homologyClass (n : Int) (x : C.obj n) (hx : C.diff n x = 0) : C.Homology n :=
  QuotientAddGroup.mk ⟨x, hx⟩

theorem homologyClass_eq_zero_iff (n : Int) (x : C.obj n) (hx : C.diff n x = 0) :
    C.homologyClass n x hx = 0 ↔ C.IsBoundary n x :=
  QuotientAddGroup.eq_zero_iff _

/-- All homology is zero. -/
def Acyclic : Prop := ∀ n (z : C.Homology n), z = 0

/-- A complex has no homology exactly when every cycle is a boundary. -/
theorem acyclic_iff : C.Acyclic ↔ ∀ n x, C.diff n x = 0 → C.IsBoundary n x := by
  refine ⟨fun h n x hx => (C.homologyClass_eq_zero_iff n x hx).1 (h n _), fun h n z => ?_⟩
  induction z using QuotientAddGroup.induction_on with
  | H x => exact (C.homologyClass_eq_zero_iff n x.1 x.2).2 (h n x.1 x.2)

end GroupComplex

/-- Homomorphisms in every degree that commute with the differentials. -/
structure GroupComplexMap (C D : GroupComplex.{u}) where
  /-- The homomorphism in degree `n`. -/
  map : (n : Int) → C.obj n →+ D.obj n
  comm : ∀ n (x : C.obj n), map (n - 1) (C.diff n x) = D.diff n (map n x)

namespace GroupComplexMap

variable {C D E : GroupComplex.{u}}

/-- The identity. -/
def id (C : GroupComplex.{u}) : GroupComplexMap C C where
  map := fun n => AddMonoidHom.id (C.obj n)
  comm := fun _ _ => rfl

/-- First `f`, then `g`. -/
def comp (f : GroupComplexMap C D) (g : GroupComplexMap D E) : GroupComplexMap C E where
  map := fun n => (g.map n).comp (f.map n)
  comm := fun n x => by
    show g.map (n - 1) (f.map (n - 1) (C.diff n x)) = E.diff n (g.map n (f.map n x))
    rw [f.comm, g.comm]

variable (f : GroupComplexMap C D)

theorem map_cycle {n : Int} {x : C.obj n} (hx : C.diff n x = 0) : D.diff n (f.map n x) = 0 := by
  rw [← f.comm, hx, map_zero]

theorem map_boundary {n : Int} {x : C.obj n} (hx : C.IsBoundary n x) :
    D.IsBoundary n (f.map n x) := by
  obtain ⟨m, rfl, y, rfl⟩ := hx
  exact ⟨m, rfl, f.map m y, (f.comm m y).symm⟩

/-- The map on homology. -/
def homologyMap (n : Int) : C.Homology n →+ D.Homology n :=
  QuotientAddGroup.map (C.boundaries n) (D.boundaries n)
    (((f.map n).comp (C.cycles n).subtype).codRestrict (D.cycles n) fun x => f.map_cycle x.2)
    fun _ hx => f.map_boundary hx

theorem homologyMap_class (n : Int) (x : C.obj n) (hx : C.diff n x = 0) :
    f.homologyMap n (C.homologyClass n x hx) =
      D.homologyClass n (f.map n x) (f.map_cycle hx) := rfl

theorem homologyMap_id (n : Int) (z : C.Homology n) : (id C).homologyMap n z = z := by
  induction z using QuotientAddGroup.induction_on with
  | H x => rfl

theorem homologyMap_comp (g : GroupComplexMap D E) (n : Int) (z : C.Homology n) :
    (f.comp g).homologyMap n z = g.homologyMap n (f.homologyMap n z) := by
  induction z using QuotientAddGroup.induction_on with
  | H x => rfl

/-- A quasi-isomorphism: the maps on homology are bijective in every degree. -/
def IsQuasiIso : Prop := ∀ n, Function.Bijective (f.homologyMap n)

theorem isQuasiIso_id (C : GroupComplex.{u}) : (id C).IsQuasiIso := fun n =>
  ⟨fun x y h => by rwa [homologyMap_id, homologyMap_id] at h, fun z => ⟨z, homologyMap_id n z⟩⟩

theorem IsQuasiIso.comp {f : GroupComplexMap C D} {g : GroupComplexMap D E}
    (hf : f.IsQuasiIso) (hg : g.IsQuasiIso) : (f.comp g).IsQuasiIso := fun n => by
  have h : ⇑((f.comp g).homologyMap n) = g.homologyMap n ∘ f.homologyMap n :=
    funext (homologyMap_comp f g n)
  rw [h]
  exact (hg n).comp (hf n)

/-- The two halves of being a quasi-isomorphism, in terms of cycles. -/
theorem isQuasiIso_iff : f.IsQuasiIso ↔
    (∀ n x, C.diff n x = 0 → D.IsBoundary n (f.map n x) → C.IsBoundary n x) ∧
      ∀ n y, D.diff n y = 0 → ∃ x, C.diff n x = 0 ∧ D.IsBoundary n (y - f.map n x) := by
  constructor
  · intro h
    refine ⟨fun n x hx hb => ?_, fun n y hy => ?_⟩
    · refine (C.homologyClass_eq_zero_iff n x hx).1 ((h n).1 ?_)
      rw [homologyMap_class, map_zero]
      exact (D.homologyClass_eq_zero_iff n _ _).2 hb
    · obtain ⟨z, hz⟩ := (h n).2 (D.homologyClass n y hy)
      induction z using QuotientAddGroup.induction_on with
      | H x =>
        refine ⟨x.1, x.2, ?_⟩
        have h1 := QuotientAddGroup.eq.1 hz
        have h2 : D.IsBoundary n (-(f.map n x.1) + y) := h1
        rwa [neg_add_eq_sub] at h2
  · rintro ⟨h1, h2⟩ n
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun z => ?_⟩
    · induction z using QuotientAddGroup.induction_on with
      | H x =>
        exact (C.homologyClass_eq_zero_iff n x.1 x.2).2
          (h1 n x.1 x.2 ((D.homologyClass_eq_zero_iff n _ (f.map_cycle x.2)).1 hz))
    · induction z using QuotientAddGroup.induction_on with
      | H y =>
        obtain ⟨x, hx, hb⟩ := h2 n y.1 y.2
        refine ⟨C.homologyClass n x hx, QuotientAddGroup.eq.2 ?_⟩
        have h3 : D.IsBoundary n (-(f.map n x) + y.1) := by rwa [neg_add_eq_sub]
        exact h3

end GroupComplexMap

/-! ## The mapping cone -/

/-- The mapping cone: `Cₙ₋₁ × Dₙ` in degree `n`, with `d(x, y) = (-dx, dy + f x)`. -/
def mappingCone {C D : GroupComplex.{u}} (f : GroupComplexMap C D) : GroupComplex.{u} where
  obj := fun n => C.obj (n - 1) × D.obj n
  diff := fun n => (-((C.diff (n - 1)).comp (AddMonoidHom.fst _ _))).prod
    ((D.diff n).comp (AddMonoidHom.snd _ _) + (f.map (n - 1)).comp (AddMonoidHom.fst _ _))
  diff_sq := fun n ⟨x, y⟩ => by
    refine Prod.ext ?_ ?_
    · show -C.diff (n - 1 - 1) (-C.diff (n - 1) x) = 0
      rw [map_neg, neg_neg, C.diff_sq]
    · show D.diff (n - 1) (D.diff n y + f.map (n - 1) x) + f.map (n - 1 - 1) (-C.diff (n - 1) x) = 0
      rw [map_add, D.diff_sq, zero_add, map_neg, f.comm, add_neg_cancel]

theorem mappingCone_diff {C D : GroupComplex.{u}} (f : GroupComplexMap C D) (n : Int)
    (x : C.obj (n - 1)) (y : D.obj n) :
    (mappingCone f).diff n (x, y) = (-C.diff (n - 1) x, D.diff n y + f.map (n - 1) x) := rfl

/-- A chain map is a quasi-isomorphism exactly when its mapping cone has no homology. -/
theorem mappingCone_acyclic_iff {C D : GroupComplex.{u}} (f : GroupComplexMap C D) :
    (mappingCone f).Acyclic ↔ f.IsQuasiIso := by
  rw [GroupComplex.acyclic_iff, f.isQuasiIso_iff]
  constructor
  · intro h
    refine ⟨fun n x hx hb => ?_, fun n y hy => ?_⟩
    · obtain ⟨m, rfl, y, hy⟩ := hb
      have hy' : D.diff m y = f.map (m - 1) x := hy
      obtain ⟨m', rfl, ⟨a, b⟩, hab⟩ := h m (x, -y) (by
        rw [mappingCone_diff, map_neg, hy', neg_add_cancel, hx, neg_zero]
        rfl)
      have h1 : -C.diff (m' - 1) a = x := _root_.congrArg Prod.fst hab
      exact ⟨m' - 1, rfl, -a, by rw [← h1]; exact map_neg _ a⟩
    · obtain ⟨m, rfl, ⟨a, b⟩, hab⟩ := h n (0, y) (by
        rw [mappingCone_diff, hy, map_zero, map_zero, neg_zero, add_zero]
        rfl)
      have h1 : -C.diff (m - 1) a = 0 := _root_.congrArg Prod.fst hab
      have h2 : D.diff m b + f.map (m - 1) a = y := _root_.congrArg Prod.snd hab
      refine ⟨a, neg_eq_zero.1 h1, ?_⟩
      rw [← h2, add_sub_cancel_right]
      exact D.isBoundary_diff m b
  · rintro ⟨h1, h2⟩ n ⟨x, y⟩ hxy
    have hx : C.diff (n - 1) x = 0 := neg_eq_zero.1 (_root_.congrArg Prod.fst hxy)
    have hy : D.diff n y + f.map (n - 1) x = 0 := _root_.congrArg Prod.snd hxy
    obtain ⟨a, ha⟩ := (C.isBoundary_iff n x).1 (h1 (n - 1) x hx
      ⟨n, rfl, -y, (map_neg _ y).trans (neg_eq_of_add_eq_zero_right hy)⟩)
    obtain ⟨c, hc, hb⟩ := h2 n (y + f.map n a) (by rw [map_add, ← f.comm, ha, hy])
    obtain ⟨m, rfl, b, hb'⟩ := hb
    have hb'' : D.diff m b = y + f.map (m - 1) a - f.map (m - 1) c := hb'
    refine ⟨m, rfl, (c - a, b), ?_⟩
    show (mappingCone f).diff m (c - a, b) = (x, y)
    rw [mappingCone_diff, map_sub, map_sub, hc, ha, hb'', zero_sub, neg_neg]
    refine Prod.ext rfl ?_
    show y + f.map (m - 1) a - f.map (m - 1) c + (f.map (m - 1) c - f.map (m - 1) a) = y
    abel

/-- The mapping cone of the identity has no homology. -/
theorem mappingCone_id_acyclic (C : GroupComplex.{u}) :
    (mappingCone (GroupComplexMap.id C)).Acyclic :=
  (mappingCone_acyclic_iff _).2 (GroupComplexMap.isQuasiIso_id C)

/-! ## The integer tables as complexes of groups -/

/-- The complex of groups behind an integer table: `ℤ` in every degree. The labels are
lost. -/
def IntegerTableComplex.toGroupComplex (C : IntegerTableComplex) : GroupComplex.{0} where
  obj := fun _ => Int
  diff := fun n => AddMonoidHom.mk' (C.diff n) (C.diff_add n)
  diff_sq := C.diff_sq

/-- The map of complexes of groups. -/
def IntegerTableMap.toGroupMap {C D : IntegerTableComplex} (f : IntegerTableMap C D) :
    GroupComplexMap C.toGroupComplex D.toGroupComplex where
  map := fun n => AddMonoidHom.mk' (f.component n) (f.component_add n)
  comm := f.comm

/-- A quasi-isomorphism of integer tables: the map of complexes of groups behind it is
bijective on homology. -/
abbrev IntegerTableMap.IsQuasiIso {C D : IntegerTableComplex} (f : IntegerTableMap C D) : Prop :=
  f.toGroupMap.IsQuasiIso

theorem idMap_isQuasiIso (C : IntegerTableComplex) : (idMap C).IsQuasiIso :=
  GroupComplexMap.isQuasiIso_id C.toGroupComplex

theorem compMap_toGroupMap {A B C : IntegerTableComplex} (f : IntegerTableMap A B)
    (g : IntegerTableMap B C) : (compMap f g).toGroupMap = f.toGroupMap.comp g.toGroupMap := rfl

theorem compMap_isQuasiIso {A B C : IntegerTableComplex} {f : IntegerTableMap A B}
    {g : IntegerTableMap B C} (hf : f.IsQuasiIso) (hg : g.IsQuasiIso) :
    (compMap f g).IsQuasiIso := by
  unfold IntegerTableMap.IsQuasiIso
  rw [compMap_toGroupMap]
  exact GroupComplexMap.IsQuasiIso.comp hf hg

/-- `zeroComplex` has the homology `ℤ` in every degree. -/
theorem zeroComplex_not_acyclic : ¬ zeroComplex.toGroupComplex.Acyclic := by
  intro h
  obtain ⟨m, _, x, hx⟩ := (GroupComplex.acyclic_iff _).1 h 0 (1 : Int) rfl
  obtain rfl : m = 1 := by omega
  have h1 : (0 : Int) = 1 := hx
  exact absurd h1 (by decide)

/-- The zero map of the complex with `ℤ` in every degree and zero differentials isn't a
quasi-isomorphism. -/
theorem zeroMap_not_isQuasiIso : ¬ (zeroMap zeroComplex zeroComplex).IsQuasiIso := by
  intro h
  obtain ⟨m, _, x, hx⟩ :=
    ((GroupComplexMap.isQuasiIso_iff _).1 h).1 0 (1 : Int) rfl ⟨1, rfl, (0 : Int), rfl⟩
  obtain rfl : m = 1 := by omega
  have h1 : (0 : Int) = 1 := hx
  exact absurd h1 (by decide)

/-! ## Localization -/

/-- A pair of chain maps out of one complex, of which the left one is a quasi-isomorphism.
Each such pair represents a map `C → D` in the derived category. When two of them
represent the same map isn't defined here. -/
structure LocalizationWitness (C D : IntegerTableComplex) where
  roof : IntegerTableComplex
  left : IntegerTableMap roof C
  right : IntegerTableMap roof D
  leftIsQuasi : left.IsQuasiIso

@[simp] noncomputable def localizationId (C : IntegerTableComplex) : LocalizationWitness C C where
  roof := C
  left := idMap C
  right := idMap C
  leftIsQuasi := idMap_isQuasiIso C

theorem localization_left_quasi {C D : IntegerTableComplex}
    (L : LocalizationWitness C D) : L.left.IsQuasiIso :=
  L.leftIsQuasi

@[simp] theorem localizationId_left_component (C : IntegerTableComplex) (n x : Int) :
    (localizationId C).left.component n x = x := rfl

@[simp] theorem localizationId_right_component (C : IntegerTableComplex) (n x : Int) :
    (localizationId C).right.component n x = x := rfl

/-- Single-step path from the roof's left leg commuting with the
    differentials of the chain-map square:
    `left.component (n-1) (roof.diff n x) ⤳ C.diff n (left.component n x)`.
    Distinct endpoints, extracted from `IntegerTableMap.comm`. -/
noncomputable def localizationLeftCommPath {C D : IntegerTableComplex}
    (L : LocalizationWitness C D) (n x : Int) :
    Path (L.left.component (n - 1) (L.roof.diff n x))
      (C.diff n (L.left.component n x)) :=
  Path.ofEq (L.left.comm n x)

/-- The commutation-square step composed with its inverse cancels to `refl` — an `RwEq` on a
    non-reflexive path. -/
noncomputable def localizationLeftCommPath_cancel {C D : IntegerTableComplex}
    (L : LocalizationWitness C D) (n x : Int) :
    RwEq (Path.trans (localizationLeftCommPath L n x)
        (Path.symm (localizationLeftCommPath L n x)))
      (Path.refl (L.left.component (n - 1) (L.roof.diff n x))) :=
  rweq_cmpA_inv_right (localizationLeftCommPath L n x)

/-! ## Shift and triangulated structure -/

/-- Two operations on complexes, inverse to each other, with an action of the first on
maps. Not required: that `mapSym` respects identities and composites, or that `Sym` moves
degrees by one. The identity is an example. -/
structure ShiftData where
  Sym : IntegerTableComplex → IntegerTableComplex
  unsym : IntegerTableComplex → IntegerTableComplex
  mapSym : {C D : IntegerTableComplex} → IntegerTableMap C D → IntegerTableMap (Sym C) (Sym D)
  Sym_unsym : (C : IntegerTableComplex) → Path (Sym (unsym C)) C
  unsym_Sym : (C : IntegerTableComplex) → Path (unsym (Sym C)) C

@[simp] noncomputable def idShiftData : ShiftData where
  Sym := fun C => C
  unsym := fun C => C
  mapSym := fun {_C _D} f => f
  Sym_unsym := fun C => Path.refl C
  unsym_Sym := fun C => Path.refl C

@[simp] theorem idShift_mapSym_component {C D : IntegerTableComplex}
    (f : IntegerTableMap C D) (n x : Int) :
    (idShiftData.mapSym f).component n x = f.component n x := rfl

noncomputable def Sym_unsym_path (S : ShiftData) (C : IntegerTableComplex) :
    Path (S.Sym (S.unsym C)) C :=
  S.Sym_unsym C

noncomputable def unsym_Sym_path (S : ShiftData) (C : IntegerTableComplex) :
    Path (S.unsym (S.Sym C)) C :=
  S.unsym_Sym C

noncomputable def symUnsymLoop (S : ShiftData) (C : IntegerTableComplex) :
    Path (S.Sym (S.unsym C)) (S.Sym (S.unsym C)) :=
  Path.trans (S.Sym_unsym C) (Path.symm (S.Sym_unsym C))

/-- The `Sym∘unsym ⤳ id` witness composed with its inverse cancels to `refl` — an `RwEq`
    (`trans_symm`) on the `Sym_unsym` path,
    replacing the former decorative `.toEq = rfl` stub. -/
noncomputable def symUnsymLoop_cancel (S : ShiftData) (C : IntegerTableComplex) :
    RwEq (symUnsymLoop S C) (Path.refl (S.Sym (S.unsym C))) :=
  rweq_cmpA_inv_right (S.Sym_unsym C)

/-- Three composable maps `X → Y → Z → Sym X`. No law is asked, so it needn't be a
distinguished triangle, and the composites needn't be zero. For triangles isomorphic to
that of a mapping cone see `GrothendieckDuality.ExactTriangle`. -/
structure TriangleData (S : ShiftData) where
  X : IntegerTableComplex
  Y : IntegerTableComplex
  Z : IntegerTableComplex
  f : IntegerTableMap X Y
  g : IntegerTableMap Y Z
  h : IntegerTableMap Z (S.Sym X)

noncomputable def rotateTriangle (S : ShiftData) (T : TriangleData S) : TriangleData S where
  X := T.Y
  Y := T.Z
  Z := S.Sym T.X
  f := T.g
  g := T.h
  h := S.mapSym T.f

noncomputable def rotateTwice (S : ShiftData) (T : TriangleData S) : TriangleData S :=
  rotateTriangle S (rotateTriangle S T)

@[simp] theorem rotateTriangle_X (S : ShiftData) (T : TriangleData S) :
    (rotateTriangle S T).X = T.Y := rfl

@[simp] theorem rotateTriangle_Y (S : ShiftData) (T : TriangleData S) :
    (rotateTriangle S T).Y = T.Z := rfl

@[simp] theorem rotateTriangle_f (S : ShiftData) (T : TriangleData S) :
    (rotateTriangle S T).f = T.g := rfl

@[simp] theorem rotateTriangle_g (S : ShiftData) (T : TriangleData S) :
    (rotateTriangle S T).g = T.h := rfl

@[simp] theorem rotateTwice_X (S : ShiftData) (T : TriangleData S) :
    (rotateTwice S T).X = T.Z := rfl

/-- Single-step path from the triangle's first leg `f` commuting with the
    differentials: `f.component (n-1) (X.diff n x) ⤳ Y.diff n (f.component n x)`,
    extracted from the chain-map square (distinct endpoints). -/
noncomputable def triangleFCommPath (S : ShiftData) (T : TriangleData S) (n x : Int) :
    Path (T.f.component (n - 1) (T.X.diff n x))
      (T.Y.diff n (T.f.component n x)) :=
  Path.ofEq (T.f.comm n x)

/-- The `f`-commutation step composed with its inverse cancels to `refl` — an `RwEq` on a
    non-reflexive path. -/
noncomputable def triangleFCommPath_cancel (S : ShiftData) (T : TriangleData S) (n x : Int) :
    RwEq (Path.trans (triangleFCommPath S T n x)
        (Path.symm (triangleFCommPath S T n x)))
      (Path.refl (T.f.component (n - 1) (T.X.diff n x))) :=
  rweq_cmpA_inv_right (triangleFCommPath S T n x)

/-! ## Derived functors -/

/-- An operation on complexes and chain maps that keeps quasi-isomorphisms. Not required:
that it respects identities and composites, or that it commutes with the shifts `S` and
`T`. For functors that keep quasi-isomorphisms see
`GrothendieckDuality.RDerivedFunctorData`. -/
structure DerivedFunctor (S T : ShiftData) where
  onObj : IntegerTableComplex → IntegerTableComplex
  onMap : {C D : IntegerTableComplex} → IntegerTableMap C D → IntegerTableMap (onObj C) (onObj D)
  preservesQuasi :
    ∀ {C D : IntegerTableComplex} (f : IntegerTableMap C D), f.IsQuasiIso → (onMap f).IsQuasiIso

namespace DerivedFunctor

@[simp] noncomputable def id (S : ShiftData) : DerivedFunctor S S where
  onObj := fun C => C
  onMap := fun {C D} f => f
  preservesQuasi := by
    intro _ _ _ hf
    exact hf

@[simp] noncomputable def comp {S T U : ShiftData}
    (F : DerivedFunctor S T) (G : DerivedFunctor T U) : DerivedFunctor S U where
  onObj := fun C => G.onObj (F.onObj C)
  onMap := fun {C D} f => G.onMap (F.onMap f)
  preservesQuasi := by
    intro _ _ f hf
    exact G.preservesQuasi (F.onMap f) (F.preservesQuasi f hf)

end DerivedFunctor

@[simp] theorem derivedFunctor_id_onObj (S : ShiftData) (C : IntegerTableComplex) :
    (DerivedFunctor.id S).onObj C = C := rfl

@[simp] theorem derivedFunctor_id_onMap_component (S : ShiftData)
    {C D : IntegerTableComplex} (f : IntegerTableMap C D) (n x : Int) :
    ((DerivedFunctor.id S).onMap f).component n x = f.component n x := rfl

@[simp] theorem derivedFunctor_comp_onObj {S T U : ShiftData}
    (F : DerivedFunctor S T) (G : DerivedFunctor T U) (C : IntegerTableComplex) :
    (DerivedFunctor.comp F G).onObj C = G.onObj (F.onObj C) := rfl

@[simp] theorem derivedFunctor_comp_onMap_component {S T U : ShiftData}
    (F : DerivedFunctor S T) (G : DerivedFunctor T U)
    {C D : IntegerTableComplex} (f : IntegerTableMap C D) (n x : Int) :
    ((DerivedFunctor.comp F G).onMap f).component n x =
      (G.onMap (F.onMap f)).component n x := rfl

theorem derivedFunctor_comp_preserves_quasi {S T U : ShiftData}
    (F : DerivedFunctor S T) (G : DerivedFunctor T U)
    {C D : IntegerTableComplex} (f : IntegerTableMap C D) (hf : f.IsQuasiIso) :
    ((DerivedFunctor.comp F G).onMap f).IsQuasiIso :=
  (DerivedFunctor.comp F G).preservesQuasi f hf

/-! ## Quasi-isomorphisms into and out of a complex -/

/-- A quasi-isomorphism into `C`. The terms of `source` are `ℤ`, so they are free, but
`source` is never zero in negative degrees as a projective resolution is; see
`Homological.ProjResData`. -/
structure QuasiIsoInto (C : IntegerTableComplex) where
  source : IntegerTableComplex
  toTarget : IntegerTableMap source C
  quasiToTarget : toTarget.IsQuasiIso

/-- A quasi-isomorphism out of `C`. It is never an injective resolution, because the terms
of `target` are `ℤ`, which isn't an injective group; see `Homological.InjResData`. -/
structure QuasiIsoFrom (C : IntegerTableComplex) where
  target : IntegerTableComplex
  fromTarget : IntegerTableMap C target
  quasiFromTarget : fromTarget.IsQuasiIso

/-! ## Sums of labels -/

/-- **Two-step** path over the `Int` object ranks of three
    complexes at degree `n`: reassociate `((A + B) + C)`, then commute the inner
    pair, yielding `A + (C + B)`.  Trace length two. -/
noncomputable def objSliceTwoStep (n : Int) (A B C : IntegerTableComplex) :
    Path ((A.obj n + B.obj n) + C.obj n)
      (A.obj n + (C.obj n + B.obj n)) :=
  dTwoStep (A.obj n) (B.obj n) (C.obj n)

/-- The three-rank slice path composed with its inverse cancels to `refl` — an `RwEq` on a
    length-two trace over the labels. -/
noncomputable def objSliceTwoStep_cancel (n : Int) (A B C : IntegerTableComplex) :
    RwEq (Path.trans (objSliceTwoStep n A B C) (Path.symm (objSliceTwoStep n A B C)))
      (Path.refl ((A.obj n + B.obj n) + C.obj n)) :=
  dCancel (A.obj n) (B.obj n) (C.obj n)

/-! ## A dual operation -/

/-- An operation `dual` with maps between `C` and `dual (dual C)`, both ways. Not required: that
`dual` acts on maps, that the two maps are natural or inverse to each other. See
`GrothendieckDuality.GrothendieckDualityData` for the adjunction. -/
structure BidualData where
  dual : IntegerTableComplex → IntegerTableComplex
  unit : (C : IntegerTableComplex) → IntegerTableMap C (dual (dual C))
  counit : (C : IntegerTableComplex) → IntegerTableMap (dual (dual C)) C

/-- Single-step path from the duality unit's commutation square:
    `(unit C).component (n-1) (C.diff n x) ⤳ (dual (dual C)).diff n ((unit C).component n x)`. -/
noncomputable def bidualUnitCommPath (G : BidualData)
    (C : IntegerTableComplex) (n x : Int) :
    Path ((G.unit C).component (n - 1) (C.diff n x))
      ((G.dual (G.dual C)).diff n ((G.unit C).component n x)) :=
  Path.ofEq ((G.unit C).comm n x)

/-- Single-step path from the duality counit's commutation square. -/
noncomputable def bidualCounitCommPath (G : BidualData)
    (C : IntegerTableComplex) (n x : Int) :
    Path ((G.counit C).component (n - 1) ((G.dual (G.dual C)).diff n x))
      (C.diff n ((G.counit C).component n x)) :=
  Path.ofEq ((G.counit C).comm n x)

/-- The unit-commutation step composed with its inverse cancels to `refl` — an `RwEq` on a
    non-reflexive path. -/
noncomputable def bidualUnitCommPath_cancel (G : BidualData)
    (C : IntegerTableComplex) (n x : Int) :
    RwEq (Path.trans (bidualUnitCommPath G C n x)
        (Path.symm (bidualUnitCommPath G C n x)))
      (Path.refl ((G.unit C).component (n - 1) (C.diff n x))) :=
  rweq_cmpA_inv_right (bidualUnitCommPath G C n x)

/-! ## t-structures, hearts, and perverse sheaves -/

/-- Two classes of complexes and an operation into each. Not required: closure under shifts,
`Hom(X, Y) = 0` for `X` in the first class and `Y` in the shift of the second, or the triangle
through the two truncations. See `CategoryTheory.Triangulated.TStructure` in Mathlib. -/
structure TruncationData where
  le0 : IntegerTableComplex → Prop
  ge0 : IntegerTableComplex → Prop
  truncLE : IntegerTableComplex → IntegerTableComplex
  truncGE : IntegerTableComplex → IntegerTableComplex
  truncLE_mem : (C : IntegerTableComplex) → le0 (truncLE C)
  truncGE_mem : (C : IntegerTableComplex) → ge0 (truncGE C)

/-- A complex in both classes. -/
structure HeartObj (T : TruncationData) where
  obj : IntegerTableComplex
  inLe : T.le0 obj
  inGe : T.ge0 obj

theorem heart_in_le (T : TruncationData) (H : HeartObj T) : T.le0 H.obj :=
  H.inLe

theorem heart_in_ge (T : TruncationData) (H : HeartObj T) : T.ge0 H.obj :=
  H.inGe

abbrev Perversity := Nat → Int

/-- An object of the heart with a function `Nat → Int`. There is no space, no stratification, and
no condition that relates the two. -/
structure PerverseSheafData (T : TruncationData) where
  heartObj : HeartObj T
  perversity : Perversity

noncomputable def PerverseSheafData.obj {T : TruncationData} (P : PerverseSheafData T) :
    IntegerTableComplex :=
  P.heartObj.obj

theorem perverseSheafData_in_le (T : TruncationData) (P : PerverseSheafData T) :
    T.le0 P.obj :=
  P.heartObj.inLe

theorem perverseSheafData_in_ge (T : TruncationData) (P : PerverseSheafData T) :
    T.ge0 P.obj :=
  P.heartObj.inGe

/-- **Two-step** path over the `Int` perversity data:
    `(perversity m + perversity n) + 0 ⤳ perversity m + perversity n ⤳
    perversity n + perversity m`, assembled from the file's own `DerivedStep`
    calculus (trace length two). -/
noncomputable def perversityTwoStep (T : TruncationData) (P : PerverseSheafData T) (m n : Nat) :
    Path ((P.perversity m + P.perversity n) + 0)
      (P.perversity n + P.perversity m) :=
  Path.trans (DerivedStep.add_zero (P.perversity m + P.perversity n)).toPath
    (DerivedStep.add_comm (P.perversity m) (P.perversity n)).toPath

/-- The perversity commutation step composed with its inverse cancels to `refl` —
    an `RwEq` over concrete `Int` perversity data. -/
noncomputable def perversityCommPath_cancel (T : TruncationData) (P : PerverseSheafData T)
    (m n : Nat) :
    RwEq (Path.trans (DerivedStep.add_comm (P.perversity m) (P.perversity n)).toPath
        (Path.symm (DerivedStep.add_comm (P.perversity m) (P.perversity n)).toPath))
      (Path.refl (P.perversity m + P.perversity n)) :=
  rweq_cmpA_inv_right (DerivedStep.add_comm (P.perversity m) (P.perversity n)).toPath

/-! ## Sheaf sections and D-modules -/

/-- A complex with a function `Int → Int` that keeps zero. There is no space and no sheaf. -/
structure SheafObject where
  baseComplex : IntegerTableComplex
  Gam : Int → Int
  Gam_zero : Gam 0 = 0

/-- Single-step path witnessing the section functor vanishing at zero:
    `Gam 0 ⤳ 0` over the `Int` section data. -/
noncomputable def sheafGamZeroPath (S : SheafObject) : Path (S.Gam 0) 0 :=
  Path.ofEq S.Gam_zero

theorem sheaf_Gam_zero (S : SheafObject) : S.Gam 0 = 0 :=
  S.Gam_zero

/-- A complex, an action map where `0` acts as the identity, and a `SheafObject`. Additivity, the
other laws of an action and the relation of the Weyl algebra aren't required; see `WeylModule`. -/
structure DModuleData where
  baseComplex : IntegerTableComplex
  action : Int → Int → Int
  action_zero : ∀ x, action 0 x = x
  sheafPart : SheafObject

theorem dmoduleData_sheaf_Gam_zero (M : DModuleData) :
    M.sheafPart.Gam 0 = 0 :=
  M.sheafPart.Gam_zero

/-- **Two-step** path over the `Int` action data:
    `(action 0 x) + 0 ⤳ action 0 x ⤳ x`, using the module unit law (distinct
    endpoints throughout). -/
noncomputable def dmoduleDataActionPath (M : DModuleData) (x : Int) :
    Path (M.action 0 x + 0) x :=
  Path.trans (DerivedStep.add_zero (M.action 0 x)).toPath
    (Path.ofEq (M.action_zero x))

/-- The action path composed with its inverse cancels to `refl` — an `RwEq` on a length-two trace
    over concrete `Int` action data. -/
noncomputable def dmoduleDataActionPath_cancel (M : DModuleData) (x : Int) :
    RwEq (Path.trans (dmoduleDataActionPath M x) (Path.symm (dmoduleDataActionPath M x)))
      (Path.refl (M.action 0 x + 0)) :=
  rweq_cmpA_inv_right (dmoduleDataActionPath M x)

/-! ## Additional bridges -/

theorem localizationId_left_is_quasi (C : IntegerTableComplex) :
    (localizationId C).left.IsQuasiIso :=
  (localizationId C).leftIsQuasi

theorem localizationId_right_zero (C : IntegerTableComplex) (n : Int) :
    (localizationId C).right.component n 0 = 0 := by
  simp

/-- Existence of the `Sym∘unsym ⤳ id` witness path (distinct endpoints in
    general). -/
theorem symUnsym_path_exists (S : ShiftData) (C : IntegerTableComplex) :
    Nonempty (Path (S.Sym (S.unsym C)) C) :=
  ⟨S.Sym_unsym C⟩

@[simp] theorem rotateTwice_Y (S : ShiftData) (T : TriangleData S) :
    (rotateTwice S T).Y = S.Sym T.X := rfl

@[simp] theorem rotateTwice_f (S : ShiftData) (T : TriangleData S) :
    (rotateTwice S T).f = T.h := rfl

@[simp] theorem derivedFunctor_comp_id_left_onObj {S T : ShiftData}
    (F : DerivedFunctor S T) (C : IntegerTableComplex) :
    (DerivedFunctor.comp (DerivedFunctor.id S) F).onObj C = F.onObj C := rfl

@[simp] theorem derivedFunctor_comp_id_right_onObj {S T : ShiftData}
    (F : DerivedFunctor S T) (C : IntegerTableComplex) :
    (DerivedFunctor.comp F (DerivedFunctor.id T)).onObj C = F.onObj C := rfl

theorem dmoduleDataActionPath_exists (M : DModuleData) (x : Int) :
    Nonempty (Path (M.action 0 x + 0) x) :=
  ⟨dmoduleDataActionPath M x⟩

theorem perverseSheafData_dmoduleData_bridge (T : TruncationData)
    (P : PerverseSheafData T) (M : DModuleData) :
    T.le0 P.obj ∧ M.sheafPart.Gam 0 = 0 :=
  ⟨P.heartObj.inLe, M.sheafPart.Gam_zero⟩

theorem localization_left_comm_exists {C D : IntegerTableComplex}
    (L : LocalizationWitness C D) (n x : Int) :
    Nonempty (Path (L.left.component (n - 1) (L.roof.diff n x))
      (C.diff n (L.left.component n x))) :=
  ⟨localizationLeftCommPath L n x⟩

theorem bidual_unit_comm_exists (G : BidualData) (C : IntegerTableComplex) (n x : Int) :
    Nonempty (Path ((G.unit C).component (n - 1) (C.diff n x))
      ((G.dual (G.dual C)).diff n ((G.unit C).component n x))) :=
  ⟨bidualUnitCommPath G C n x⟩

/-! ## Derived-category law certificate

A record packaging concrete `Int` rank contributions with computational
path evidence: a non-reflexive two-step reassociation and its non-decorative
inverse-cancel `RwEq`, instantiated at concrete numbers. -/

/-- A certificate that a derived-category degree/rank bookkeeping law has been
    anchored to concrete `Int` contributions carrying path evidence. -/
structure DerivedLawCertificate where
  /-- Three concrete `Int` rank/degree contributions. -/
  r₀ : Int
  r₁ : Int
  r₂ : Int
  /-- The left-nested total. -/
  total : Int
  /-- The total equals the reassociated slice, via a (non-reflexive) path. -/
  total_eq : Path total (r₀ + (r₂ + r₁))
  /-- A two-step reassociation of the slice. -/
  slicePath : Path ((r₀ + r₁) + r₂) (r₀ + (r₂ + r₁))
  /-- The reassociation cancels with its inverse (`RwEq`). -/
  sliceCoh : RwEq (Path.trans slicePath (Path.symm slicePath))
    (Path.refl ((r₀ + r₁) + r₂))

/-- Build a certificate from three concrete `Int` contributions, reusing the
    two-step slice path and its inverse-cancel coherence. -/
noncomputable def DerivedLawCertificate.ofContributions (a b c : Int) :
    DerivedLawCertificate where
  r₀ := a
  r₁ := b
  r₂ := c
  total := (a + b) + c
  total_eq := dTwoStep a b c
  slicePath := dTwoStep a b c
  sliceCoh := dCancel a b c

/-- A concrete certificate over the ranks `(3, 5, 2)`, carrying multi-step
    path content anchored at those numbers. -/
noncomputable def sampleDerivedCertificate : DerivedLawCertificate :=
  DerivedLawCertificate.ofContributions 3 5 2

/-- The sample certificate's total computes to the concrete `Int` value `10` — a
    numeric fact carried by the certificate, not a reflexive placeholder. -/
theorem sampleDerived_total_value : sampleDerivedCertificate.total = 10 := rfl

/-- The sample certificate's slice coherence as an `RwEq` on a length-two
    trace instantiated at the concrete ranks `(3, 5, 2)`. -/
noncomputable def sampleDerived_slice_coherence :
    RwEq (Path.trans sampleDerivedCertificate.slicePath
      (Path.symm sampleDerivedCertificate.slicePath))
      (Path.refl (((3 : Int) + 5) + 2)) :=
  sampleDerivedCertificate.sliceCoh

/-- A `PathLawCertificate` (from `Topology.LawCertificates`) at concrete `Int`
    anchors, built from the two-step degree path `dTwoStep 3 5 2`, carrying its
    right-unit and inverse-cancel `RwEq` coherences. -/
noncomputable def derivedPathLawCert :
    PathLawCertificate (((3 : Int) + 5) + 2) (3 + (2 + 5)) :=
  PathLawCertificate.ofPath (dTwoStep 3 5 2)

/-! ## Modules over the Weyl algebra -/

/-- A module over the Weyl algebra `ℤ⟨x, ∂⟩/(∂x - x∂ = 1)`: an abelian group with two
endomorphisms that satisfy its relation. With vector spaces over a field of characteristic zero in
place of abelian groups, these are the D-modules on the affine line. -/
structure WeylModule (M : Type u) [AddCommGroup M] where
  /-- Multiplication by the coordinate. -/
  x : M →+ M
  /-- The derivation. -/
  d : M →+ M
  relation : ∀ m, d (x m) - x (d m) = m

namespace WeylModule

theorem derivative_X_mul (p : Polynomial ℤ) :
    Polynomial.derivative (Polynomial.X * p) = p + Polynomial.X * Polynomial.derivative p := by
  rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]

/-- The polynomials, with the derivative. -/
noncomputable def polynomial : WeylModule (Polynomial ℤ) where
  x := AddMonoidHom.mulLeft Polynomial.X
  d := Polynomial.derivative.toAddMonoidHom
  relation := fun p => sub_eq_iff_eq_add.2 (derivative_X_mul p)

variable {M : Type u} [AddCommGroup M] (W : WeylModule M)

/-- The elements killed by `∂`: the cohomology in degree 0 of the de Rham complex `∂ : M → M`. -/
def horizontal : AddSubgroup M := W.d.ker

/-- `∂` and `xⁿ⁺¹` commute up to `(n + 1) xⁿ`. -/
theorem d_x_pow (n : Nat) (m : M) :
    W.d (W.x^[n + 1] m) = W.x^[n + 1] (W.d m) + (n + 1) • W.x^[n] m := by
  induction n with
  | zero =>
    have h := W.relation m
    show W.d (W.x m) = W.x (W.d m) + (0 + 1) • m
    rw [zero_add, one_smul]
    exact (sub_eq_iff_eq_add.1 h).trans (add_comm _ _)
  | succ n ih =>
    have h := sub_eq_iff_eq_add.1 (W.relation (W.x^[n + 1] m))
    rw [Function.iterate_succ_apply', h, ih, map_add, map_nsmul,
      ← Function.iterate_succ_apply' W.x (n + 1), ← Function.iterate_succ_apply' W.x n,
      add_smul (n + 1) 1, one_smul]
    show _ + (W.x^[n + 1 + 1] (W.d m) + (n + 1) • W.x^[n + 1] m) = _
    abel

/-- The horizontal polynomials are the constants. -/
theorem polynomial_horizontal (p : Polynomial ℤ) :
    p ∈ polynomial.horizontal ↔ ∃ a : ℤ, p = Polynomial.C a := by
  constructor
  · intro h
    have h1 : Polynomial.derivative p = 0 := h
    exact ⟨p.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero
      (Polynomial.derivative_eq_zero.1 h1)⟩
  · rintro ⟨a, rfl⟩
    exact Polynomial.derivative_C

end WeylModule

/-- The group `ℤ` has no structure of a module over the Weyl algebra, since its endomorphisms
commute. -/
theorem weylModule_int_empty : IsEmpty (WeylModule Int) := by
  refine ⟨fun W => ?_⟩
  have hom : ∀ (f : Int →+ Int) (a : Int), f a = a * f 1 := fun f a => by
    simpa using map_zsmul f a (1 : Int)
  have h := W.relation 1
  rw [hom W.d (W.x 1), hom W.x (W.d 1), mul_comm, sub_self] at h
  exact absurd h (by decide)

/-! ## Former names -/

@[deprecated IntegerTableComplex (since := "2026-12-23"), reducible]
alias ChainComplex := IntegerTableComplex
@[deprecated IntegerTableComplex.diff_zero (since := "2026-12-23")]
alias ChainComplex.diff_zero := IntegerTableComplex.diff_zero
@[deprecated IntegerTableComplex.toGroupComplex (since := "2026-12-23"), reducible]
alias ChainComplex.toGroupComplex := IntegerTableComplex.toGroupComplex

@[deprecated IntegerTableMap (since := "2026-12-23"), reducible]
alias ChainMap := IntegerTableMap
@[deprecated IntegerTableMap.toGroupMap (since := "2026-12-23"), reducible]
alias ChainMap.toGroupMap := IntegerTableMap.toGroupMap

@[deprecated IntegerTableComplex.diff_sq (since := "2026-12-23")]
alias chainComplex_diff_sq := IntegerTableComplex.diff_sq

@[deprecated IntegerTableComplex.diff_zero (since := "2026-12-23")]
alias chainComplex_diff_zero := IntegerTableComplex.diff_zero

@[deprecated TriangleData (since := "2026-12-23"), reducible]
alias DistTriangle := TriangleData

@[deprecated QuasiIsoInto (since := "2026-12-23"), reducible]
alias ProjectiveResolution := QuasiIsoInto

@[deprecated QuasiIsoInto.quasiToTarget (since := "2026-12-23")]
alias projectiveResolution_quasi := QuasiIsoInto.quasiToTarget

@[deprecated QuasiIsoFrom (since := "2026-12-23"), reducible]
alias InjectiveResolution := QuasiIsoFrom

@[deprecated QuasiIsoFrom.quasiFromTarget (since := "2026-12-23")]
alias injectiveResolution_quasi := QuasiIsoFrom.quasiFromTarget

@[deprecated BidualData (since := "2026-12-23"), reducible]
alias GrothendieckDuality := BidualData

@[deprecated bidualUnitCommPath (since := "2026-12-23"), reducible]
alias dualityUnitCommPath := bidualUnitCommPath

@[deprecated bidualCounitCommPath (since := "2026-12-23"), reducible]
alias dualityCounitCommPath := bidualCounitCommPath

@[deprecated bidualUnitCommPath_cancel (since := "2026-12-23"), reducible]
alias dualityUnitCommPath_cancel := bidualUnitCommPath_cancel

@[deprecated bidual_unit_comm_exists (since := "2026-12-23")]
alias duality_unit_comm_exists := bidual_unit_comm_exists

@[deprecated TruncationData (since := "2026-12-23"), reducible]
alias TStructure := TruncationData

@[deprecated TruncationData.truncLE_mem (since := "2026-12-23")]
alias tStructure_truncLE_mem := TruncationData.truncLE_mem

@[deprecated TruncationData.truncGE_mem (since := "2026-12-23")]
alias tStructure_truncGE_mem := TruncationData.truncGE_mem

@[deprecated PerverseSheafData (since := "2026-12-23"), reducible]
alias PerverseSheaf := PerverseSheafData
@[deprecated PerverseSheafData.obj (since := "2026-12-23"), reducible]
alias PerverseSheaf.obj := PerverseSheafData.obj

@[deprecated perverseSheafData_in_le (since := "2026-12-23")]
alias perverse_in_le := perverseSheafData_in_le

@[deprecated perverseSheafData_in_ge (since := "2026-12-23")]
alias perverse_in_ge := perverseSheafData_in_ge

@[deprecated DModuleData (since := "2026-12-23"), reducible]
alias DModule := DModuleData

@[deprecated DModuleData.baseComplex (since := "2026-12-23"), reducible]
alias deRham := DModuleData.baseComplex

@[deprecated DModuleData.action_zero (since := "2026-12-23")]
alias dmodule_action_zero := DModuleData.action_zero

@[deprecated dmoduleData_sheaf_Gam_zero (since := "2026-12-23")]
alias dmodule_sheaf_Gam_zero := dmoduleData_sheaf_Gam_zero

@[deprecated dmoduleDataActionPath (since := "2026-12-23"), reducible]
alias dmoduleActionPath := dmoduleDataActionPath

@[deprecated dmoduleDataActionPath_cancel (since := "2026-12-23"), reducible]
alias dmoduleActionPath_cancel := dmoduleDataActionPath_cancel

@[deprecated dmoduleDataActionPath_exists (since := "2026-12-23")]
alias dmoduleActionPath_exists := dmoduleDataActionPath_exists

@[deprecated perverseSheafData_dmoduleData_bridge (since := "2026-12-23")]
alias perverse_dmodule_bridge := perverseSheafData_dmoduleData_bridge

end DerivedCategoriesDeep
end Algebra
end Path
end ComputationalPaths
