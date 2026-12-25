/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foliations

This module formalizes foliation theory using the computational paths
framework. We define foliations by their leaf relation, leaf spaces, the
holonomy of a suspension, foliation depth, and transverse structures.

## Mathematical Background

A foliation of codimension q on an n-manifold M is a decomposition
into connected (n-q)-dimensional submanifolds (leaves):
- **Holonomy**: the germ of the return map along a leaf loop
- **Reeb foliation**: the canonical foliation of S³ with a torus leaf
- **Novikov's theorem**: every codimension-1 foliation of S³ has a
  Reeb component
- **Foliation depth**: the Epstein hierarchy measuring foliation complexity
- **Leaf space**: the quotient M/F (often non-Hausdorff)
- **Transverse structure**: geometric structure on the normal bundle

## Main results

- `linearLeafSpace`: the leaf space of the foliation of the integer lattice by lines of
  slope `a` is the line of values of `y - a x`
- `suspension_sheets_le`: if the holonomy has order `n`, a leaf has at most `n` sheets
- `moebius_core_leaf`, `moebius_other_leaf`: in the Möbius band the other leaves cover
  the core leaf twice
- `moebius_riemannian`, `moebius_not_orientable`: its transverse structure
- `riemannianStructure`, `orientedStructure`: distances and signs as transverse structures
- `NovikovCompactLeaf.isClosed_points`: a compact leaf in the 3-sphere is a closed set
- `FoliationDepthData.no_self_limit`: a leaf that accumulates on itself has no depth

The manifolds are discrete models: a foliation is a set of points with its leaves, and its
dimensions are given as numbers.  Only `NovikovCompactLeaf` has a topology.

## References

- Candel-Conlon, "Foliations I"
- Camacho-Neto, "Geometric Theory of Foliations"
- Tamura, "Topology of Foliations: An Introduction"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace FoliationsPaths

universe u v

/-! ## Foliation Data -/

/-- A foliation, by its leaf relation and its dimensions. -/
structure FoliationData where
  /-- The points. -/
  manifold : Type u
  /-- Dimension of the manifold. -/
  dim : Nat
  /-- Codimension of the leaves. -/
  codim : Nat
  /-- The codimension is at most the dimension. -/
  codim_le : codim ≤ dim
  /-- Dimension of the leaves. -/
  leafDim : Nat
  /-- The dimensions add up. -/
  leaf_dim_eq : Path (leafDim + codim) dim
  /-- Being on the same leaf. -/
  sameLeaf : Setoid manifold

/-- A leaf, given by one of its points. -/
structure Leaf (F : FoliationData.{u}) where
  /-- A point of the leaf. -/
  base : F.manifold

/-- The points of a leaf. -/
def Leaf.points {F : FoliationData.{u}} (L : Leaf F) : Set F.manifold :=
  {x | F.sameLeaf.r L.base x}

/-- Two leaves with a common point have the same points. -/
theorem Leaf.points_eq {F : FoliationData.{u}} (L M : Leaf F) (x : F.manifold)
    (h1 : x ∈ L.points) (h2 : x ∈ M.points) : L.points = M.points := by
  have h : F.sameLeaf.r L.base M.base := F.sameLeaf.trans' h1 (F.sameLeaf.symm' h2)
  ext y
  exact ⟨fun hy => F.sameLeaf.trans' (F.sameLeaf.symm' h) hy, fun hy => F.sameLeaf.trans' h hy⟩

/-! ## Leaf Space -/

/-- A leaf space: a surjection whose fibres are the leaves. -/
structure LeafSpace (F : FoliationData.{u}) where
  /-- The points of the leaf space. -/
  carrier : Type v
  /-- The projection. -/
  projection : F.manifold → carrier
  /-- It is surjective. -/
  surjective : ∀ c, ∃ x, projection x = c
  /-- Points of the same leaf have the same projection. -/
  same_leaf : ∀ x y, F.sameLeaf.r x y → Path (projection x) (projection y)
  /-- Points with the same projection are on the same leaf. -/
  separates : ∀ x y, Path (projection x) (projection y) → F.sameLeaf.r x y

/-- The quotient by the leaf relation is a leaf space. -/
noncomputable def quotientLeafSpace (F : FoliationData.{u}) : LeafSpace.{u, u} F where
  carrier := Quotient F.sameLeaf
  projection := Quotient.mk F.sameLeaf
  surjective := Quotient.exists_rep
  same_leaf := fun _ _ h => Path.stepChain (Quotient.sound h)
  separates := fun _ _ p => Quotient.exact p.toEq

/-- Two leaf spaces of the same foliation are in bijection. -/
noncomputable def LeafSpace.equiv {F : FoliationData.{u}} (A B : LeafSpace.{u, v} F) :
    A.carrier ≃ B.carrier where
  toFun := fun c => B.projection (A.surjective c).choose
  invFun := fun c => A.projection (B.surjective c).choose
  left_inv := fun c => by
    have h := B.separates _ _ (Path.stepChain
      (B.surjective (B.projection (A.surjective c).choose)).choose_spec)
    exact (A.same_leaf _ _ h).toEq.trans (A.surjective c).choose_spec
  right_inv := fun c => by
    have h := A.separates _ _ (Path.stepChain
      (A.surjective (A.projection (B.surjective c).choose)).choose_spec)
    exact (B.same_leaf _ _ h).toEq.trans (B.surjective c).choose_spec

/-- The foliation of the integer lattice by lines of slope `a`. -/
noncomputable def linearFoliation (a : Int) : FoliationData.{0} where
  manifold := Int × Int
  dim := 2
  codim := 1
  codim_le := by decide
  leafDim := 1
  leaf_dim_eq := Path.stepChain rfl
  sameLeaf :=
    { r := fun x y => ∃ t : Int, y = (x.1 + t, x.2 + a * t)
      iseqv :=
        { refl := fun x => ⟨0, by simp⟩
          symm := by
            rintro ⟨x, y⟩ _ ⟨t, rfl⟩
            exact ⟨-t, by ext <;> simp⟩
          trans := by
            rintro ⟨x, y⟩ _ _ ⟨t, rfl⟩ ⟨s, rfl⟩
            exact ⟨t + s, by ext <;> simp <;> ring⟩ } }

/-- Its leaf space is the line of values of `y - a x`. -/
noncomputable def linearLeafSpace (a : Int) : LeafSpace.{0, 0} (linearFoliation a) where
  carrier := Int
  projection := fun x : Int × Int => x.2 - a * x.1
  surjective := fun c => ⟨((0 : Int), c), by simp⟩
  same_leaf := by
    rintro ⟨x, y⟩ z h
    refine Path.stepChain ?_
    obtain ⟨t, rfl⟩ := h
    show y - a * x = y + a * t - a * (x + t)
    ring
  separates := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ p
    have h : y - a * x = y' - a * x' := p.toEq
    refine ⟨x' - x, ?_⟩
    ext
    · show x' = x + (x' - x)
      ring
    · show y' = y + a * (x' - x)
      linarith [mul_sub a x' x]

/-- The points `(0, 0)` and `(0, 1)` lie on different leaves. -/
theorem linear_leaves_distinct (a : Int) :
    ¬ (linearFoliation a).sameLeaf.r ((0 : Int), (0 : Int)) ((0 : Int), (1 : Int)) := by
  intro h
  have h1 : (0 : Int) - a * 0 = 1 - a * 0 := ((linearLeafSpace a).same_leaf _ _ h).toEq
  omega

/-- The second coordinate is constant on the leaves only for slope 0. -/
theorem second_coordinate_iff (a : Int) :
    (∀ x y : Int × Int, (linearFoliation a).sameLeaf.r x y → x.2 = y.2) ↔ a = 0 := by
  constructor
  · intro h
    have h1 := h (0, 0) (1, a) ⟨1, by simp⟩
    exact h1.symm
  · rintro rfl ⟨x, y⟩ _ ⟨t, rfl⟩
    simp

/-! ## Holonomy -/

/-- The suspension of a permutation of a transversal.  Going once around the base circle
moves a point of the transversal by the permutation, so the leaves meet the transversal in
its orbits.  A point stands for the place where a leaf meets the transversal. -/
noncomputable def suspension {T : Type u} (φ : Equiv.Perm T) : FoliationData.{u} where
  manifold := T
  dim := 2
  codim := 1
  codim_le := by decide
  leafDim := 1
  leaf_dim_eq := Path.stepChain rfl
  sameLeaf := Equiv.Perm.SameCycle.setoid φ

/-- One turn around the base, forwards or backwards. -/
inductive FoliationStep {T : Type u} (φ : Equiv.Perm T) : T → T → Type u
  /-- One turn forwards. -/
  | forward (x : T) : FoliationStep φ x (φ x)
  /-- One turn backwards. -/
  | backward (x : T) : FoliationStep φ (φ x) x

/-- A turn doesn't leave the leaf, so it gives a path in the leaf space. -/
noncomputable def FoliationStep.toPath {T : Type u} {φ : Equiv.Perm T} {x y : T}
    (s : FoliationStep φ x y) :
    Path ((quotientLeafSpace (suspension φ)).projection x)
      ((quotientLeafSpace (suspension φ)).projection y) :=
  (quotientLeafSpace (suspension φ)).same_leaf x y (by
    cases s with
    | forward => exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl φ _)
    | backward => exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl φ _))

/-- The return times of a point: the numbers of turns that lead back to it.  They stand for
the loops in the leaf.  This is not the holonomy group, which is the image of these loops
in the germs of maps of the transversal: for the identity every number is a return time,
but the holonomy is trivial. -/
def returnTimeSubgroup {T : Type u} (φ : Equiv.Perm T) (x : T) : AddSubgroup Int where
  carrier := {n | (φ ^ n) x = x}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    show (φ ^ (a + b)) x = x
    rw [zpow_add, Equiv.Perm.mul_apply, hb, ha]
  neg_mem' := by
    intro a ha
    show (φ ^ (-a)) x = x
    rw [zpow_neg, Equiv.Perm.inv_eq_iff_eq]
    exact Eq.symm ha

/-- Reeb stability for suspensions: if the holonomy has order dividing `n`, every leaf
meets the transversal in at most `n` points. -/
theorem suspension_sheets_le {T : Type u} (φ : Equiv.Perm T) (n : Nat) (hn : 0 < n)
    (h : φ ^ n = 1) (x y : T) (hxy : (suspension φ).sameLeaf.r x y) :
    ∃ i, i < n ∧ y = (φ ^ i) x := by
  obtain ⟨k, hk⟩ := (hxy : Equiv.Perm.SameCycle φ x y)
  have hn' : (n : Int) ≠ 0 := by omega
  have h1 := Int.emod_nonneg k hn'
  have h2 := Int.emod_lt_of_pos k (show (0 : Int) < n by omega)
  refine ⟨(k % n).toNat, by omega, ?_⟩
  rw [← hk]
  have h3 : φ ^ k = φ ^ (k % n) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k n]
    rw [zpow_add, zpow_mul, zpow_natCast, h, one_zpow, mul_one]
  rw [h3, ← zpow_natCast, Int.toNat_of_nonneg h1]

/-- The holonomy of the Möbius band: a reflection of the transversal. -/
def moebiusHolonomy : Equiv.Perm Int :=
  Equiv.neg Int

/-- Its square is the identity. -/
theorem moebius_sq : moebiusHolonomy ^ 2 = 1 := by
  ext x
  rw [pow_two]
  show - -x = x
  ring

/-- The core leaf meets the transversal in one point. -/
theorem moebius_core_leaf (y : Int) :
    (suspension moebiusHolonomy).sameLeaf.r (0 : Int) y ↔ y = 0 := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := suspension_sheets_le _ 2 (by decide) moebius_sq _ _ h
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rfl
    · rfl
  · rintro rfl
    exact Equiv.Perm.SameCycle.refl _ _

/-- Any other leaf meets it in two points: it covers the core leaf twice. -/
theorem moebius_other_leaf (x y : Int) :
    (suspension moebiusHolonomy).sameLeaf.r x y ↔ y = x ∨ y = -x := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := suspension_sheets_le _ 2 (by decide) moebius_sq _ _ h
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, rfl⟩

/-- For the identity every number is a return time. -/
theorem returnTimeSubgroup_one {T : Type u} (x : T) :
    returnTimeSubgroup (1 : Equiv.Perm T) x = ⊤ := by
  ext n
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  show ((1 : Equiv.Perm T) ^ n) x = x
  rw [one_zpow]
  rfl

/-- One turn leads back to the same point on the core leaf, and on no other leaf. -/
theorem moebius_one_turn (x : Int) :
    (1 : Int) ∈ returnTimeSubgroup moebiusHolonomy x ↔ x = 0 := by
  have h : (1 : Int) ∈ returnTimeSubgroup moebiusHolonomy x ↔ -x = x := Iff.rfl
  rw [h]
  omega

/-! ## Transverse Structure -/

/-- Names of kinds of transverse structures.  `TransverseStructure` doesn't use them, because only
some kinds are given by an invariant of pairs of points on a line. -/
inductive TransverseType : Type
  | smooth
  | riemannian
  | affine
  | projective
  | conformal
  | symplectic

/-- A transverse structure on the suspension of a permutation of the line, given by an invariant
of pairs of points that the holonomy preserves and that tells different points from equal ones.
Distances give a Riemannian structure and signs an orientation. -/
structure TransverseStructure (φ : Equiv.Perm Int) where
  /-- The invariant. -/
  invariant : Int → Int → Int
  /-- The holonomy preserves it. -/
  holonomy_preserves : ∀ x y, Path (invariant (φ x) (φ y)) (invariant x y)
  /-- A pair of different points has another value than a pair of equal points. -/
  separates : ∀ x y, invariant x y = invariant x x → x = y

/-- A constant function is not the invariant of a transverse structure. -/
theorem TransverseStructure.not_constant {φ : Equiv.Perm Int} (T : TransverseStructure φ)
    (c : Int) : ¬ ∀ x y, T.invariant x y = c := by
  intro h
  exact absurd (T.separates 0 1 ((h 0 1).trans (h 0 0).symm)) (by decide)

/-- A Riemannian foliation: the holonomy preserves distances. -/
def RiemannianFoliation (φ : Equiv.Perm Int) : Prop :=
  ∀ x y, |φ x - φ y| = |x - y|

/-- A transversely orientable foliation: the holonomy preserves the order. -/
def TransverselyOrientable (φ : Equiv.Perm Int) : Prop :=
  ∀ x y, x < y → φ x < φ y

/-- Distances are a transverse structure on a Riemannian foliation. -/
noncomputable def riemannianStructure (φ : Equiv.Perm Int) (h : RiemannianFoliation φ) :
    TransverseStructure φ where
  invariant := fun x y => |x - y|
  holonomy_preserves := fun x y => Path.stepChain (h x y)
  separates := fun x y hxy => by
    have h1 : |x - y| = |x - x| := hxy
    rw [sub_self, abs_zero, abs_eq_zero] at h1
    omega

/-- The sign of `x - y` is a transverse structure on a transversely orientable foliation. -/
noncomputable def orientedStructure (φ : Equiv.Perm Int) (h : TransverselyOrientable φ) :
    TransverseStructure φ where
  invariant := fun x y => (x - y).sign
  holonomy_preserves := fun x y => Path.stepChain (by
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · have h1 := h x y hxy
      rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg (by omega)]
    · rw [sub_self, sub_self]
    · have h1 := h y x hxy
      rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega)])
  separates := fun x y hxy => by
    have h1 : (x - y).sign = (x - x).sign := hxy
    rw [sub_self, Int.sign_zero, Int.sign_eq_zero_iff_zero] at h1
    omega

/-- The Möbius band is Riemannian. -/
theorem moebius_riemannian : RiemannianFoliation moebiusHolonomy := by
  intro x y
  show |-x - -y| = |x - y|
  rw [show -x - -y = -(x - y) by ring, abs_neg]

/-- It is not transversely orientable. -/
theorem moebius_not_orientable : ¬ TransverselyOrientable moebiusHolonomy := by
  intro h
  have h1 : (-0 : Int) < -1 := h 0 1 (by decide)
  omega

/-- A permutation that exchanges 0 and 1 and fixes 2 changes a distance, so its suspension
is not Riemannian. -/
theorem swap_not_riemannian : ¬ RiemannianFoliation (Equiv.swap 0 1) := by
  intro h
  exact absurd (h 0 2) (by decide)

/-- A Riemannian and transversely orientable foliation has a translation as holonomy. -/
theorem translation_of_riemannian_orientable (φ : Equiv.Perm Int)
    (h1 : RiemannianFoliation φ) (h2 : TransverselyOrientable φ) (x : Int) :
    φ x = x + φ 0 := by
  have ha := h1 x 0
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hb := h2 x 0 hx
    rw [abs_of_neg (by omega), abs_of_neg (by omega)] at ha
    omega
  · omega
  · have hb := h2 0 x hx
    rw [abs_of_pos (by omega), abs_of_pos (by omega)] at ha
    omega

/-! ## Reeb Foliation -/

/-- A Reeb component: a solid torus whose boundary is the only compact leaf. -/
structure ReebComponent where
  /-- The leaves. -/
  leaf : Type u
  /-- The boundary torus. -/
  boundaryLeaf : leaf
  /-- Compactness of the leaves. -/
  compact : leaf → Prop
  /-- Only the boundary leaf is compact. -/
  unique_compact : ∀ l, compact l ↔ l = boundaryLeaf

/-- The Reeb foliation of the sphere: two components with the same boundary leaf. -/
structure ReebFoliation where
  /-- The first component. -/
  component1 : ReebComponent.{u}
  /-- The second component. -/
  component2 : ReebComponent.{u}

/-- The leaves of the Reeb foliation: the two boundary leaves are glued. -/
def ReebFoliation.Leaves (R : ReebFoliation.{u}) : Type u :=
  Option ({l // l ≠ R.component1.boundaryLeaf} ⊕ {l // l ≠ R.component2.boundaryLeaf})

/-- Compactness of the leaves of the Reeb foliation. -/
def ReebFoliation.compact (R : ReebFoliation.{u}) : R.Leaves → Prop
  | none => R.component1.compact R.component1.boundaryLeaf
  | some (Sum.inl l) => R.component1.compact l.1
  | some (Sum.inr l) => R.component2.compact l.1

/-- The Reeb foliation has exactly one compact leaf. -/
theorem ReebFoliation.compact_iff (R : ReebFoliation.{u}) (l : R.Leaves) :
    R.compact l ↔ l = none := by
  match l with
  | none => exact ⟨fun _ => rfl, fun _ => (R.component1.unique_compact _).2 rfl⟩
  | some (Sum.inl l) =>
      exact ⟨fun h => absurd ((R.component1.unique_compact _).1 h) l.2, fun h => nomatch h⟩
  | some (Sum.inr l) =>
      exact ⟨fun h => absurd ((R.component2.unique_compact _).1 h) l.2, fun h => nomatch h⟩

/-- The standard component: its open leaves are planes, one for each angle. -/
def standardComponent (angles : Type) : ReebComponent.{0} where
  leaf := Option angles
  boundaryLeaf := none
  compact := fun l => l = none
  unique_compact := fun _ => Iff.rfl

/-- The sphere of dimension three, as the unit sphere in four real coordinates. -/
def ThreeSphere : Type :=
  {x : Fin 4 → ℝ // ∑ i, x i ^ 2 = 1}

instance : TopologicalSpace ThreeSphere :=
  inferInstanceAs (TopologicalSpace {x : Fin 4 → ℝ // ∑ i, x i ^ 2 = 1})

instance : T2Space ThreeSphere :=
  inferInstanceAs (T2Space {x : Fin 4 → ℝ // ∑ i, x i ^ 2 = 1})

/-- The conclusion of Novikov's theorem as data: a foliation of codimension one on the
3-sphere, with a compact leaf.  That such a leaf always exists is not proved here.  The
dimensions are numbers that the foliation carries, and are not derived from the
topology. -/
structure NovikovCompactLeaf where
  /-- The foliation. -/
  foliationData : FoliationData.{u}
  /-- It has codimension one. -/
  codim_one : Path foliationData.codim 1
  /-- The dimension of the manifold is three. -/
  dim_three : Path foliationData.dim 3
  /-- The topology of the manifold. -/
  topology : TopologicalSpace foliationData.manifold
  /-- The manifold is the sphere of dimension three. -/
  on_sphere : foliationData.manifold ≃ₜ ThreeSphere
  /-- The compact leaf. -/
  compactLeaf : Leaf foliationData
  /-- Its set of points is compact. -/
  isCompact_points : IsCompact compactLeaf.points

/-- The compact leaf is a closed set. -/
theorem NovikovCompactLeaf.isClosed_points (N : NovikovCompactLeaf.{u}) :
    @IsClosed _ N.topology N.compactLeaf.points := by
  let := N.topology
  have : T2Space N.foliationData.manifold := N.on_sphere.symm.t2Space
  exact N.isCompact_points.isClosed

/-- The compact leaf has dimension two. -/
noncomputable def NovikovCompactLeaf.leafDim_two (N : NovikovCompactLeaf.{u}) :
    Path N.foliationData.leafDim 2 :=
  Path.stepChain (by
    have h1 := N.foliationData.leaf_dim_eq.toEq
    rw [N.codim_one.toEq, N.dim_three.toEq] at h1
    omega)

/-! ## Foliation Depth -/

/-- The depth of the leaves of a foliation. -/
structure FoliationDepthData where
  /-- The leaves. -/
  leaf : Type u
  /-- `limit L M` says that `L` accumulates on `M`. -/
  limit : leaf → leaf → Prop
  /-- The depth. -/
  depth : leaf → Nat
  /-- A leaf has greater depth than the leaves it accumulates on. -/
  depth_lt : ∀ L M, limit L M → depth M < depth L

/-- A leaf that accumulates on itself has no depth.  So a foliation with a dense leaf has
infinite depth. -/
theorem FoliationDepthData.no_self_limit (F : FoliationDepthData.{u}) (L : F.leaf) :
    ¬ F.limit L L := fun h => lt_irrefl _ (F.depth_lt L L h)

/-- In a Reeb component the open leaves accumulate on the boundary leaf, so the depth is
1. -/
def reebDepth (angles : Type) : FoliationDepthData.{0} where
  leaf := (standardComponent angles).leaf
  limit := fun L M => L ≠ (none : Option angles) ∧ M = (none : Option angles)
  depth := fun L : Option angles => if L.isSome then 1 else 0
  depth_lt := by
    rintro (_ | L) (_ | M) ⟨h1, h2⟩
    · exact absurd rfl h1
    · exact absurd rfl h1
    · exact Nat.zero_lt_one
    · exact absurd h2 (by exact fun h => nomatch h)

/-- An open leaf of a Reeb component has depth at least 1 for every depth function. -/
theorem reeb_open_leaf_depth (F : FoliationDepthData.{u}) (L M : F.leaf)
    (h : F.limit L M) : 1 ≤ F.depth L := by
  have h1 := F.depth_lt L M h
  omega

end FoliationsPaths
end Topology
end Path
end ComputationalPaths
