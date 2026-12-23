/-
# Surgery Theory

This module formalizes the foundations of surgery theory in the computational
paths framework. We define surgery below the middle dimension, Wall groups,
the surgery exact sequence, normal maps, and Poincaré duality spaces.

## Mathematical Background

Surgery theory classifies manifolds within a homotopy type. Given a degree-one
normal map f : M → X, surgery modifies M to make f more connected:

1. **Surgery below middle dimension**: attach handles to kill homotopy groups
2. **Wall groups L_n(π)**: obstruction groups for surgery in dimension n
3. **Surgery exact sequence**: ... → S(X) → [X, G/O] → L_n(π₁X) → ...
4. **Normal maps**: degree-one maps with bundle data
5. **Poincaré duality spaces**: spaces satisfying Poincaré duality

The spaces and manifolds here are only recorded data, so a normal bordism between
any two normal maps exists (`normalInvariantSet_eq`).  The part of the theory that
is worked out is algebraic: in dimension `4k + 2` the surgery obstruction of a
simply connected problem is the Arf invariant of a quadratic form over ℤ/2.

## Key Results

| Definition/Theorem | Description |
|-------------------|-------------|
| `PoincareDualitySpace` | Poincaré duality space data |
| `PoincarePair` | Poincaré pair data, with duality relative to the boundary |
| `intervalPair` | The interval with its two endpoints, mod 2 |
| `intervalPair_no_absolute_duality` | The interval has no absolute duality |
| `NormalMap` | Normal map (degree-one map with bundle data) |
| `SurgeryData` | Surgery on a manifold |
| `WallGroup` | Wall L-groups |
| `SurgeryExactSequence` | Surgery exact sequence |
| `surgery_identity_normal` | A map recorded with degree one is a normal map |
| `surgery_kills_homotopy` | Surgery raises the connectivity by one |
| `not_of_obstruction_ne_zero` | A nonzero obstruction rules out a manifold structure |
| `arf_eq_of_iso` | The Arf invariant is an isomorphism invariant |
| `hyperbolic_not_iso_elliptic` | Two forms with the same bilinear form that differ |
| `cubic_not_quadratic` | The cubic `x y z` is not a quadratic form |

## References

- Wall, "Surgery on Compact Manifolds"
- Browder, "Surgery on Simply-Connected Manifolds"
- Ranicki, "Algebraic and Geometric Surgery"
-/

import ComputationalPaths.Path.Homotopy.PoincareDuality
import ComputationalPaths.Path.Homotopy.HomologicalAlgebra
import ComputationalPaths.Path.Homotopy.FundamentalGroup
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace SurgeryTheory

open PoincareDuality HomologicalAlgebra

universe u

/-! ## Poincaré Duality Spaces

A Poincaré duality space is a space X of formal dimension n with
a fundamental class [X] ∈ H_n(X) such that cap product with [X]
gives isomorphisms H^k(X) → H_{n-k}(X).
-/

/-- A finite CW complex model (abstract). -/
structure FiniteCWData where
  /-- Number of cells at each dimension. -/
  cells : Nat → Nat
  /-- Finite: zero cells above some dimension. -/
  finite : ∃ N : Nat, ∀ n, n > N → cells n = 0

/-- A space with its homology and cohomology, before any duality is asked for. -/
structure SpaceData where
  /-- Underlying type. -/
  carrier : Type u
  /-- Basepoint. -/
  base : carrier
  /-- Fundamental group (abstract). -/
  pi1 : Type u
  /-- CW structure. -/
  cw : FiniteCWData
  /-- Homology groups. -/
  homology : Nat → Type u
  /-- Cohomology groups. -/
  cohomology : Nat → Type u

/-- A Poincaré duality space of formal dimension n. -/
structure PoincareDualitySpace (n : Nat) extends SpaceData.{u} where
  /-- The fundamental class [X] ∈ H_n. -/
  fundamentalClass : homology n
  /-- Duality map: H^k → H_{n-k}. -/
  dualityMap : (k : Nat) → cohomology k → homology (n - k)
  /-- Duality inverse. -/
  dualityInv : (k : Nat) → homology (n - k) → cohomology k
  /-- The round trip on cohomology, up to the formal dimension. -/
  duality_left_inv : ∀ k, k ≤ n → ∀ x, Path (dualityInv k (dualityMap k x)) x
  /-- The round trip on homology, up to the formal dimension. -/
  duality_right_inv : ∀ k, k ≤ n → ∀ y, Path (dualityMap k (dualityInv k y)) y

/-- A Poincaré duality pair (X, ∂X) of formal dimension n.  Duality is relative to the
boundary: H^k(X) ≅ H_{n-k}(X, ∂X) and H^k(X, ∂X) ≅ H_{n-k}(X).  The space X itself
need not satisfy Poincaré duality. -/
structure PoincarePair.{u_1} (n : Nat) where
  /-- The space X. -/
  space : SpaceData.{u_1}
  /-- The boundary ∂X. -/
  boundary : Type u
  /-- Inclusion ∂X → X. -/
  inclusion : boundary → space.carrier
  /-- Recorded formal dimension of the boundary `∂X`.  It is an integer, because the
  empty boundary of a pair of dimension 0 has dimension -1. -/
  boundaryDim : Int
  /-- The boundary has one dimension less than the space. -/
  boundary_dim : Path (boundaryDim + 1) (n : Int)
  /-- A boundary of negative dimension is empty. -/
  boundary_empty : boundaryDim < 0 → boundary → False
  /-- Relative homology groups H_k(X, ∂X). -/
  relHomology : Nat → Type u_1
  /-- Relative cohomology groups H^k(X, ∂X). -/
  relCohomology : Nat → Type u_1
  /-- The fundamental class [X, ∂X] ∈ H_n(X, ∂X). -/
  fundamentalClass : relHomology n
  /-- Duality map: H^k(X) → H_{n-k}(X, ∂X). -/
  dualityMap : (k : Nat) → space.cohomology k → relHomology (n - k)
  /-- Its inverse. -/
  dualityInv : (k : Nat) → relHomology (n - k) → space.cohomology k
  /-- The round trip on cohomology, up to the formal dimension. -/
  duality_left_inv : ∀ k, k ≤ n → ∀ x, Path (dualityInv k (dualityMap k x)) x
  /-- The round trip on relative homology, up to the formal dimension. -/
  duality_right_inv : ∀ k, k ≤ n → ∀ y, Path (dualityMap k (dualityInv k y)) y
  /-- Duality map: H^k(X, ∂X) → H_{n-k}(X). -/
  relDualityMap : (k : Nat) → relCohomology k → space.homology (n - k)
  /-- Its inverse. -/
  relDualityInv : (k : Nat) → space.homology (n - k) → relCohomology k
  /-- The round trip on relative cohomology, up to the formal dimension. -/
  relDuality_left_inv : ∀ k, k ≤ n → ∀ x, Path (relDualityInv k (relDualityMap k x)) x
  /-- The round trip on homology, up to the formal dimension. -/
  relDuality_right_inv : ∀ k, k ≤ n → ∀ y, Path (relDualityMap k (relDualityInv k y)) y

/-- A Poincaré duality space is a Poincaré pair with empty boundary, in every
dimension including 0. -/
noncomputable def PoincareDualitySpace.closedPair {n : Nat}
    (X : PoincareDualitySpace.{u} n) : PoincarePair.{u, u} n where
  space := X.toSpaceData
  boundary := PEmpty
  inclusion := fun x => PEmpty.elim x
  boundaryDim := (n : Int) - 1
  boundary_dim := Path.stepChain (Int.sub_add_cancel (n : Int) 1)
  boundary_empty := fun _ x => PEmpty.elim x
  relHomology := X.homology
  relCohomology := X.cohomology
  fundamentalClass := X.fundamentalClass
  dualityMap := X.dualityMap
  dualityInv := X.dualityInv
  duality_left_inv := X.duality_left_inv
  duality_right_inv := X.duality_right_inv
  relDualityMap := X.dualityMap
  relDualityInv := X.dualityInv
  relDuality_left_inv := X.duality_left_inv
  relDuality_right_inv := X.duality_right_inv

/-- The number of cells of a point. -/
def pointCells : Nat → Nat
  | 0 => 1
  | _ + 1 => 0

/-- A point has one class mod 2, in degree 0. -/
def pointBits : Nat → Bool
  | 0 => true
  | _ + 1 => false

/-- The point is a Poincaré duality space of dimension 0, mod 2. -/
noncomputable def pointSpace : PoincareDualitySpace.{0} 0 where
  carrier := Unit
  base := ()
  pi1 := Unit
  cw :=
    { cells := pointCells
      finite := ⟨0, fun n hn => by
        match n, hn with
        | _ + 1, _ => rfl⟩ }
  homology := (groupsOfBits pointBits).homology
  cohomology := (groupsOfBits pointBits).cohomology
  fundamentalClass := ⟨true, fun _ => rfl⟩
  dualityMap := fun k x => moveClass (k ≤ 0) (fun hk => by rw [Nat.le_zero.mp hk]) x
  dualityInv := fun k y => moveClass (k ≤ 0) (fun hk => by rw [Nat.le_zero.mp hk]) y
  duality_left_inv := fun _ hk x => Path.stepChain (moveClass_moveClass _ _ _ hk x)
  duality_right_inv := fun _ hk y => Path.stepChain (moveClass_moveClass _ _ _ hk y)

/-- The point with empty boundary is a Poincaré pair of dimension 0, and its boundary
has dimension -1. -/
noncomputable def pointPair_boundaryDim : Path pointSpace.closedPair.boundaryDim (-1) :=
  Path.stepChain (by decide)

/-- The cells of the interval: two endpoints and one edge. -/
inductive IntervalCell where
  | left
  | right
  | edge

/-- The number of cells of the interval in each dimension. -/
def intervalCells : Nat → Nat
  | 0 => 2
  | 1 => 1
  | _ + 2 => 0

/-- The interval relative to its endpoints has one class mod 2, in degree 1. -/
def relIntervalBits : Nat → Bool
  | 0 => false
  | 1 => true
  | _ + 2 => false

/-- The degrees of the classes of the interval and of the interval relative to its
endpoints are exchanged by `k ↦ 1 - k`. -/
theorem intervalBits_dual (k : Nat) (hk : k ≤ 1) :
    intervalBits k = relIntervalBits (1 - k) ∧
      relIntervalBits k = intervalBits (1 - k) := by
  match k, hk with
  | 0, _ => exact ⟨rfl, rfl⟩
  | 1, _ => exact ⟨rfl, rfl⟩

/-- The interval with its two endpoints is a Poincaré pair of dimension 1, mod 2. -/
noncomputable def intervalPair : PoincarePair.{0, 0} 1 where
  space :=
    { carrier := IntervalCell
      base := IntervalCell.left
      pi1 := Unit
      cw :=
        { cells := intervalCells
          finite := ⟨1, fun n hn => by
            match n, hn with
            | 1, h => exact absurd h (Nat.lt_irrefl 1)
            | _ + 2, _ => rfl⟩ }
      homology := (groupsOfBits intervalBits).homology
      cohomology := (groupsOfBits intervalBits).cohomology }
  boundary := Bool
  inclusion := fun b => if b then IntervalCell.right else IntervalCell.left
  boundaryDim := 0
  boundary_dim := Path.stepChain (by decide)
  boundary_empty := fun h _ => absurd h (by decide)
  relHomology := (groupsOfBits relIntervalBits).homology
  relCohomology := (groupsOfBits relIntervalBits).cohomology
  fundamentalClass := ⟨true, fun _ => rfl⟩
  dualityMap := fun k x => moveClass (k ≤ 1) (fun hk => (intervalBits_dual k hk).1) x
  dualityInv := fun k y =>
    moveClass (k ≤ 1) (fun hk => (intervalBits_dual k hk).1.symm) y
  duality_left_inv := fun _ hk x => Path.stepChain (moveClass_moveClass _ _ _ hk x)
  duality_right_inv := fun _ hk y => Path.stepChain (moveClass_moveClass _ _ _ hk y)
  relDualityMap := fun k x => moveClass (k ≤ 1) (fun hk => (intervalBits_dual k hk).2) x
  relDualityInv := fun k y =>
    moveClass (k ≤ 1) (fun hk => (intervalBits_dual k hk).2.symm) y
  relDuality_left_inv := fun _ hk x => Path.stepChain (moveClass_moveClass _ _ _ hk x)
  relDuality_right_inv := fun _ hk y => Path.stepChain (moveClass_moveClass _ _ _ hk y)

/-- The space of this pair is not a Poincaré duality space of dimension 1: H¹ has one
element and H₀ has two. -/
theorem intervalPair_no_absolute_duality :
    ¬ ∃ X : PoincareDualitySpace.{0} 1, X.toSpaceData = intervalPair.space := by
  rintro ⟨X, hX⟩
  have key : ∀ S : SpaceData.{0}, S = intervalPair.space →
      (∀ x y : S.cohomology 1, x = y) ∧ ¬ ∀ a b : S.homology 0, a = b := by
    rintro S rfl
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩
      cases x with
      | true => exact absurd (hx rfl) (by decide)
      | false =>
        cases y with
        | true => exact absurd (hy rfl) (by decide)
        | false => rfl
    · intro h
      have h' := _root_.congrArg Subtype.val
        (h ⟨true, fun _ => rfl⟩ ⟨false, fun h => Bool.noConfusion h⟩)
      exact Bool.noConfusion h'
  obtain ⟨h1, h2⟩ := key X.toSpaceData hX
  exact h2 (fun a b =>
    (X.duality_right_inv 1 (Nat.le_refl 1) a).toEq.symm.trans
      ((_root_.congrArg (X.dualityMap 1) (h1 _ _)).trans
        (X.duality_right_inv 1 (Nat.le_refl 1) b).toEq))

/-! ## Normal Maps

A normal map is a degree-one map f : M → X together with
a stable bundle map covering f.
-/

/-- Abstract manifold with structure group data. -/
structure ManifoldWithStructure (n : Nat) where
  /-- Carrier type. -/
  carrier : Type u
  /-- Recorded dimension of the manifold. -/
  dimension : Nat
  /-- The recorded dimension is `n`. -/
  dim_eq : Path dimension n
  /-- Normal bundle data (abstract). -/
  normalBundle : Type u

/-- A degree-one normal map f : M → X. -/
structure NormalMap (n : Nat) where
  /-- Source manifold M. -/
  source : ManifoldWithStructure.{u} n
  /-- Target Poincaré duality space X. -/
  target : PoincareDualitySpace.{u} n
  /-- The map f : M → X. -/
  map : source.carrier → target.carrier
  /-- Bundle data: stable isomorphism of normal bundles. -/
  bundleData : Type u
  /-- The mapping degree `deg f`. -/
  degree : Int
  /-- Degree one: `f_*[M] = [X]`. -/
  degree_one : Path degree 1

/-- Normal bordism between normal maps. -/
structure NormalBordism {n : Nat} (f g : NormalMap.{u} n) where
  /-- The cobordism. -/
  cobordism : Type u
  /-- Left boundary. -/
  leftBdy : f.source.carrier → cobordism
  /-- Right boundary. -/
  rightBdy : g.source.carrier → cobordism
  /-- Recorded dimension of the bordism. -/
  dimension : Nat
  /-- The bordism has one dimension more than its ends. -/
  dim_eq : Path dimension (n + 1)

/-- The set of normal invariants [X, G/O]: normal maps with target `X`, up to
normal bordism. -/
noncomputable def NormalInvariantSet (n : Nat) (X : PoincareDualitySpace.{u} n) :
    Type (u + 1) :=
  Quot (fun (f g : {h : NormalMap.{u} n // h.target = X}) =>
    Nonempty (NormalBordism.{u} f.1 g.1))

/-- The recorded data of a bordism puts no condition on its ends, so in this model
all normal maps to `X` are bordant.  The surgery obstruction below is what a bordism
of actual manifolds would have to preserve. -/
theorem normalInvariantSet_eq (n : Nat) (X : PoincareDualitySpace.{u} n)
    (x y : NormalInvariantSet n X) : x = y := by
  induction x using Quot.ind with
  | _ f =>
    induction y using Quot.ind with
    | _ g =>
      exact Quot.sound
        ⟨{ cobordism := PUnit
           leftBdy := fun _ => PUnit.unit
           rightBdy := fun _ => PUnit.unit
           dimension := n + 1
           dim_eq := Path.refl (n + 1) }⟩

/-- Any map from `M` to `X`, recorded with degree one, is a normal map. -/
theorem surgery_identity_normal (n : Nat) (M : ManifoldWithStructure.{u} n)
    (X : PoincareDualitySpace.{u} n) (f : M.carrier → X.carrier) :
    ∃ nm : NormalMap.{u} n, nm.source = M ∧ nm.target = X := by
  exact ⟨{
    source := M
    target := X
    map := f
    bundleData := PUnit
    degree := 1
    degree_one := Path.refl 1
  }, rfl, rfl⟩

/-! ## Surgery Below the Middle Dimension -/

/-- Surgery data: modifying M by removing S^k × D^{n-k} and gluing D^{k+1} × S^{n-k-1}. -/
structure SurgeryData.{u_1, u_2} (n : Nat) where
  /-- The manifold being modified. -/
  source : ManifoldWithStructure.{u_1} n
  /-- The surgery dimension k. -/
  surgeryDim : Nat
  /-- k < n (surgery below the top dimension). -/
  dim_bound : surgeryDim < n
  /-- The embedded sphere S^k × D^{n-k} to remove. -/
  embeddedSphere : Type u
  /-- The resulting manifold after surgery. -/
  result : ManifoldWithStructure.{u_2} n

/-- Surgery below the middle dimension: for k < n/2, surgery on a k-connected
    normal map produces a (k+1)-connected normal map. -/
structure SurgeryBelowMiddle.{u_1, u_2, u_3, u_4} (n : Nat) where
  /-- The normal map. -/
  normalMap : NormalMap.{u_1} n
  /-- Current connectivity. -/
  connectivity : Nat
  /-- Below middle dimension. -/
  below_middle : 2 * connectivity < n
  /-- Surgery improves connectivity. -/
  improved : SurgeryData.{u_2, u_3, u_4} n
  /-- The resulting normal map has higher connectivity. -/
  improved_connectivity : Nat
  /-- Connectivity increased by 1. -/
  connectivity_improved : improved_connectivity = connectivity + 1

/-- Surgery kills homotopy groups below the middle dimension. -/
theorem surgery_kills_homotopy (n : Nat) (S : SurgeryBelowMiddle n) :
    S.improved_connectivity = S.connectivity + 1 :=
  S.connectivity_improved

/-! ## Wall Groups -/

/-- Group ring data ℤ[π]. -/
structure GroupRingData where
  /-- The fundamental group π. -/
  pi : Type u
  /-- Group multiplication. -/
  mul : pi → pi → pi
  /-- Group identity. -/
  one : pi
  /-- Group inverse. -/
  inv : pi → pi
  /-- Elements of ℤ[π]. -/
  carrier : Type u
  /-- Zero. -/
  zero : carrier
  /-- Addition. -/
  add : carrier → carrier → carrier
  /-- Ring multiplication. -/
  ringMul : carrier → carrier → carrier
  /-- Ring unit. -/
  ringOne : carrier

/-- Involution on ℤ[π]: g ↦ w(g)g⁻¹ where w : π → {±1} is the orientation character. -/
structure InvolutionData (R : GroupRingData) where
  /-- The involution. -/
  invol : R.carrier → R.carrier
  /-- The involution is an involution (Path-witnessed). -/
  invol_invol : ∀ x, Path (invol (invol x)) x

/-- The data of a quadratic form over ℤ[π] with involution.  No relation between
    the two forms is recorded here; see `QuadraticRefinement` for ℤ/2. -/
structure QuadraticForm (R : GroupRingData) where
  /-- The module. -/
  module : Type u
  /-- Zero. -/
  zero : module
  /-- Addition. -/
  add : module → module → module
  /-- The quadratic form. -/
  form : module → R.carrier
  /-- The associated bilinear form. -/
  bilinear : module → module → R.carrier

/-- Wall L-groups L_n(π, w). -/
structure WallGroup.{u_1} (n : Nat) where
  /-- The group ring. -/
  groupRing : GroupRingData.{u_1}
  /-- The involution. -/
  involution : InvolutionData groupRing
  /-- The carrier of L_n. -/
  carrier : Type u
  /-- Zero element. -/
  zero : carrier
  /-- Addition. -/
  add : carrier → carrier → carrier
  /-- Negation. -/
  neg : carrier → carrier
  /-- Associativity (Path-witnessed). -/
  add_assoc : ∀ a b c, Path (add (add a b) c) (add a (add b c))
  /-- Left identity (Path-witnessed). -/
  zero_add : ∀ a, Path (add zero a) a
  /-- Left inverse (Path-witnessed). -/
  neg_add : ∀ a, Path (add (neg a) a) zero

/-- L-groups are 4-periodic: L_n ≅ L_{n+4}. -/
structure LGroupPeriodicity.{u_1, u_2, u_3, u_4} (n : Nat) where
  /-- L_n data. -/
  ln : WallGroup.{u_1, u_2} n
  /-- L_{n+4} data. -/
  ln4 : WallGroup.{u_3, u_4} (n + 4)
  /-- The periodicity isomorphism. -/
  forward : ln.carrier → ln4.carrier
  /-- The inverse. -/
  backward : ln4.carrier → ln.carrier
  /-- Round-trip (Path-witnessed). -/
  left_inv : ∀ x, Path (backward (forward x)) x
  /-- Round-trip (Path-witnessed). -/
  right_inv : ∀ x, Path (forward (backward x)) x

/-! ## Surgery Exact Sequence -/

/-- The surgery exact sequence:
    ... → L_{n+1}(π₁X) → S(X) → [X, G/O] → L_n(π₁X). -/
structure SurgeryExactSequence.{u_1, u_2, u_3, u_4, u_5} (n : Nat) where
  /-- The target space X. -/
  target : PoincareDualitySpace.{u_1} n
  /-- The Wall group L_n(π₁X). -/
  wallGroup : WallGroup.{u_2, u_3} n
  /-- The Wall group L_{n+1}(π₁X). -/
  wallGroupNext : WallGroup.{u_4, u_5} (n + 1)
  /-- The structure set S(X). -/
  structureSet : Type (u + 1)
  /-- The normal invariant set [X, G/O]. -/
  normalInvariants : Type (u + 1)
  /-- Map: L_{n+1} → S(X). -/
  mapFromWallNext : wallGroupNext.carrier → structureSet
  /-- Map: S(X) → [X, G/O]. -/
  mapToNormal : structureSet → normalInvariants
  /-- Map: [X, G/O] → L_n(π₁X) (surgery obstruction). -/
  surgeryObstruction : normalInvariants → wallGroup.carrier
  /-- Exactness at [X, G/O]: a normal invariant comes from a manifold structure
  exactly when its surgery obstruction vanishes. -/
  exact_at_normal : ∀ x, surgeryObstruction x = wallGroup.zero ↔
    ∃ s, mapToNormal s = x

/-- A normal invariant with nonzero surgery obstruction doesn't come from a manifold
structure on `X`. -/
theorem not_of_obstruction_ne_zero {n : Nat} (S : SurgeryExactSequence n)
    (x : S.normalInvariants) (h : S.surgeryObstruction x ≠ S.wallGroup.zero) :
    ¬ ∃ s, S.mapToNormal s = x :=
  fun hs => h ((S.exact_at_normal x).2 hs)

/-- The surgery obstruction of a manifold structure is zero. -/
noncomputable def obstruction_of_structure {n : Nat} (S : SurgeryExactSequence n)
    (s : S.structureSet) :
    Path (S.surgeryObstruction (S.mapToNormal s)) S.wallGroup.zero :=
  Path.stepChain ((S.exact_at_normal _).2 ⟨s, rfl⟩)

/-- The surgery obstruction lands in the Wall group, whose addition is
    associative. -/
noncomputable def surgery_obstruction_add_assoc (n : Nat)
    (S : SurgeryExactSequence n) (a b c : S.wallGroup.carrier) :
    Path (S.wallGroup.add (S.wallGroup.add a b) c)
      (S.wallGroup.add a (S.wallGroup.add b c)) :=
  S.wallGroup.add_assoc a b c

/-- The zero of the Wall group is a left unit. -/
noncomputable def surgery_obstruction_zero_add (n : Nat)
    (S : SurgeryExactSequence n) (a : S.wallGroup.carrier) :
    Path (S.wallGroup.add S.wallGroup.zero a) a :=
  S.wallGroup.zero_add a

/-! ## s-Cobordism Theorem -/

/-- An h-cobordism: a cobordism where both inclusions are homotopy equivalences. -/
structure HCobordism.{u_1, u_2, u_3} (n : Nat) where
  /-- Left boundary manifold. -/
  left : ManifoldWithStructure.{u_1} n
  /-- Right boundary manifold. -/
  right : ManifoldWithStructure.{u_2} n
  /-- The cobordism manifold. -/
  cobordism : ManifoldWithStructure.{u_3} (n + 1)
  /-- Recorded rank of the left relative homology (`0` for an h-cobordism). -/
  leftRank : Nat
  /-- Recorded rank of the right relative homology (`0` for an h-cobordism). -/
  rightRank : Nat
  /-- The left inclusion is a homology equivalence. -/
  leftHE : Path leftRank 0
  /-- The right inclusion is a homology equivalence. -/
  rightHE : Path rightRank 0

/-- Whitehead torsion of an h-cobordism. -/
structure WhiteheadTorsion (n : Nat) (W : HCobordism n) where
  /-- The Whitehead group Wh(π₁). -/
  whiteheadGroup : Type u
  /-- The torsion element. -/
  torsion : whiteheadGroup
  /-- Zero torsion. -/
  zero : whiteheadGroup

/-- s-Cobordism theorem: an h-cobordism with trivial Whitehead torsion
    is diffeomorphic to the product M × [0,1] (for n ≥ 5). -/
structure SCobordismTheorem.{u_1, u_2, u_3, u_4} (n : Nat) where
  /-- Dimension hypothesis. -/
  dim_ge_5 : n ≥ 5
  /-- The h-cobordism. -/
  hcob : HCobordism.{u_1, u_2, u_3} n
  /-- Its torsion. -/
  torsion : WhiteheadTorsion.{u_4, _, _, _} n hcob
  /-- Torsion is trivial. -/
  torsion_trivial : Path torsion.torsion torsion.zero
  /-- Recorded dimension of the product collar `M × [0,1]`. -/
  productDim : Nat
  /-- The product with an interval has one dimension more than `M`. -/
  isProduct : Path productDim (n + 1)

/-- The collar in the s-cobordism theorem has the dimension of the h-cobordism. -/
noncomputable def scobordism_product_path {n : Nat} (S : SCobordismTheorem n) :
    Path S.productDim S.hcob.cobordism.dimension :=
  Path.trans S.isProduct (Path.symm S.hcob.cobordism.dim_eq)

/-! ## The Arf invariant

A quadratic refinement of a bilinear form over ℤ/2 is not determined by the form.
The Arf invariant, the value that the refinement takes most often, separates two of
them on (ℤ/2)², and it is the surgery obstruction in dimension `4k + 2`. -/

/-- A quadratic form with its bilinear form, on a vector space over ℤ/2.  ℤ/2 is `Bool`
with exclusive or as addition, and a vector space over it is a commutative group in
which every element is its own negative. -/
structure QuadraticRefinement (V : Type u) where
  /-- The zero vector. -/
  zero : V
  /-- Addition of vectors. -/
  add : V → V → V
  /-- Addition is associative. -/
  add_assoc : ∀ u v w, Path (add (add u v) w) (add u (add v w))
  /-- Addition is commutative. -/
  add_comm : ∀ u v, Path (add u v) (add v u)
  /-- Zero is neutral. -/
  zero_add : ∀ v, Path (add zero v) v
  /-- Every vector is its own negative. -/
  add_self : ∀ v, Path (add v v) zero
  /-- The quadratic form. -/
  form : V → Bool
  /-- The bilinear form. -/
  bilinear : V → V → Bool
  /-- The bilinear form is additive in the first argument. -/
  bilinear_add_left : ∀ u v w,
    Path (bilinear (add u v) w) (xor (bilinear u w) (bilinear v w))
  /-- The bilinear form is additive in the second argument. -/
  bilinear_add_right : ∀ u v w,
    Path (bilinear u (add v w)) (xor (bilinear u v) (bilinear u w))
  /-- The bilinear form is the deviation of the quadratic form from being
  additive. -/
  polarization : ∀ u v, Path (form (add u v)) (xor (xor (form u) (form v)) (bilinear u v))

/-- A quadratic form vanishes at zero. -/
theorem QuadraticRefinement.form_zero {V : Type u} (Q : QuadraticRefinement V) :
    Q.form Q.zero = false := by
  have h := (Q.polarization Q.zero Q.zero).toEq
  have hb := (Q.bilinear_add_left Q.zero Q.zero Q.zero).toEq
  rw [(Q.zero_add Q.zero).toEq] at h hb
  revert h hb
  cases Q.form Q.zero <;> cases Q.bilinear Q.zero Q.zero <;> decide

/-- Addition on (ℤ/2)³. -/
def addTriple (u v : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (xor u.1 v.1, xor u.2.1 v.2.1, xor u.2.2 v.2.2)

/-- The cubic `x y z` on (ℤ/2)³ is not a quadratic form: its deviation from being
additive is not bilinear. -/
theorem cubic_not_quadratic :
    ¬ ∃ Q : QuadraticRefinement (Bool × Bool × Bool),
        Q.add = addTriple ∧ Q.form = fun v => v.1 && (v.2.1 && v.2.2) := by
  rintro ⟨Q, ha, hf⟩
  have hp := fun u v => (Q.polarization u v).toEq
  have hb := (Q.bilinear_add_left (true, false, false) (false, true, false)
    (false, false, true)).toEq
  have h1 := hp (true, true, false) (false, false, true)
  have h2 := hp (true, false, false) (false, false, true)
  have h3 := hp (false, true, false) (false, false, true)
  rw [ha] at hb h1 h2 h3
  rw [hf] at h1 h2 h3
  simp only [addTriple, Bool.xor_false, Bool.false_xor, Bool.and_true,
    Bool.and_false] at hb h1 h2 h3
  rw [← h1, ← h2, ← h3] at hb
  exact Bool.noConfusion hb

/-- The Arf invariant: whether the form takes the value 1 more often than 0. -/
def arf {V : Type u} [Fintype V] (q : V → Bool) : Bool :=
  decide (Fintype.card V < 2 * Fintype.card {v // q v = true})

/-- Isomorphic quadratic forms have the same Arf invariant. -/
theorem arf_eq_of_iso {V W : Type u} [Fintype V] [Fintype W]
    (q : V → Bool) (q' : W → Bool) (e : V ≃ W) (h : ∀ v, q' (e v) = q v) :
    arf q = arf q' := by
  have h1 : Fintype.card V = Fintype.card W := Fintype.card_congr e
  have h2 : Fintype.card {v // q v = true} = Fintype.card {w // q' w = true} :=
    Fintype.card_congr (e.subtypeEquiv (fun v => by rw [h v]))
  unfold arf
  rw [h1, h2]

/-- Addition on (ℤ/2)². -/
def addPair (u v : Bool × Bool) : Bool × Bool :=
  (xor u.1 v.1, xor u.2 v.2)

/-- The hyperbolic bilinear form on (ℤ/2)². -/
def pairing (u v : Bool × Bool) : Bool :=
  xor (u.1 && v.2) (u.2 && v.1)

/-- `addPair` is associative. -/
theorem addPair_assoc (u v w : Bool × Bool) :
    addPair (addPair u v) w = addPair u (addPair v w) := by
  rcases u with ⟨_ | _, _ | _⟩ <;> rcases v with ⟨_ | _, _ | _⟩ <;>
    rcases w with ⟨_ | _, _ | _⟩ <;> rfl

/-- `addPair` is commutative. -/
theorem addPair_comm (u v : Bool × Bool) : addPair u v = addPair v u := by
  rcases u with ⟨_ | _, _ | _⟩ <;> rcases v with ⟨_ | _, _ | _⟩ <;> rfl

/-- The zero pair is neutral. -/
theorem zero_addPair (v : Bool × Bool) : addPair (false, false) v = v := by
  rcases v with ⟨_ | _, _ | _⟩ <;> rfl

/-- Every pair is its own negative. -/
theorem addPair_self (v : Bool × Bool) : addPair v v = (false, false) := by
  rcases v with ⟨_ | _, _ | _⟩ <;> rfl

/-- `pairing` is additive in the first argument. -/
theorem pairing_add_left (u v w : Bool × Bool) :
    pairing (addPair u v) w = xor (pairing u w) (pairing v w) := by
  rcases u with ⟨_ | _, _ | _⟩ <;> rcases v with ⟨_ | _, _ | _⟩ <;>
    rcases w with ⟨_ | _, _ | _⟩ <;> rfl

/-- `pairing` is additive in the second argument. -/
theorem pairing_add_right (u v w : Bool × Bool) :
    pairing u (addPair v w) = xor (pairing u v) (pairing u w) := by
  rcases u with ⟨_ | _, _ | _⟩ <;> rcases v with ⟨_ | _, _ | _⟩ <;>
    rcases w with ⟨_ | _, _ | _⟩ <;> rfl

/-- The hyperbolic form `x y`. -/
noncomputable def hyperbolicForm : QuadraticRefinement (Bool × Bool) where
  zero := (false, false)
  add := addPair
  add_assoc := fun u v w => Path.stepChain (addPair_assoc u v w)
  add_comm := fun u v => Path.stepChain (addPair_comm u v)
  zero_add := fun v => Path.stepChain (zero_addPair v)
  add_self := fun v => Path.stepChain (addPair_self v)
  form := fun v => v.1 && v.2
  bilinear := pairing
  bilinear_add_left := fun u v w => Path.stepChain (pairing_add_left u v w)
  bilinear_add_right := fun u v w => Path.stepChain (pairing_add_right u v w)
  polarization := fun u v => Path.stepChain (by revert u v; decide)

/-- The elliptic form `x² + x y + y²`. -/
noncomputable def ellipticForm : QuadraticRefinement (Bool × Bool) where
  zero := (false, false)
  add := addPair
  add_assoc := fun u v w => Path.stepChain (addPair_assoc u v w)
  add_comm := fun u v => Path.stepChain (addPair_comm u v)
  zero_add := fun v => Path.stepChain (zero_addPair v)
  add_self := fun v => Path.stepChain (addPair_self v)
  form := fun v => xor (xor v.1 (v.1 && v.2)) v.2
  bilinear := pairing
  bilinear_add_left := fun u v w => Path.stepChain (pairing_add_left u v w)
  bilinear_add_right := fun u v w => Path.stepChain (pairing_add_right u v w)
  polarization := fun u v => Path.stepChain (by revert u v; decide)

/-- The hyperbolic form has Arf invariant 0. -/
theorem arf_hyperbolic : arf hyperbolicForm.form = false := by
  show arf (fun v : Bool × Bool => v.1 && v.2) = false
  decide

/-- The elliptic form has Arf invariant 1. -/
theorem arf_elliptic : arf ellipticForm.form = true := by
  show arf (fun v : Bool × Bool => xor (xor v.1 (v.1 && v.2)) v.2) = true
  decide

/-- The two forms have the same bilinear form. -/
noncomputable def hyperbolic_elliptic_bilinear :
    Path hyperbolicForm.bilinear ellipticForm.bilinear :=
  Path.refl pairing

/-- They are not isomorphic, even as functions on a set. -/
theorem hyperbolic_not_iso_elliptic :
    ¬ ∃ e : (Bool × Bool) ≃ (Bool × Bool),
        ∀ v, ellipticForm.form (e v) = hyperbolicForm.form v := by
  rintro ⟨e, he⟩
  have h := arf_eq_of_iso _ _ e he
  rw [arf_hyperbolic, arf_elliptic] at h
  exact Bool.noConfusion h

/-- The orthogonal sum of two forms on (ℤ/2)². -/
def sumForm (q q' : Bool × Bool → Bool) (v : (Bool × Bool) × (Bool × Bool)) : Bool :=
  xor (q v.1) (q' v.2)

/-- The Arf invariant is additive on the two forms: two elliptic forms cancel. -/
theorem arf_sum :
    arf (sumForm hyperbolicForm.form hyperbolicForm.form) = false ∧
    arf (sumForm hyperbolicForm.form ellipticForm.form) = true ∧
    arf (sumForm ellipticForm.form ellipticForm.form) = false := by
  show arf (sumForm (fun v => v.1 && v.2) (fun v => v.1 && v.2)) = false ∧
    arf (sumForm (fun v => v.1 && v.2)
      (fun v => xor (xor v.1 (v.1 && v.2)) v.2)) = true ∧
    arf (sumForm (fun v => xor (xor v.1 (v.1 && v.2)) v.2)
      (fun v => xor (xor v.1 (v.1 && v.2)) v.2)) = false
  decide

/-- The Arf invariants as the Wall group `L₂` of the trivial group: ℤ/2, over the
group ring ℤ. -/
noncomputable def arfWallGroup : WallGroup.{0} 2 where
  groupRing :=
    { pi := Unit
      mul := fun _ _ => ()
      one := ()
      inv := fun _ => ()
      carrier := Int
      zero := 0
      add := fun x y => x + y
      ringMul := fun x y => x * y
      ringOne := 1 }
  involution :=
    { invol := fun x => x
      invol_invol := fun x => Path.refl x }
  carrier := Bool
  zero := false
  add := xor
  neg := fun b => b
  add_assoc := fun a b c => Path.stepChain (by revert a b c; decide)
  zero_add := fun a => Path.stepChain (by revert a; decide)
  neg_add := fun a => Path.stepChain (by revert a; decide)

/-- The class of the elliptic form is not zero in `L₂`, and twice it is. -/
theorem arfWallGroup_elliptic :
    arf ellipticForm.form ≠ arfWallGroup.zero ∧
      arfWallGroup.add (arf ellipticForm.form) (arf ellipticForm.form) =
        arfWallGroup.zero := by
  rw [arf_elliptic]
  exact ⟨fun h => Bool.noConfusion h, rfl⟩

end SurgeryTheory
end Homotopy
end Path
end ComputationalPaths
