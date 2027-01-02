/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.PoincareDuality
import ComputationalPaths.Path.Homotopy.HomologicalAlgebra
import ComputationalPaths.Path.Homotopy.FundamentalGroup
import ComputationalPaths.Path.Homotopy.TopologicalHomotopyGroups
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.Category.TopCat.Sphere
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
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

This file defines the objects of the theory.  The spaces are topological spaces, but their homology
groups are recorded, not computed, and a manifold has no charts.  The theorems of surgery theory
(surgery below the middle dimension, exactness of the surgery sequence, the s-cobordism theorem,
periodicity in odd degrees) are not proved; where a structure contains one of them as a condition,
its docstring says so.  Normal bordisms have no condition on their boundary, so any two normal maps
are bordant here (`normalInvariantSet_eq`).

The part of the theory that is worked out is algebraic: the group ring with its involution,
quadratic forms over it, the even L-groups, the Whitehead group, and the Arf invariant, which in
dimension `4k + 2` is the surgery obstruction of a simply connected problem.

## Key Results

| Definition/Theorem | Description |
|-------------------|-------------|
| `PoincareDualitySpace` | Poincaré duality space: duality is the cap product with `[X]` |
| `PoincarePair` | Poincaré pair data, with duality relative to the boundary |
| `intervalPair` | The interval with its two endpoints, mod 2 |
| `intervalPair_no_absolute_duality` | The interval has no absolute duality |
| `NormalMap` | Map with `f_*[M] = [X]` and bundle data |
| `NormalMap.class_ne_zero` | The source of a normal map has a nonzero class if the target has |
| `SurgeryData` | Remove `S^k × D^{n-k}` and glue `D^{k+1} × S^{n-k-1}` |
| `SurgeryOver` | Surgery on a map to `X`: the trace maps to `X` |
| `SurgeryOver.sphere_nullhomotopic` | Surgery over `X` needs a sphere that is trivial in `X` |
| `SurgeryData.parallelSphere_nullhomotopic` | The sphere is trivial after the surgery |
| `surgery_kills_homotopy` | After surgery to a `(k+1)`-connected map, `π_k` injects |
| `groupRingInvolution`, `InvolutionData.eq` | The involution of `ℤ[π]` exists and is unique |
| `augmentation`, `ker_augmentation` | The augmentation of `ℤ[π]`; the `g - 1` span its kernel |
| `QuadraticForm`, `hyperbolicPlane` | Quadratic forms over `ℤ[π]`, with an example |
| `trivial_form_even` | Over `ℤ` the values `λ(x, x)` are even |
| `EvenLGroup`, `WallGroup` | The groups `L_{2k}(π, w)` by forms |
| `evenPeriodicity` | `L_{2k} ≅ L_{2k+4}` |
| `SurgeryExactSequence` | Surgery exact sequence with the action of `L_{n+1}` |
| `not_of_obstruction_ne_zero` | A nonzero obstruction rules out a manifold structure |
| `HCobordism`, `productCobordism` | h-cobordisms, and the product `M × [0,1]` |
| `WhiteheadGroup` | `Wh(π)` by invertible matrices over `ℤ[π]` |
| `arfHom` | The Arf invariant as a homomorphism on every even L-group |
| `arfWallGroup_elliptic` | The elliptic form has order 2 in `L₂` of the trivial group |
| `arf_eq_of_iso` | The Arf invariant is an isomorphism invariant |
| `hyperbolic_not_iso_elliptic` | Two forms with the same bilinear form that differ |
| `cubic_not_quadratic` | The cubic `x y z` is not a quadratic form |

## References

- Wall, "Surgery on Compact Manifolds"
- Browder, "Surgery on Simply-Connected Manifolds"
- Ranicki, "Algebraic and Geometric Surgery"
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace SurgeryTheory

open PoincareDuality HomologicalAlgebra

universe u v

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

/-- A pointed space with homology and cohomology groups, before any duality is asked for.  The
groups and the numbers of cells are recorded, not computed from the space. -/
structure SpaceData where
  /-- Underlying type. -/
  carrier : Type u
  /-- Its topology. -/
  [top : TopologicalSpace carrier]
  /-- Basepoint. -/
  base : carrier
  /-- CW structure. -/
  cw : FiniteCWData
  /-- Homology and cohomology groups. -/
  groups : HomCohomGroups.{u}

attribute [instance] SpaceData.top

/-- The fundamental group of the space. -/
abbrev SpaceData.pi1 (X : SpaceData.{u}) : Type u := FundamentalGroup X.carrier X.base

/-- Homology groups. -/
abbrev SpaceData.homology (X : SpaceData.{u}) : Nat → Type u := X.groups.homology

/-- Cohomology groups. -/
abbrev SpaceData.cohomology (X : SpaceData.{u}) : Nat → Type u := X.groups.cohomology

/-- A Poincaré duality space of formal dimension n: the cap product with the fundamental class is
an isomorphism `Hᵏ(X) → H_{n-k}(X)` for `k ≤ n`.  Coefficients are the recorded groups; Wall's
definition uses all local coefficients. -/
structure PoincareDualitySpace (n : Nat) extends SpaceData.{u} where
  /-- The cap product. -/
  cap : CapProduct groups
  /-- The fundamental class [X] ∈ H_n. -/
  fundamentalClass : groups.homology n
  /-- Duality inverse. -/
  dualityInv : (k : Nat) → groups.homology (n - k) → groups.cohomology k
  /-- The round trip on cohomology, up to the formal dimension. -/
  duality_left_inv : ∀ k, k ≤ n → ∀ x, Path (dualityInv k (cap.cap n k fundamentalClass x)) x
  /-- The round trip on homology, up to the formal dimension. -/
  duality_right_inv : ∀ k, k ≤ n → ∀ y, Path (cap.cap n k fundamentalClass (dualityInv k y)) y

/-- Duality map: H^k → H_{n-k}, the cap product with [X]. -/
def PoincareDualitySpace.dualityMap {n : Nat} (X : PoincareDualitySpace.{u} n) (k : Nat) :
    X.cohomology k →+ X.homology (n - k) :=
  X.cap.cap n k X.fundamentalClass

/-- The duality data of a Poincaré duality space. -/
def PoincareDualitySpace.toDuality {n : Nat} (X : PoincareDualitySpace.{u} n) :
    PoincareDualityData.{u} n where
  groups := X.groups
  cap := X.cap
  fundamentalClass := X.fundamentalClass
  dualityInv := X.dualityInv
  left_inv := X.duality_left_inv
  right_inv := X.duality_right_inv

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- A Poincaré duality pair (X, ∂X) of formal dimension n.  Duality is relative to the
boundary: the cap products with [X, ∂X] ∈ H_n(X, ∂X) give H^k(X) ≅ H_{n-k}(X, ∂X) and
H^k(X, ∂X) ≅ H_{n-k}(X).  The space X itself need not satisfy Poincaré duality.  The relative groups
are recorded; the exact sequence of the pair and the duality of the boundary, which the usual
definition also asks for, are not. -/
structure PoincarePair.{u_1} (n : Nat) where
  /-- The space X. -/
  space : SpaceData.{u_1}
  /-- The boundary ∂X. -/
  boundary : Type u
  /-- Its topology. -/
  [boundaryTop : TopologicalSpace boundary]
  /-- Inclusion ∂X → X. -/
  inclusion : ContinuousMap boundary space.carrier
  /-- Recorded formal dimension of the boundary `∂X`.  It is an integer, because the
  empty boundary of a pair of dimension 0 has dimension -1. -/
  boundaryDim : Int
  /-- The boundary has one dimension less than the space. -/
  boundary_dim : Path (boundaryDim + 1) (n : Int)
  /-- A boundary of negative dimension is empty. -/
  boundary_empty : boundaryDim < 0 → boundary → False
  /-- Relative homology and cohomology groups H_k(X, ∂X), H^k(X, ∂X). -/
  relGroups : HomCohomGroups.{u_1}
  /-- The fundamental class [X, ∂X] ∈ H_n(X, ∂X). -/
  fundamentalClass : relGroups.homology n
  /-- The cap product H_n(X, ∂X) ⊗ H^k(X) → H_{n-k}(X, ∂X). -/
  capAbs : (k : Nat) → relGroups.homology n →+ space.groups.cohomology k →+
    relGroups.homology (n - k)
  /-- The cap product H_n(X, ∂X) ⊗ H^k(X, ∂X) → H_{n-k}(X). -/
  capRel : (k : Nat) → relGroups.homology n →+ relGroups.cohomology k →+
    space.groups.homology (n - k)
  /-- The inverse of the first duality map. -/
  dualityInv : (k : Nat) → relGroups.homology (n - k) → space.groups.cohomology k
  /-- The round trip on cohomology, up to the formal dimension. -/
  duality_left_inv : ∀ k, k ≤ n → ∀ x, Path (dualityInv k (capAbs k fundamentalClass x)) x
  /-- The round trip on relative homology, up to the formal dimension. -/
  duality_right_inv : ∀ k, k ≤ n → ∀ y, Path (capAbs k fundamentalClass (dualityInv k y)) y
  /-- The inverse of the second duality map. -/
  relDualityInv : (k : Nat) → space.groups.homology (n - k) → relGroups.cohomology k
  /-- The round trip on relative cohomology, up to the formal dimension. -/
  relDuality_left_inv : ∀ k, k ≤ n → ∀ x, Path (relDualityInv k (capRel k fundamentalClass x)) x
  /-- The round trip on homology, up to the formal dimension. -/
  relDuality_right_inv : ∀ k, k ≤ n → ∀ y, Path (capRel k fundamentalClass (relDualityInv k y)) y

namespace PoincarePair

variable {n : Nat} (P : PoincarePair.{u, v} n)

/-- Relative homology groups H_k(X, ∂X). -/
abbrev relHomology : Nat → Type v := P.relGroups.homology

/-- Relative cohomology groups H^k(X, ∂X). -/
abbrev relCohomology : Nat → Type v := P.relGroups.cohomology

/-- Duality map: H^k(X) → H_{n-k}(X, ∂X), the cap product with [X, ∂X]. -/
def dualityMap (k : Nat) : P.space.cohomology k →+ P.relHomology (n - k) :=
  P.capAbs k P.fundamentalClass

/-- Duality map: H^k(X, ∂X) → H_{n-k}(X), the cap product with [X, ∂X]. -/
def relDualityMap (k : Nat) : P.relCohomology k →+ P.space.homology (n - k) :=
  P.capRel k P.fundamentalClass

end PoincarePair

/-- A Poincaré duality space is a Poincaré pair with empty boundary, in every
dimension including 0. -/
noncomputable def PoincareDualitySpace.closedPair {n : Nat}
    (X : PoincareDualitySpace.{u} n) : PoincarePair.{u, u} n where
  space := X.toSpaceData
  boundary := PEmpty
  boundaryTop := ⊥
  inclusion := ⟨fun x => PEmpty.elim x, continuous_bot⟩
  boundaryDim := (n : Int) - 1
  boundary_dim := Path.stepChain (Int.sub_add_cancel (n : Int) 1)
  boundary_empty := fun _ x => PEmpty.elim x
  relGroups := X.groups
  fundamentalClass := X.fundamentalClass
  capAbs := X.cap.cap n
  capRel := X.cap.cap n
  dualityInv := X.dualityInv
  duality_left_inv := X.duality_left_inv
  duality_right_inv := X.duality_right_inv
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
noncomputable def pointSpace : PoincareDualitySpace.{0} 0 :=
  let D := dualityOfBits pointBits 0 rfl (fun k hk => by rw [Nat.le_zero.mp hk])
  { carrier := Unit
    base := ()
    cw :=
      { cells := pointCells
        finite := ⟨0, fun n hn => by
          match n, hn with
          | _ + 1, _ => rfl⟩ }
    groups := groupsOfBits pointBits
    cap := D.cap
    fundamentalClass := D.fundamentalClass
    dualityInv := D.dualityInv
    duality_left_inv := D.left_inv
    duality_right_inv := D.right_inv }

/-- The point with empty boundary is a Poincaré pair of dimension 0, and its boundary
has dimension -1. -/
noncomputable def pointPair_boundaryDim : Path pointSpace.closedPair.boundaryDim (-1) :=
  Path.stepChain (by decide)

/-- The cells of the interval: two endpoints and one edge.  `intervalCells` counts them by
dimension. -/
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
    { carrier := unitInterval
      base := 0
      cw :=
        { cells := intervalCells
          finite := ⟨1, fun n hn => by
            match n, hn with
            | 1, h => exact absurd h (Nat.lt_irrefl 1)
            | _ + 2, _ => rfl⟩ }
      groups := groupsOfBits intervalBits }
  boundary := Bool
  inclusion := ⟨fun b => if b then 1 else 0, continuous_of_discreteTopology⟩
  boundaryDim := 0
  boundary_dim := Path.stepChain (by decide)
  boundary_empty := fun h _ => absurd h (by decide)
  relGroups := groupsOfBits relIntervalBits
  fundamentalClass := ⟨true, fun _ => rfl⟩
  capAbs := fun k => bitMul (decide (k ≤ 1)) (fun hk _ h => by
    rw [← (intervalBits_dual k (of_decide_eq_true hk)).1]; exact h)
  capRel := fun k => bitMul (decide (k ≤ 1)) (fun hk _ h => by
    rw [← (intervalBits_dual k (of_decide_eq_true hk)).2]; exact h)
  dualityInv := fun k y =>
    moveClass (k ≤ 1) (fun hk => (intervalBits_dual k hk).1.symm) y
  duality_left_inv := fun k hk x => Path.stepChain (Subtype.ext (by
    refine (moveClass_val _ _ hk _).trans ?_
    show (decide (k ≤ 1) && (true && x.1)) = x.1
    simp [hk]))
  duality_right_inv := fun k hk y => Path.stepChain (Subtype.ext (by
    refine (_root_.congrArg (fun z : Bool => decide (k ≤ 1) && (true && z))
      (moveClass_val _ _ hk _)).trans ?_
    simp [hk]))
  relDualityInv := fun k y =>
    moveClass (k ≤ 1) (fun hk => (intervalBits_dual k hk).2.symm) y
  relDuality_left_inv := fun k hk x => Path.stepChain (Subtype.ext (by
    refine (moveClass_val _ _ hk _).trans ?_
    show (decide (k ≤ 1) && (true && x.1)) = x.1
    simp [hk]))
  relDuality_right_inv := fun k hk y => Path.stepChain (Subtype.ext (by
    refine (_root_.congrArg (fun z : Bool => decide (k ≤ 1) && (true && z))
      (moveClass_val _ _ hk _)).trans ?_
    simp [hk]))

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
  exact h2 (X.toDuality.homology_unique (k := 1) (Nat.le_refl 1) h1)

/-! ## Normal Maps

A normal map is a degree-one map f : M → X together with
a stable bundle map covering f.
-/

/-- A space recorded as a manifold of dimension `n`.  There are no charts, and the normal bundle is
only a type. -/
structure ManifoldData (n : Nat) where
  /-- Carrier type. -/
  carrier : Type u
  /-- Its topology. -/
  [top : TopologicalSpace carrier]
  /-- Recorded dimension of the manifold. -/
  dimension : Nat
  /-- The recorded dimension is `n`. -/
  dim_eq : Path dimension n
  /-- Normal bundle data (abstract). -/
  normalBundle : Type u

attribute [instance] ManifoldData.top

/-- Data of a closed oriented manifold: a space with homology groups and a fundamental class. -/
structure ManifoldWithStructure (n : Nat) extends ManifoldData.{u} n where
  /-- Homology and cohomology groups. -/
  groups : HomCohomGroups.{u}
  /-- The fundamental class [M] ∈ H_n(M). -/
  fundamentalClass : groups.homology n

/-- A degree-one normal map f : M → X.  The maps on homology are recorded next to the map of
spaces, and the bundle data is only a type. -/
structure NormalMap (n : Nat) where
  /-- Source manifold M. -/
  source : ManifoldWithStructure.{u} n
  /-- Target Poincaré duality space X. -/
  target : PoincareDualitySpace.{u} n
  /-- The map f : M → X. -/
  map : ContinuousMap source.carrier target.carrier
  /-- The induced maps on homology. -/
  mapHomology : (k : Nat) → source.groups.homology k →+ target.groups.homology k
  /-- Bundle data: stable isomorphism of normal bundles. -/
  bundleData : Type u
  /-- The mapping degree `deg f`. -/
  degree : Int
  /-- The degree says where the fundamental class goes: `f_*[M] = deg f · [X]`. -/
  degree_spec : Path (mapHomology n source.fundamentalClass) (degree • target.fundamentalClass)
  /-- The degree is one. -/
  degree_one : Path degree 1

/-- `f_*[M] = [X]` for a normal map. -/
noncomputable def NormalMap.map_fundamentalClass {n : Nat} (f : NormalMap.{u} n) :
    Path (f.mapHomology n f.source.fundamentalClass) f.target.fundamentalClass :=
  Path.trans f.degree_spec (Path.stepChain (by rw [f.degree_one.toEq, one_smul]))

/-- If the fundamental class of the target isn't zero, neither is that of the source.  So a
manifold with zero class has no normal map to such a space. -/
theorem NormalMap.class_ne_zero {n : Nat} (f : NormalMap.{u} n)
    (h : f.target.fundamentalClass ≠ 0) : f.source.fundamentalClass ≠ 0 := by
  intro h₀
  have h₁ := f.map_fundamentalClass.toEq
  rw [h₀, map_zero] at h₁
  exact h h₁.symm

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

/-- A map from `M` to `X` with maps on homology that send `[M]` to `[X]` is a normal map. -/
theorem surgery_identity_normal (n : Nat) (M : ManifoldWithStructure.{u} n)
    (X : PoincareDualitySpace.{u} n) (f : ContinuousMap M.carrier X.carrier)
    (φ : (k : Nat) → M.groups.homology k →+ X.groups.homology k)
    (hφ : φ n M.fundamentalClass = X.fundamentalClass) :
    ∃ nm : NormalMap.{u} n, nm.source = M ∧ nm.target = X := by
  exact ⟨{
    source := M
    target := X
    map := f
    mapHomology := φ
    bundleData := PUnit
    degree := 1
    degree_spec := Path.stepChain (hφ.trans (one_smul _ _).symm)
    degree_one := Path.refl 1
  }, rfl, rfl⟩

/-! ## Surgery Below the Middle Dimension -/

/-- Surgery on a `k`-sphere: remove the interior of an embedded `S^k × D^{n-k}` from `M` and glue
`D^{k+1} × S^{n-k-1}` along `S^k × S^{n-k-1}` (Ranicki, Definition 2.1).  In Mathlib's notation
`S^k` is the boundary of `D^{k+1}`, and `S^{n-k-1}` that of `D^{n-k}`. -/
structure SurgeryData (n : Nat) where
  /-- The manifold being modified. -/
  source : ManifoldWithStructure.{u} n
  /-- The surgery dimension k. -/
  surgeryDim : Nat
  /-- k < n (surgery below the top dimension). -/
  dim_bound : surgeryDim < n
  /-- The embedded S^k × D^{n-k} to remove. -/
  embeddedSphere : ContinuousMap
    ((TopCat.diskBoundary.{0} (surgeryDim + 1)) × (TopCat.disk.{0} (n - surgeryDim)))
    source.carrier
  /-- It is an embedding. -/
  isEmbedding : Topology.IsEmbedding embeddedSphere
  /-- The resulting manifold after surgery. -/
  result : ManifoldWithStructure.{u} n
  /-- The part that stays: `M` without the image of `S^k` times the interior of the disk. -/
  kept : ContinuousMap
    {x // ∀ q, embeddedSphere q = x → q.2 ∈ Set.range (TopCat.diskBoundaryInclusion _)}
    result.carrier
  /-- The part that stays is embedded as a closed subset. -/
  kept_isEmbedding : Topology.IsClosedEmbedding kept
  /-- The new piece D^{k+1} × S^{n-k-1}. -/
  handle : ContinuousMap
    ((TopCat.disk.{0} (surgeryDim + 1)) × (TopCat.diskBoundary.{0} (n - surgeryDim)))
    result.carrier
  /-- The new piece is embedded as a closed subset.  So the result has the topology of the two
  pieces glued together. -/
  handle_isEmbedding : Topology.IsClosedEmbedding handle
  /-- The two pieces cover the result. -/
  covers : ∀ y, y ∈ Set.range kept ∨ y ∈ Set.range handle
  /-- They meet exactly along S^k × S^{n-k-1}. -/
  glue : ∀ x q, kept x = handle q ↔
    ∃ s t, x.1 = embeddedSphere (s, TopCat.diskBoundaryInclusion _ t) ∧
      q = (TopCat.diskBoundaryInclusion _ s, t)

/-- A disk is contractible, so a map that factors through it is homotopic to a constant map. -/
theorem nullhomotopic_of_disk {m : Nat} {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (j : ContinuousMap A (TopCat.disk.{0} m)) (h : ContinuousMap (TopCat.disk.{0} m) Y) :
    (h.comp j).Nullhomotopic := by
  have : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace (TopCat.disk.{0} m) :=
    (Homeomorph.ulift (X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)).contractibleSpace
  exact ((id_nullhomotopic (TopCat.disk.{0} m)).comp_right h).comp_left j

/-- The parallel copy `S^k × {t}` of the sphere, for `t` in the boundary of the disk.  It lies in
the part of the manifold that stays. -/
noncomputable def SurgeryData.parallelSphere {n : Nat} (S : SurgeryData.{u} n)
    (t : TopCat.diskBoundary.{0} (n - S.surgeryDim)) :
    ContinuousMap (TopCat.diskBoundary.{0} (S.surgeryDim + 1))
      {x // ∀ q, S.embeddedSphere q = x → q.2 ∈ Set.range (TopCat.diskBoundaryInclusion _)} where
  toFun s := ⟨S.embeddedSphere (s, TopCat.diskBoundaryInclusion _ t), fun q hq => by
    rw [S.isEmbedding.injective hq]; exact ⟨t, rfl⟩⟩
  continuous_toFun :=
    (S.embeddedSphere.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _

/-- **The surgery kills the sphere**: in the new manifold the parallel copy of the sphere is
homotopic to a constant map, because it bounds the disk `D^{k+1} × {t}` of the new piece. -/
theorem SurgeryData.parallelSphere_nullhomotopic {n : Nat} (S : SurgeryData.{u} n)
    (t : TopCat.diskBoundary.{0} (n - S.surgeryDim)) :
    (S.kept.comp (S.parallelSphere t)).Nullhomotopic := by
  have e : S.kept.comp (S.parallelSphere t) =
      (S.handle.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ t))).comp
        (TopCat.diskBoundaryInclusion (S.surgeryDim + 1)).hom :=
    ContinuousMap.ext fun s => (S.glue _ _).2 ⟨s, t, rfl, rfl⟩
  rw [e]
  exact nullhomotopic_of_disk _ _

/-- A surgery on `M` over a space `X`: maps `f : M → X` and `g : M' → X` of the manifolds before and
after, which are the two ends of a map of the trace to `X`.  The trace is `M × [0,1]` with
`D^{k+1} × D^{n-k}` attached along the embedded `S^k × D^{n-k}`; on `M × [0,1]` the map is constant
in the second variable, and `core` is the map on the piece that is attached. -/
structure SurgeryOver {n : Nat} (S : SurgeryData.{u} n) {X : Type u} [TopologicalSpace X]
    (f : ContinuousMap S.source.carrier X) (g : ContinuousMap S.result.carrier X) where
  /-- The map on D^{k+1} × D^{n-k}. -/
  core : ContinuousMap
    ((TopCat.disk.{0} (S.surgeryDim + 1)) × (TopCat.disk.{0} (n - S.surgeryDim))) X
  /-- On S^k × D^{n-k} it is `f` on the embedded piece. -/
  core_source : ∀ s v, core (TopCat.diskBoundaryInclusion _ s, v) = f (S.embeddedSphere (s, v))
  /-- On D^{k+1} × S^{n-k-1} it is `g` on the new piece. -/
  core_result : ∀ v t, core (v, TopCat.diskBoundaryInclusion _ t) = g (S.handle (v, t))
  /-- On the part that stays the two maps agree. -/
  kept_eq : ∀ x, g (S.kept x) = f x.1

/-- Surgery over `X` is possible only on a sphere that is homotopic to a constant map in `X`. -/
theorem SurgeryOver.sphere_nullhomotopic {n : Nat} {S : SurgeryData.{u} n} {X : Type u}
    [TopologicalSpace X] {f : ContinuousMap S.source.carrier X}
    {g : ContinuousMap S.result.carrier X} (T : SurgeryOver S f g)
    (v : TopCat.disk.{0} (n - S.surgeryDim)) :
    (f.comp (S.embeddedSphere.comp
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ v)))).Nullhomotopic := by
  have e : f.comp (S.embeddedSphere.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ v))) =
      (T.core.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ v))).comp
        (TopCat.diskBoundaryInclusion (S.surgeryDim + 1)).hom :=
    ContinuousMap.ext fun s => (T.core_source s v).symm
  rw [e]
  exact nullhomotopic_of_disk _ _

/-- The map after a surgery over `X` is determined by the map before it and the map on the piece
that is attached. -/
theorem SurgeryOver.result_unique {n : Nat} {S : SurgeryData.{u} n} {X : Type u}
    [TopologicalSpace X] {f : ContinuousMap S.source.carrier X}
    {g g' : ContinuousMap S.result.carrier X} (T : SurgeryOver S f g) (T' : SurgeryOver S f g')
    (h : T.core = T'.core) : g = g' := by
  refine ContinuousMap.ext fun y => ?_
  rcases S.covers y with ⟨x, rfl⟩ | ⟨⟨v, t⟩, rfl⟩
  · rw [T.kept_eq, T'.kept_eq]
  · rw [← T.core_result, ← T'.core_result, h]

/-- One step between maps from manifolds to `X`: a homotopy of the map, or a surgery on a `k`-sphere
over `X`. -/
inductive SurgeryMove (n k : Nat) (X : Type u) [TopologicalSpace X] :
    (Σ M : ManifoldWithStructure.{u} n, ContinuousMap M.carrier X) →
    (Σ M : ManifoldWithStructure.{u} n, ContinuousMap M.carrier X) → Prop
  /-- Change the map by a homotopy. -/
  | homotopy {M : ManifoldWithStructure.{u} n} {f g : ContinuousMap M.carrier X}
      (h : f.Homotopic g) : SurgeryMove n k X ⟨M, f⟩ ⟨M, g⟩
  /-- Do a surgery whose trace maps to `X`. -/
  | surgery (S : SurgeryData.{u} n) (hk : S.surgeryDim = k)
      {f : ContinuousMap S.source.carrier X} {g : ContinuousMap S.result.carrier X}
      (T : SurgeryOver S f g) : SurgeryMove n k X ⟨S.source, f⟩ ⟨S.result, g⟩

/-- The map `g : N → X` comes from `f : M → X` by finitely many homotopies and surgeries on
`k`-spheres over `X`. -/
def SurgeryChainOver (n k : Nat) {X : Type u} [TopologicalSpace X]
    {M N : ManifoldWithStructure.{u} n} (f : ContinuousMap M.carrier X)
    (g : ContinuousMap N.carrier X) : Prop :=
  Relation.ReflTransGen (SurgeryMove n k X) ⟨M, f⟩ ⟨N, g⟩

/-- One manifold comes from another by finitely many surgeries on `k`-spheres.  This says nothing
about maps from them; `SurgeryChainOver` does. -/
def SurgeryChain (n k : Nat) : ManifoldWithStructure.{u} n → ManifoldWithStructure.{u} n → Prop :=
  Relation.ReflTransGen fun M N =>
    ∃ S : SurgeryData.{u} n, S.source = M ∧ S.result = N ∧ S.surgeryDim = k

/-- Without the maps, a chain of surgeries over `X` is a chain of surgeries. -/
theorem SurgeryChainOver.chain {n k : Nat} {X : Type u} [TopologicalSpace X]
    {M N : ManifoldWithStructure.{u} n} {f : ContinuousMap M.carrier X}
    {g : ContinuousMap N.carrier X} (h : SurgeryChainOver n k f g) : SurgeryChain n k M N := by
  have key : ∀ q, Relation.ReflTransGen (SurgeryMove n k X) ⟨M, f⟩ q → SurgeryChain n k M q.1 := by
    intro q hq
    induction hq with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ m ih =>
      cases m with
      | homotopy _ => exact ih
      | surgery S hk _ => exact ih.tail ⟨S, rfl, rfl, hk⟩
  exact key _ h

/-- The map of a normal map, as a map to a space that is equal to its target. -/
def NormalMap.mapTo {n : Nat} (f : NormalMap.{u} n) {X : PoincareDualitySpace.{u} n}
    (h : f.target = X) : ContinuousMap f.source.carrier X.carrier :=
  h ▸ f.map

open TopologicalHomotopyGroups in
/-- Surgery below the middle dimension that has been carried out: a `k`-connected normal map with
`2k + 1 < n`, and a `(k+1)`-connected normal map to the same space that comes from the first one by
homotopies and surgeries on `k`-spheres over that space.  The recorded maps on homology and the
bundle data of the two normal maps are not compared.  That such surgeries always exist (Wall,
Theorem 1.2) is not proved; the connectivity of the result is part of the data.  For `n = 2k + 1`
and `n = 2k` they need not exist: there the obstructions in the groups `L_n` begin. -/
structure SurgeryBelowMiddle (n : Nat) where
  /-- The normal map. -/
  normalMap : NormalMap.{u} n
  /-- Current connectivity. -/
  connectivity : Nat
  /-- The map has this connectivity. -/
  connected : IsKConnected connectivity normalMap.map
  /-- Below middle dimension. -/
  below_middle : 2 * connectivity + 1 < n
  /-- The normal map after the surgeries. -/
  improved : NormalMap.{u} n
  /-- The target is the same. -/
  target_eq : improved.target = normalMap.target
  /-- The map comes from the first one by homotopies and surgeries over the target. -/
  chain : SurgeryChainOver n connectivity normalMap.map (improved.mapTo target_eq)
  /-- The connectivity of the resulting normal map. -/
  improved_connectivity : Nat
  /-- Connectivity increased by 1. -/
  connectivity_improved : improved_connectivity = connectivity + 1
  /-- The resulting map has this connectivity. -/
  improved_connected : IsKConnected improved_connectivity improved.map

open TopologicalHomotopyGroups in
/-- **Surgery kills homotopy groups below the middle dimension**: after the surgeries no nonzero
element of `π_k` goes to zero in the target, because the new map is `(k+1)`-connected. -/
theorem surgery_kills_homotopy (n : Nat) (S : SurgeryBelowMiddle.{u} n)
    (x : S.improved.source.carrier) :
    Function.Injective (piMap (Fin S.connectivity) S.improved.map
      (rfl : S.improved.map x = S.improved.map x)) :=
  (S.improved_connected.bijective S.connectivity
    (by rw [S.connectivity_improved]; exact Nat.lt_succ_self _) x).1

open TopologicalHomotopyGroups in
/-- A normal map that is a weak equivalence needs no surgery. -/
def SurgeryBelowMiddle.ofWeakEquiv {n : Nat} (f : NormalMap.{u} n) (hf : IsWeakEquiv f.map)
    (k : Nat) (hk : 2 * k + 1 < n) : SurgeryBelowMiddle.{u} n where
  normalMap := f
  connectivity := k
  connected := hf.isKConnected k
  below_middle := hk
  improved := f
  target_eq := rfl
  chain := Relation.ReflTransGen.refl
  improved_connectivity := k + 1
  connectivity_improved := rfl
  improved_connected := hf.isKConnected (k + 1)

/-! ## Group rings and quadratic forms -/

/-- A group π with an orientation character w : π → {±1}. -/
structure GroupRingData where
  /-- The fundamental group π. -/
  pi : Type u
  [group : Group pi]
  /-- The orientation character. -/
  orientation : pi →* ℤˣ

attribute [instance] GroupRingData.group

namespace GroupRingData

/-- The group ring ℤ[π]. -/
abbrev carrier (R : GroupRingData.{u}) : Type u := MonoidAlgebra ℤ R.pi

/-- Group multiplication. -/
def mul (R : GroupRingData.{u}) (g h : R.pi) : R.pi := g * h

/-- Group identity. -/
def one (R : GroupRingData.{u}) : R.pi := 1

/-- Group inverse. -/
def inv (R : GroupRingData.{u}) (g : R.pi) : R.pi := g⁻¹

/-- Zero of ℤ[π]. -/
noncomputable def zero (R : GroupRingData.{u}) : R.carrier := 0

/-- Addition of ℤ[π]. -/
noncomputable def add (R : GroupRingData.{u}) (x y : R.carrier) : R.carrier := x + y

/-- Multiplication of ℤ[π]. -/
noncomputable def ringMul (R : GroupRingData.{u}) (x y : R.carrier) : R.carrier := x * y

/-- The unit of ℤ[π]. -/
noncomputable def ringOne (R : GroupRingData.{u}) : R.carrier := 1

/-- The element `n · g` of the group ring. -/
noncomputable abbrev elem (R : GroupRingData.{u}) (g : R.pi) (n : ℤ) : R.carrier :=
    MonoidAlgebra.single g n

/-- The trivial group. -/
def trivial : GroupRingData.{0} where
  pi := Unit
  orientation := 1

end GroupRingData

/-- The involution on ℤ[π] for the orientation character w: the additive map with g ↦ w(g) g⁻¹.  It
reverses products and is its own inverse. -/
structure InvolutionData (R : GroupRingData.{u}) where
  /-- The involution. -/
  invol : R.carrier → R.carrier
  /-- It is additive. -/
  invol_add : ∀ x y, invol (x + y) = invol x + invol y
  /-- Its value on a group element. -/
  invol_elem : ∀ g, invol (R.elem g 1) = R.elem g⁻¹ (R.orientation g : ℤ)
  /-- It reverses products. -/
  invol_mul : ∀ x y, invol (x * y) = invol y * invol x
  /-- The involution is an involution (Path-witnessed). -/
  invol_invol : ∀ x, Path (invol (invol x)) x

/-- Additive maps on the group ring agree if they agree on the elements of the group. -/
theorem groupRing_hom_ext {π : Type u} [Group π] {A : Type v} [AddCommGroup A]
    {f f' : MonoidAlgebra ℤ π →+ A}
    (h : ∀ g, f (MonoidAlgebra.single g 1) = f' (MonoidAlgebra.single g 1)) : f = f' := by
  refine AddMonoidHom.ext fun x => ?_
  induction x using MonoidAlgebra.induction_on with
  | of g => exact h g
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul n x hx => rw [map_zsmul, map_zsmul, hx]

/-- The involution is determined by its values on group elements. -/
theorem InvolutionData.eq {R : GroupRingData.{u}} (I J : InvolutionData R) :
    I.invol = J.invol := by
  let f : InvolutionData R → R.carrier →+ R.carrier := fun K => AddMonoidHom.mk' K.invol K.invol_add
  have h : f I = f J :=
    groupRing_hom_ext fun g => (I.invol_elem g).trans (J.invol_elem g).symm
  exact funext fun x => DFunLike.congr_fun h x

/-- The homomorphism `ℤ[π] → ℤ[π]ᵒᵖ` with g ↦ w(g) g⁻¹. -/
noncomputable def barHom (R : GroupRingData.{u}) : R.carrier →ₐ[ℤ] (R.carrier)ᵐᵒᵖ :=
  MonoidAlgebra.lift ℤ _ _
    { toFun := fun g => MulOpposite.op (R.elem g⁻¹ (R.orientation g : ℤ))
      map_one' := by
        rw [inv_one, map_one, Units.val_one]; rfl
      map_mul' := fun g h => by
        rw [← MulOpposite.op_mul, MonoidAlgebra.single_mul_single, mul_inv_rev, map_mul,
          Units.val_mul, mul_comm (R.orientation h : ℤ)] }

theorem barHom_single (R : GroupRingData.{u}) (g : R.pi) (n : ℤ) :
    barHom R (MonoidAlgebra.single g n) =
      MulOpposite.op (R.elem g⁻¹ (n * (R.orientation g : ℤ))) := by
  rw [barHom, MonoidAlgebra.lift_single]
  show n • MulOpposite.op (R.elem g⁻¹ (R.orientation g : ℤ)) = _
  rw [← MulOpposite.op_smul, MonoidAlgebra.smul_single, smul_eq_mul]

/-- The conjugate of an element of the group ring. -/
noncomputable def GroupRingData.bar (R : GroupRingData.{u}) (x : R.carrier) : R.carrier :=
  (barHom R x).unop

namespace GroupRingData

variable (R : GroupRingData.{u})

theorem bar_single (g : R.pi) (n : ℤ) :
    R.bar (MonoidAlgebra.single g n) = R.elem g⁻¹ (n * (R.orientation g : ℤ)) := by
  rw [bar, barHom_single]; rfl

theorem bar_add (x y : R.carrier) : R.bar (x + y) = R.bar x + R.bar y := by
  rw [bar, map_add]; rfl

theorem bar_zero : R.bar 0 = 0 := by rw [bar, map_zero]; rfl

theorem bar_neg (x : R.carrier) : R.bar (-x) = -R.bar x := by rw [bar, map_neg]; rfl

theorem bar_zsmul (n : ℤ) (x : R.carrier) : R.bar (n • x) = n • R.bar x := by
  rw [bar, map_zsmul]; rfl

theorem bar_mul (x y : R.carrier) : R.bar (x * y) = R.bar y * R.bar x := by
  rw [bar, map_mul]; rfl

/-- Conjugation as an additive map. -/
noncomputable def _root_.ComputationalPaths.Path.Homotopy.SurgeryTheory.groupRingBarHom
    (R : GroupRingData.{u}) : R.carrier →+ R.carrier :=
  AddMonoidHom.mk' R.bar R.bar_add

theorem bar_bar (x : R.carrier) : R.bar (R.bar x) = x := by
  let f : R.carrier →+ R.carrier := AddMonoidHom.mk' (fun x => R.bar (R.bar x))
    (fun x y => by rw [bar_add, bar_add])
  have h : f = AddMonoidHom.id _ := by
    refine groupRing_hom_ext fun g => ?_
    show R.bar (R.bar (MonoidAlgebra.single g 1)) = MonoidAlgebra.single g 1
    rw [bar_single, bar_single, inv_inv, map_inv, mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, mul_one]
  exact DFunLike.congr_fun h x

end GroupRingData

/-- The involution of the group ring. -/
noncomputable def groupRingInvolution (R : GroupRingData.{u}) : InvolutionData R where
  invol := R.bar
  invol_add := R.bar_add
  invol_elem := fun g => by rw [R.bar_single, one_mul]
  invol_mul := R.bar_mul
  invol_invol := fun x => Path.stepChain (R.bar_bar x)

/-- A quadratic form over ℤ[π] with sign `ε = ±1` (Wall, Theorem 5.2), on a left module: a
sesquilinear form `λ` with `λ(y, x) = ε λ(x, y)‾`, and a function `μ` with
`λ(x, x) = μ(x) + ε μ(x)‾` whose values matter only modulo `a - ε ā`.  Up to such elements
`μ(x + y) = μ(x) + μ(y) + λ(x, y)` and `μ(a x) = a μ(x) ā`. -/
structure QuadraticForm (R : GroupRingData.{u}) where
  /-- The sign. -/
  sign : ℤˣ
  /-- The module. -/
  module : Type u
  [addGroup : AddCommGroup module]
  [moduleStructure : Module R.carrier module]
  /-- The quadratic form μ, by representatives. -/
  form : module → R.carrier
  /-- The associated sesquilinear form λ. -/
  bilinear : module → module → R.carrier
  /-- λ is additive in the first argument. -/
  bilinear_add : ∀ x y z, bilinear (x + y) z = bilinear x z + bilinear y z
  /-- λ is linear in the first argument. -/
  bilinear_smul : ∀ a x y, bilinear (a • x) y = a * bilinear x y
  /-- λ is ε-hermitian. -/
  hermitian : ∀ x y, bilinear y x = (sign : ℤ) • R.bar (bilinear x y)
  /-- λ on the diagonal. -/
  diagonal : ∀ x, bilinear x x = form x + (sign : ℤ) • R.bar (form x)
  /-- μ of a sum. -/
  form_add : ∀ x y, ∃ a, form (x + y) - form x - form y - bilinear x y =
    a - (sign : ℤ) • R.bar a
  /-- μ of a multiple. -/
  form_smul : ∀ a x, ∃ c, form (a • x) - a * form x * R.bar a = c - (sign : ℤ) • R.bar c

attribute [instance] QuadraticForm.addGroup QuadraticForm.moduleStructure

/-- Zero of the module. -/
def QuadraticForm.zero {R : GroupRingData.{u}} (Q : QuadraticForm R) : Q.module := 0

/-- Addition of the module. -/
def QuadraticForm.add {R : GroupRingData.{u}} (Q : QuadraticForm R) (x y : Q.module) : Q.module :=
  x + y

/-- The hyperbolic plane over ℤ[π]: μ(a, b) = a b̄. -/
noncomputable def hyperbolicPlane (R : GroupRingData.{u}) (ε : ℤˣ) : QuadraticForm R where
  sign := ε
  module := R.carrier × R.carrier
  form := fun x => x.1 * R.bar x.2
  bilinear := fun x y => x.1 * R.bar y.2 + (ε : ℤ) • (x.2 * R.bar y.1)
  bilinear_add := fun x y z => by
    simp only [Prod.fst_add, Prod.snd_add, add_mul, smul_add]; abel
  bilinear_smul := fun a x y => by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_add, mul_assoc, mul_smul_comm]
  hermitian := fun x y => by
    have hε : (ε : ℤ) * (ε : ℤ) = 1 := Int.units_coe_mul_self ε
    simp only [R.bar_add, R.bar_mul, R.bar_zsmul, R.bar_bar, smul_add, smul_smul, hε, one_smul]
    abel
  diagonal := fun x => by simp only [R.bar_mul, R.bar_bar]
  form_add := fun x y => ⟨y.1 * R.bar x.2, by
    simp only [Prod.fst_add, Prod.snd_add, R.bar_add, R.bar_mul, R.bar_bar, add_mul, mul_add]
    abel⟩
  form_smul := fun a x => ⟨0, by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, R.bar_mul, R.bar_zero, smul_zero,
      mul_assoc, sub_self]⟩

/-- Over the group ring of the trivial group the conjugation is the identity. -/
theorem trivial_bar (x : GroupRingData.trivial.carrier) : GroupRingData.trivial.bar x = x := by
  let f : GroupRingData.trivial.carrier →+ GroupRingData.trivial.carrier :=
    AddMonoidHom.mk' GroupRingData.trivial.bar GroupRingData.trivial.bar_add
  have h : f = AddMonoidHom.id _ := by
    refine groupRing_hom_ext fun g => ?_
    refine (GroupRingData.trivial.bar_single g 1).trans ?_
    exact _root_.congrArg (MonoidAlgebra.single g) (mul_one 1)
  exact DFunLike.congr_fun h x

/-- **Over ℤ the values λ(x, x) of a quadratic form with sign 1 are even.**  So the form `x y` on
ℤ, with λ(1, 1) = 1, has no quadratic refinement. -/
theorem trivial_form_even (Q : QuadraticForm GroupRingData.trivial) (h : Q.sign = 1)
    (x : Q.module) : ∃ a, Q.bilinear x x = a + a := by
  refine ⟨Q.form x, ?_⟩
  rw [Q.diagonal, h, trivial_bar, Units.val_one, one_smul]

/-! ## Wall Groups -/

section EvenLGroups

variable (R : GroupRingData.{u})

/-- The conjugate transpose of a matrix over ℤ[π]. -/
noncomputable def adjoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) R.carrier) :
    Matrix (Fin n) (Fin m) R.carrier :=
  fun i j => R.bar (A j i)

/-- A nonsingular quadratic form with sign ε on the free module of rank `r`, given by a matrix ψ:
the quadratic form is `x ψ x*`, and its hermitian form ψ + ε ψ* is invertible (Ranicki, Chapter
11). -/
structure EvenForm (ε : ℤˣ) (r : ℕ) where
  /-- The matrix. -/
  matrix : Matrix (Fin r) (Fin r) R.carrier
  /-- The hermitian form is nonsingular. -/
  nonsingular : IsUnit (matrix + (ε : ℤ) • adjoint R matrix)

/-- The block sum of two square matrices. -/
def blockSum {A : Type*} [Zero A] {m n : ℕ} (M : Matrix (Fin m) (Fin m) A)
    (N : Matrix (Fin n) (Fin n) A) : Matrix (Fin (m + n)) (Fin (m + n)) A :=
  (Matrix.fromBlocks M 0 0 N).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The matrix of the hyperbolic plane. -/
noncomputable def hyperbolicMatrix : Matrix (Fin 2) (Fin 2) R.carrier := fun i j =>
  if i = 0 ∧ j = 1 then 1 else 0

/-- The relations between the classes of forms: a block sum is a sum, matrices that differ by
χ - ε χ* give the same quadratic form, a change of basis doesn't matter, and the hyperbolic plane is
zero. -/
inductive EvenLRelation (ε : ℤˣ) : FreeAddCommGroup (Σ r, EvenForm R ε r) → Prop where
  | sum {m n : ℕ} (ψ : EvenForm R ε m) (φ : EvenForm R ε n) (θ : EvenForm R ε (m + n))
      (h : θ.matrix = blockSum ψ.matrix φ.matrix) :
      EvenLRelation ε (FreeAddCommGroup.of ⟨_, θ⟩ -
        (FreeAddCommGroup.of ⟨_, ψ⟩ + FreeAddCommGroup.of ⟨_, φ⟩))
  | even {r : ℕ} (ψ φ : EvenForm R ε r) (χ : Matrix (Fin r) (Fin r) R.carrier)
      (h : φ.matrix = ψ.matrix + (χ - (ε : ℤ) • adjoint R χ)) :
      EvenLRelation ε (FreeAddCommGroup.of ⟨_, φ⟩ - FreeAddCommGroup.of ⟨_, ψ⟩)
  | basis {r : ℕ} (ψ φ : EvenForm R ε r) (P : (Matrix (Fin r) (Fin r) R.carrier)ˣ)
      (h : φ.matrix = P.1 * ψ.matrix * adjoint R P.1) :
      EvenLRelation ε (FreeAddCommGroup.of ⟨_, φ⟩ - FreeAddCommGroup.of ⟨_, ψ⟩)
  | hyperbolic (ψ : EvenForm R ε 2) (h : ψ.matrix = hyperbolicMatrix R) :
      EvenLRelation ε (FreeAddCommGroup.of ⟨_, ψ⟩)

/-- **The even L-group** of quadratic forms with sign ε: the abelian group generated by the
nonsingular forms on free modules, modulo `EvenLRelation`.  This is `L_{2k}(π, w)` for
`ε = (-1)ᵏ` (Wall, Chapter 5; with free modules and all changes of basis it is the decoration `h`).
-/
abbrev EvenLGroup (ε : ℤˣ) : Type u :=
  FreeAddCommGroup (Σ r, EvenForm R ε r) ⧸ AddSubgroup.closure {x | EvenLRelation R ε x}

/-- The class of a form. -/
def EvenForm.toL {ε : ℤˣ} {r : ℕ} (ψ : EvenForm R ε r) : EvenLGroup R ε :=
  QuotientAddGroup.mk (FreeAddCommGroup.of ⟨r, ψ⟩)

/-- The class of a block sum is the sum of the classes. -/
theorem EvenForm.toL_sum {ε : ℤˣ} {m n : ℕ} (ψ : EvenForm R ε m) (φ : EvenForm R ε n)
    (θ : EvenForm R ε (m + n)) (h : θ.matrix = blockSum ψ.matrix φ.matrix) :
    θ.toL = ψ.toL + φ.toL := by
  have h₁ : (QuotientAddGroup.mk (FreeAddCommGroup.of ⟨_, θ⟩ -
      (FreeAddCommGroup.of ⟨_, ψ⟩ + FreeAddCommGroup.of ⟨_, φ⟩)) : EvenLGroup R ε) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (.sum ψ φ θ h))
  exact sub_eq_zero.1 h₁

/-- The hyperbolic plane is zero in the L-group. -/
theorem EvenForm.toL_hyperbolic {ε : ℤˣ} (ψ : EvenForm R ε 2)
    (h : ψ.matrix = hyperbolicMatrix R) : ψ.toL = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (.hyperbolic ψ h))

end EvenLGroups

/-- The sign (-1)ᵏ. -/
def evenSign (k : Nat) : ℤˣ := (-1) ^ k

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- A Wall group L_n(π, w).  In even degrees `n = 2k` it is the group of quadratic forms with sign
(-1)ᵏ.  In odd degrees, where the definition uses formations, only an abelian group is recorded. -/
structure WallGroup.{u_1} (n : Nat) where
  /-- The group with its orientation character. -/
  groupRing : GroupRingData.{u_1}
  /-- The involution. -/
  involution : InvolutionData groupRing
  /-- The carrier of L_n. -/
  carrier : Type u
  [addGroup : AddCommGroup carrier]
  /-- In even degrees the group is the one given by forms. -/
  even : ∀ k, n = 2 * k → Nonempty (carrier ≃+ EvenLGroup groupRing (evenSign k))

attribute [instance] WallGroup.addGroup

namespace WallGroup

variable {n : Nat} (L : WallGroup.{u, v} n)

/-- Zero element. -/
def zero : L.carrier := 0

/-- Addition. -/
def add (a b : L.carrier) : L.carrier := a + b

/-- Negation. -/
def neg (a : L.carrier) : L.carrier := -a

/-- Associativity (Path-witnessed). -/
noncomputable def add_assoc (a b c : L.carrier) :
    Path (L.add (L.add a b) c) (L.add a (L.add b c)) :=
  Path.stepChain (_root_.add_assoc a b c)

/-- Left identity (Path-witnessed). -/
noncomputable def zero_add (a : L.carrier) : Path (L.add L.zero a) a :=
  Path.stepChain (_root_.zero_add a)

/-- Left inverse (Path-witnessed). -/
noncomputable def neg_add (a : L.carrier) : Path (L.add (L.neg a) a) L.zero :=
  Path.stepChain (neg_add_cancel a)

end WallGroup

/-- The Wall group in degree 2k. -/
noncomputable def evenWallGroup (R : GroupRingData.{u}) (k : Nat) : WallGroup.{u, u} (2 * k) where
  groupRing := R
  involution := groupRingInvolution R
  carrier := EvenLGroup R (evenSign k)
  even := fun j hj => by
    obtain rfl : k = j := Nat.eq_of_mul_eq_mul_left Nat.two_pos hj
    exact ⟨AddEquiv.refl _⟩

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- L-groups are 4-periodic: an isomorphism L_n(π) ≅ L_{n+4}(π) for the same group.  For odd `n` the
groups are only recorded, so this is data; for even `n` see `evenPeriodicity`. -/
structure LGroupPeriodicity.{u_1, u_2, u_3} (n : Nat) where
  /-- L_n data. -/
  ln : WallGroup.{u_2, u_1} n
  /-- L_{n+4} data. -/
  ln4 : WallGroup.{u_3, u_1} (n + 4)
  /-- The group is the same. -/
  sameRing : ln4.groupRing = ln.groupRing
  /-- The periodicity isomorphism. -/
  forward : ln.carrier →+ ln4.carrier
  /-- The inverse. -/
  backward : ln4.carrier →+ ln.carrier
  /-- Round-trip (Path-witnessed). -/
  left_inv : ∀ x, Path (backward (forward x)) x
  /-- Round-trip (Path-witnessed). -/
  right_inv : ∀ x, Path (forward (backward x)) x

theorem evenSign_add_two (k : Nat) : evenSign (k + 2) = evenSign k := by
  rw [evenSign, pow_add, ← evenSign]
  exact mul_one _

/-- **Periodicity in even degrees**: L_{2k}(π) ≅ L_{2k+4}(π), because the sign of the forms is the
same. -/
noncomputable def evenPeriodicity (R : GroupRingData.{u}) (k : Nat) :
    LGroupPeriodicity.{u, u, u} (2 * k) where
  ln := evenWallGroup R k
  ln4 :=
    { groupRing := R
      involution := groupRingInvolution R
      carrier := EvenLGroup R (evenSign k)
      even := fun j hj => by
        obtain rfl : j = k + 2 := by omega
        rw [evenSign_add_two]
        exact ⟨AddEquiv.refl _⟩ }
  sameRing := rfl
  forward := AddMonoidHom.id _
  backward := AddMonoidHom.id _
  left_inv := fun x => Path.refl x
  right_inv := fun x => Path.refl x

/-! ## Surgery Exact Sequence -/

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- The surgery exact sequence (Wall, Chapter 10)
    L_{n+1}(π₁X) → S(X) → [X, G/O] → L_n(π₁X).
The first arrow is an action of the group on the set S(X).  Exactness, which is a theorem for
`n ≥ 5`, is part of the data.  S(X) and [X, G/O] are any two sets with these maps, and the
orientation character of the Wall groups isn't compared with that of X. -/
structure SurgeryExactSequence.{u_1, u_2, u_3} (n : Nat) where
  /-- The target space X. -/
  target : PoincareDualitySpace.{u_1} n
  /-- The Wall group L_n(π₁X). -/
  wallGroup : WallGroup.{u_2, u_1} n
  /-- The Wall group L_{n+1}(π₁X). -/
  wallGroupNext : WallGroup.{u_3, u_1} (n + 1)
  /-- The Wall groups are those of the fundamental group of X. -/
  piIso : wallGroup.groupRing.pi ≃* target.pi1
  /-- Both Wall groups belong to the same group and character. -/
  sameRing : wallGroupNext.groupRing = wallGroup.groupRing
  /-- The set that plays the role of the structure set S(X). -/
  structureSet : Type (u + 1)
  /-- The set that plays the role of the normal invariants [X, G/O]. -/
  normalInvariants : Type (u + 1)
  /-- The action of L_{n+1} on S(X). -/
  act : wallGroupNext.carrier → structureSet → structureSet
  /-- Zero acts as the identity. -/
  act_zero : ∀ s, act 0 s = s
  /-- A sum acts by acting twice. -/
  act_add : ∀ a b s, act (a + b) s = act a (act b s)
  /-- The base point of S(X). -/
  baseStructure : structureSet
  /-- Map: S(X) → [X, G/O]. -/
  mapToNormal : structureSet → normalInvariants
  /-- Map: [X, G/O] → L_n(π₁X) (surgery obstruction). -/
  surgeryObstruction : normalInvariants → wallGroup.carrier
  /-- Exactness at S(X): two structures have the same normal invariant exactly when they lie in the
  same orbit. -/
  exact_at_structure : ∀ s t, mapToNormal s = mapToNormal t ↔ ∃ a, act a s = t
  /-- Exactness at [X, G/O]: a normal invariant comes from a manifold structure
  exactly when its surgery obstruction vanishes. -/
  exact_at_normal : ∀ x, surgeryObstruction x = 0 ↔ ∃ s, mapToNormal s = x

/-- Map: L_{n+1} → S(X), the orbit of the base point. -/
def SurgeryExactSequence.mapFromWallNext {n : Nat} (S : SurgeryExactSequence n)
    (a : S.wallGroupNext.carrier) : S.structureSet :=
  S.act a S.baseStructure

/-- The structures with the same normal invariant as the base point are the image of L_{n+1}. -/
theorem SurgeryExactSequence.mapFromWallNext_exact {n : Nat} (S : SurgeryExactSequence n)
    (t : S.structureSet) :
    S.mapToNormal t = S.mapToNormal S.baseStructure ↔ ∃ a, S.mapFromWallNext a = t :=
  eq_comm.trans (S.exact_at_structure S.baseStructure t)

/-- If L_{n+1} is trivial, a structure is determined by its normal invariant. -/
theorem SurgeryExactSequence.mapToNormal_injective {n : Nat} (S : SurgeryExactSequence n)
    (h : ∀ a : S.wallGroupNext.carrier, a = 0) : Function.Injective S.mapToNormal := by
  intro s t e
  obtain ⟨a, ha⟩ := (S.exact_at_structure s t).1 e
  rw [← ha, h a, S.act_zero]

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

/-- An h-cobordism: a cobordism between two closed manifolds where both inclusions are homotopy
equivalences.  The ends are embedded and disjoint; that they are the whole boundary is not
recorded, since there are no charts. -/
structure HCobordism (n : Nat) where
  /-- Left boundary manifold. -/
  left : ManifoldData.{u} n
  /-- Right boundary manifold. -/
  right : ManifoldData.{u} n
  /-- The cobordism manifold. -/
  cobordism : ManifoldData.{u} (n + 1)
  /-- The inclusion of the left end. -/
  inclLeft : ContinuousMap left.carrier cobordism.carrier
  /-- The inclusion of the right end. -/
  inclRight : ContinuousMap right.carrier cobordism.carrier
  /-- The left end is embedded. -/
  left_isEmbedding : Topology.IsEmbedding inclLeft
  /-- The right end is embedded. -/
  right_isEmbedding : Topology.IsEmbedding inclRight
  /-- The ends are disjoint. -/
  disjoint : ∀ x y, inclLeft x ≠ inclRight y
  /-- The left inclusion is a homotopy equivalence. -/
  leftHE : ∃ e : ContinuousMap.HomotopyEquiv left.carrier cobordism.carrier, e.toFun = inclLeft
  /-- The right inclusion is a homotopy equivalence. -/
  rightHE : ∃ e : ContinuousMap.HomotopyEquiv right.carrier cobordism.carrier,
    e.toFun = inclRight

/-- The ends of an h-cobordism are homotopy equivalent. -/
theorem HCobordism.ends_equiv {n : Nat} (W : HCobordism.{u} n) :
    Nonempty (ContinuousMap.HomotopyEquiv W.left.carrier W.right.carrier) := by
  obtain ⟨e, -⟩ := W.leftHE
  obtain ⟨f, -⟩ := W.rightHE
  exact ⟨e.trans f.symm⟩

/-- The cobordism is a product: it is homeomorphic to `M × [0,1]`, with the left end at 0. -/
def HCobordism.IsProduct {n : Nat} (W : HCobordism.{u} n) : Prop :=
  ∃ h : W.cobordism.carrier ≃ₜ W.left.carrier × unitInterval, ∀ x, h (W.inclLeft x) = (x, 0)

/-- A level `x ↦ (x, c)` of a product with the interval is a homotopy equivalence. -/
theorem level_homotopyEquiv (M : Type u) [TopologicalSpace M] (c : unitInterval)
    (H : ContinuousMap (unitInterval × unitInterval) unitInterval)
    (h0 : ∀ s, H (0, s) = c) (h1 : ∀ s, H (1, s) = s) :
    ∃ e : ContinuousMap.HomotopyEquiv M (M × unitInterval),
      e.toFun = ⟨fun x => (x, c), by fun_prop⟩ :=
  ⟨{ toFun := ⟨fun x => (x, c), by fun_prop⟩
     invFun := ⟨Prod.fst, continuous_fst⟩
     left_inv := ⟨ContinuousMap.Homotopy.refl _⟩
     right_inv := ⟨{ toFun := fun q => (q.2.1, H (q.1, q.2.2))
                     continuous_toFun := by fun_prop
                     map_zero_left := fun x => Prod.ext rfl (h0 x.2)
                     map_one_left := fun x => Prod.ext rfl (h1 x.2) }⟩ }, rfl⟩

/-- The product `M × [0,1]` is an h-cobordism from `M` to itself. -/
noncomputable def productCobordism {n : Nat} (M : ManifoldData.{u} n) : HCobordism.{u} n where
  left := M
  right := M
  cobordism :=
    { carrier := M.carrier × unitInterval
      dimension := n + 1
      dim_eq := Path.refl (n + 1)
      normalBundle := M.normalBundle }
  inclLeft := ⟨fun x => (x, 0), by fun_prop⟩
  inclRight := ⟨fun x => (x, 1), by fun_prop⟩
  left_isEmbedding := isEmbedding_prodMkLeft 0
  right_isEmbedding := isEmbedding_prodMkLeft 1
  disjoint := fun _ _ h => zero_ne_one (_root_.congrArg Prod.snd h)
  leftHE := level_homotopyEquiv M.carrier 0
    ⟨fun p => p.1 * p.2, TopologicalHomotopyGroups.continuous_interval_mul continuous_fst
      continuous_snd⟩ (fun s => zero_mul s) (fun s => one_mul s)
  rightHE := level_homotopyEquiv M.carrier 1
    ⟨fun p => unitInterval.symm (p.1 * unitInterval.symm p.2),
      unitInterval.continuous_symm.comp (TopologicalHomotopyGroups.continuous_interval_mul
        continuous_fst (unitInterval.continuous_symm.comp continuous_snd))⟩
    (fun s => by
      show unitInterval.symm (0 * unitInterval.symm s) = 1
      rw [zero_mul, unitInterval.symm_zero])
    (fun s => by
      show unitInterval.symm (1 * unitInterval.symm s) = s
      rw [one_mul, unitInterval.symm_symm])

theorem productCobordism_isProduct {n : Nat} (M : ManifoldData.{u} n) :
    (productCobordism M).IsProduct :=
  ⟨Homeomorph.refl _, fun _ => rfl⟩

/-- The relations of the Whitehead group between invertible matrices over ℤ[π]: a product of
matrices is a sum, adding a 1 on the diagonal changes nothing, and `±g` is zero. -/
inductive WhiteheadRelation (π : Type u) [Group π] :
    FreeAddCommGroup (Σ n, (Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ π))ˣ) → Prop where
  | mul {n : ℕ} (A B : (Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ π))ˣ) :
      WhiteheadRelation π (FreeAddCommGroup.of ⟨n, A * B⟩ -
        (FreeAddCommGroup.of ⟨n, A⟩ + FreeAddCommGroup.of ⟨n, B⟩))
  | stable {n : ℕ} (A : (Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ π))ˣ)
      (B : (Matrix (Fin (n + 1)) (Fin (n + 1)) (MonoidAlgebra ℤ π))ˣ)
      (h : B.1 = blockSum A.1 (1 : Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℤ π))) :
      WhiteheadRelation π (FreeAddCommGroup.of ⟨_, B⟩ - FreeAddCommGroup.of ⟨_, A⟩)
  | unit (g : π) (ε : ℤˣ) (A : (Matrix (Fin 1) (Fin 1) (MonoidAlgebra ℤ π))ˣ)
      (h : A.1 0 0 = MonoidAlgebra.single g (ε : ℤ)) :
      WhiteheadRelation π (FreeAddCommGroup.of ⟨1, A⟩)

/-- **The Whitehead group** `Wh(π) = K₁(ℤ[π]) / ±π`: the abelian group generated by the invertible
matrices over ℤ[π], modulo `WhiteheadRelation`. -/
abbrev WhiteheadGroup (π : Type u) [Group π] : Type u :=
  FreeAddCommGroup (Σ n, (Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ π))ˣ) ⧸
    AddSubgroup.closure {x | WhiteheadRelation π x}

/-- The class of an invertible matrix. -/
def WhiteheadGroup.mk {π : Type u} [Group π] {n : ℕ}
    (A : (Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ π))ˣ) : WhiteheadGroup π :=
  QuotientAddGroup.mk (FreeAddCommGroup.of ⟨n, A⟩)

/-- The class of a product is the sum of the classes. -/
theorem WhiteheadGroup.mk_mul {π : Type u} [Group π] {n : ℕ}
    (A B : (Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ π))ˣ) :
    WhiteheadGroup.mk (A * B) = WhiteheadGroup.mk A + WhiteheadGroup.mk B := by
  have h : (QuotientAddGroup.mk (FreeAddCommGroup.of ⟨n, A * B⟩ -
      (FreeAddCommGroup.of ⟨n, A⟩ + FreeAddCommGroup.of ⟨n, B⟩)) : WhiteheadGroup π) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (.mul A B))
  exact sub_eq_zero.1 h

/-- An element of the Whitehead group of `π₁(W)` recorded as the torsion of an h-cobordism.  The
torsion of the cellular chain complex, which would determine it, is not constructed. -/
structure WhiteheadTorsion (n : Nat) (W : HCobordism.{u} n) where
  /-- A base point. -/
  basepoint : W.cobordism.carrier
  /-- The torsion element. -/
  torsion : WhiteheadGroup (FundamentalGroup W.cobordism.carrier basepoint)

namespace WhiteheadTorsion

variable {n : Nat} {W : HCobordism.{u} n} (τ : WhiteheadTorsion n W)

/-- The Whitehead group Wh(π₁). -/
abbrev whiteheadGroup : Type u := WhiteheadGroup (FundamentalGroup W.cobordism.carrier τ.basepoint)

/-- Zero torsion. -/
def zero : τ.whiteheadGroup := 0

end WhiteheadTorsion

/-- The hypotheses of the s-cobordism theorem: an h-cobordism of dimension at least 6 with trivial
torsion.  The theorem says that then `hcob.IsProduct`, by a diffeomorphism; this is neither proved
nor assumed here.  Only the dimension of the product is recorded. -/
structure SCobordismTheorem (n : Nat) where
  /-- Dimension hypothesis. -/
  dim_ge_5 : n ≥ 5
  /-- The h-cobordism. -/
  hcob : HCobordism.{u} n
  /-- Its torsion. -/
  torsion : WhiteheadTorsion.{u} n hcob
  /-- Torsion is trivial. -/
  torsion_trivial : Path torsion.torsion torsion.zero
  /-- Recorded dimension of the product collar `M × [0,1]`. -/
  productDim : Nat
  /-- The product with an interval has one dimension more than `M`. -/
  isProduct : Path productDim (n + 1)

/-- The product collar has the dimension of the h-cobordism.  This compares two numbers; it isn't
the conclusion of the s-cobordism theorem. -/
noncomputable def scobordism_product_path {n : Nat} (S : SCobordismTheorem n) :
    Path S.productDim S.hcob.cobordism.dimension :=
  Path.trans S.isProduct (Path.symm S.hcob.cobordism.dim_eq)

/-- The product cobordism of a nonempty manifold, with zero torsion, satisfies the hypotheses; for
it the conclusion is `productCobordism_isProduct`. -/
noncomputable def productSCobordism {n : Nat} (hn : n ≥ 5) (M : ManifoldData.{u} n)
    (x : M.carrier) : SCobordismTheorem.{u} n where
  dim_ge_5 := hn
  hcob := productCobordism M
  torsion := ⟨(x, 0), 0⟩
  torsion_trivial := Path.refl _
  productDim := n + 1
  isProduct := Path.refl (n + 1)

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

/-! ### The Arf invariant on the even L-groups

For every group π the coefficients can be reduced to ℤ/2.  A form of rank `r` then gives a quadratic
function `q` on (ℤ/2)ʳ.  The sum of `(-1)^{q(v)}` over all `v` is not zero, multiplicative on block
sums and unchanged by the other relations.  So its sign is a homomorphism on the L-group.  It is
negative exactly if `q` takes the value 1 more often than 0, that is, if the Arf invariant is 1. -/

section ArfOnL

open Matrix

variable (R : GroupRingData.{u})

/-- Reduction of the coefficients, with all group elements going to 1. -/
noncomputable def reduce : R.carrier →+* ZMod 2 :=
  (MonoidAlgebra.lift ℤ (ZMod 2) R.pi 1).toRingHom

theorem reduce_single (g : R.pi) (n : ℤ) : reduce R (MonoidAlgebra.single g n) = (n : ZMod 2) := by
  show MonoidAlgebra.lift ℤ (ZMod 2) R.pi 1 (MonoidAlgebra.single g n) = _
  rw [MonoidAlgebra.lift_single, MonoidHom.one_apply, zsmul_eq_mul, mul_one]

theorem reduce_bar (x : R.carrier) : reduce R (R.bar x) = reduce R x := by
  have h : (reduce R).toAddMonoidHom.comp (groupRingBarHom R) = (reduce R).toAddMonoidHom := by
    refine groupRing_hom_ext fun g => ?_
    show reduce R (R.bar (MonoidAlgebra.single g 1)) = reduce R (MonoidAlgebra.single g 1)
    rw [R.bar_single, reduce_single, reduce_single, one_mul]
    rcases Int.units_eq_one_or (R.orientation g) with h | h <;> rw [h] <;> rfl
  exact DFunLike.congr_fun h x

/-- The augmentation of `ℤ[π]`: the ring homomorphism that sends every element of the group
to 1. -/
noncomputable def augmentation : R.carrier →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ R.pi 1).toRingHom

theorem augmentation_single (g : R.pi) (n : ℤ) :
    augmentation R (MonoidAlgebra.single g n) = n := by
  show MonoidAlgebra.lift ℤ ℤ R.pi 1 (MonoidAlgebra.single g n) = _
  rw [MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]

theorem augmentation_surjective : Function.Surjective (augmentation R) :=
  fun n => ⟨MonoidAlgebra.single 1 n, augmentation_single R 1 n⟩

/-- Reduction is the augmentation followed by reduction mod 2. -/
theorem reduce_eq_augmentation : reduce R = (Int.castRingHom (ZMod 2)).comp (augmentation R) := by
  have h : (reduce R).toAddMonoidHom =
      ((Int.castRingHom (ZMod 2)).comp (augmentation R)).toAddMonoidHom := by
    refine groupRing_hom_ext fun g => ?_
    show reduce R (MonoidAlgebra.single g 1) =
      ((augmentation R (MonoidAlgebra.single g 1) : ℤ) : ZMod 2)
    rw [reduce_single, augmentation_single]
  exact RingHom.ext fun x => DFunLike.congr_fun h x

/-- The augmentation ideal, the kernel of the augmentation, is spanned by the elements `g - 1`. -/
theorem ker_augmentation :
    RingHom.ker (augmentation R) =
      Ideal.span (Set.range fun g : R.pi => (MonoidAlgebra.single g 1 - 1 : R.carrier)) := by
  refine le_antisymm (fun x hx => ?_) (Ideal.span_le.2 ?_)
  · have key : ∀ y : R.carrier, y - MonoidAlgebra.single 1 (augmentation R y) ∈
        Ideal.span (Set.range fun g : R.pi => (MonoidAlgebra.single g 1 - 1 : R.carrier)) := by
      intro y
      induction y using MonoidAlgebra.induction_on with
      | of g =>
        rw [MonoidAlgebra.of_apply, augmentation_single, ← MonoidAlgebra.one_def]
        exact Ideal.subset_span ⟨g, rfl⟩
      | add y z hy hz =>
        rw [map_add, MonoidAlgebra.single_add, add_sub_add_comm]
        exact add_mem hy hz
      | smul n y hy =>
        rw [map_zsmul, ← MonoidAlgebra.smul_single, ← smul_sub]
        exact zsmul_mem hy n
    have h := key x
    rwa [(RingHom.mem_ker).1 hx, MonoidAlgebra.single_zero, sub_zero] at h
  · rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, augmentation_single, sub_self]

/-- For a nontrivial group the augmentation ideal isn't zero. -/
theorem ker_augmentation_ne_bot [Nontrivial R.pi] : RingHom.ker (augmentation R) ≠ ⊥ := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : R.pi)
  have hmem : (MonoidAlgebra.single g 1 - 1 : R.carrier) ∈ RingHom.ker (augmentation R) := by
    rw [RingHom.mem_ker, map_sub, map_one, augmentation_single, sub_self]
  rw [h, Ideal.mem_bot, sub_eq_zero, MonoidAlgebra.one_def] at hmem
  exact hg (MonoidAlgebra.single_left_injective one_ne_zero hmem)

/-- The sign (-1)^a of an element of ℤ/2. -/
def signOf (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

theorem signOf_add (a b : ZMod 2) : signOf (a + b) = signOf a * signOf b := by
  revert a b; decide

/-- The quadratic function of a matrix over ℤ/2. -/
def quadOf {ι : Type*} [Fintype ι] (A : Matrix ι ι (ZMod 2)) (v : ι → ZMod 2) : ZMod 2 :=
  v ⬝ᵥ (A *ᵥ v)

/-- The Gauss sum: the number of zeros minus the number of ones of the quadratic function. -/
def gauss {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (ZMod 2)) : ℤ :=
  ∑ v : ι → ZMod 2, signOf (quadOf A v)

section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
theorem dot_transpose (A : Matrix ι ι (ZMod 2)) (v w : ι → ZMod 2) :
    v ⬝ᵥ (Aᵀ *ᵥ w) = w ⬝ᵥ (A *ᵥ v) := by
  rw [mulVec_transpose, dotProduct_mulVec, dotProduct_comm]

omit [DecidableEq ι] in
theorem quadOf_add (A : Matrix ι ι (ZMod 2)) (v w : ι → ZMod 2) :
    quadOf A (v + w) = quadOf A v + quadOf A w + v ⬝ᵥ ((A + Aᵀ) *ᵥ w) := by
  unfold quadOf
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, add_mulVec, dotProduct_add,
    dot_transpose]
  ring

/-- The sum of the signs of a linear function is zero, unless the function is. -/
theorem sum_linear (u : ι → ZMod 2) :
    ∑ v : ι → ZMod 2, signOf (v ⬝ᵥ u) = if u = 0 then (2 : ℤ) ^ Fintype.card ι else 0 := by
  split_ifs with h
  · subst h
    simp [signOf]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    have hi1 : u i = 1 := by
      have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact this _ hi
    have h₁ : ∀ v : ι → ZMod 2,
        signOf (v ⬝ᵥ u) = -signOf ((Equiv.addRight (Pi.single i (1 : ZMod 2)) v) ⬝ᵥ u) := by
      intro v
      rw [Equiv.coe_addRight, add_dotProduct, single_one_dotProduct, hi1, signOf_add]
      have : signOf 1 = -1 := by decide
      rw [this, mul_neg_one, neg_neg]
    have hs : ∑ v : ι → ZMod 2, signOf (v ⬝ᵥ u) = ∑ v : ι → ZMod 2, -signOf (v ⬝ᵥ u) :=
      Fintype.sum_equiv (Equiv.addRight (Pi.single i (1 : ZMod 2)))
        (fun v => signOf (v ⬝ᵥ u)) (fun v => -signOf (v ⬝ᵥ u)) h₁
    rw [Finset.sum_neg_distrib] at hs
    omega

/-- The square of the Gauss sum of a nonsingular form is a power of 2. -/
theorem gauss_sq (A : Matrix ι ι (ZMod 2)) (hA : IsUnit (A + Aᵀ)) :
    gauss A * gauss A = 2 ^ Fintype.card ι := by
  have h₁ : gauss A * gauss A =
      ∑ v : ι → ZMod 2, ∑ w : ι → ZMod 2, signOf (quadOf A w) * signOf (v ⬝ᵥ ((A + Aᵀ) *ᵥ w)) := by
    unfold gauss
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addLeft v) _ _ fun w => ?_).symm
    show signOf (quadOf A w) * _ = signOf (quadOf A v) * signOf (quadOf A (v + w))
    rw [quadOf_add, signOf_add, signOf_add]
    have : signOf (quadOf A v) * signOf (quadOf A v) = 1 := by
      rw [← signOf_add]
      have : ∀ a : ZMod 2, signOf (a + a) = 1 := by decide
      exact this _
    linear_combination (-signOf (quadOf A w) * signOf (v ⬝ᵥ ((A + Aᵀ) *ᵥ w))) * this
  rw [h₁, Finset.sum_comm]
  have h₂ : ∀ w : ι → ZMod 2, ∑ v : ι → ZMod 2,
      signOf (quadOf A w) * signOf (v ⬝ᵥ ((A + Aᵀ) *ᵥ w)) =
        if w = 0 then (2 : ℤ) ^ Fintype.card ι else 0 := by
    intro w
    rw [← Finset.mul_sum, sum_linear]
    by_cases hw : w = 0
    · subst hw
      simp [quadOf, signOf]
    · have : (A + Aᵀ) *ᵥ w ≠ 0 := by
        intro h
        apply hw
        obtain ⟨B, hB⟩ := hA.exists_left_inv
        rw [← one_mulVec w, ← hB, ← mulVec_mulVec, h, mulVec_zero]
      rw [if_neg this, if_neg hw, mul_zero]
  rw [Finset.sum_congr rfl fun w _ => h₂ w]
  simp

/-- The Gauss sum of a nonsingular form is not zero. -/
theorem gauss_ne_zero (A : Matrix ι ι (ZMod 2)) (hA : IsUnit (A + Aᵀ)) : gauss A ≠ 0 := by
  intro h
  have := gauss_sq A hA
  rw [h, zero_mul] at this
  exact (pow_ne_zero _ two_ne_zero) this.symm

/-- The Gauss sum of an orthogonal sum is the product. -/
theorem gauss_fromBlocks (A : Matrix ι ι (ZMod 2)) (B : Matrix κ κ (ZMod 2)) :
    gauss (fromBlocks A 0 0 B) = gauss A * gauss B := by
  unfold gauss
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ (ZMod 2)) _ _ fun v => ?_
  rw [← signOf_add]
  refine _root_.congrArg signOf ?_
  unfold quadOf
  rw [dotProduct_block, fromBlocks_mulVec]
  simp only [zero_mulVec, add_zero, zero_add]
  rfl

/-- Renaming the basis doesn't change the Gauss sum. -/
theorem gauss_submatrix (A : Matrix ι ι (ZMod 2)) (e : κ ≃ ι) :
    gauss (A.submatrix e e) = gauss A := by
  unfold gauss
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ fun v => ?_
  refine _root_.congrArg signOf ?_
  unfold quadOf
  rw [submatrix_mulVec_equiv]
  show v ⬝ᵥ ((A *ᵥ (v ∘ e.symm)) ∘ e) = (v ∘ e.symm) ⬝ᵥ (A *ᵥ (v ∘ e.symm))
  rw [comp_equiv_symm_dotProduct]

/-- A change of basis doesn't change the Gauss sum. -/
theorem gauss_basis (A P : Matrix ι ι (ZMod 2)) (hP : IsUnit P) :
    gauss (P * A * Pᵀ) = gauss A := by
  obtain ⟨P, rfl⟩ := hP
  have h₁ : ∀ v : ι → ZMod 2, quadOf (P.1 * A * P.1ᵀ) v = quadOf A (P.1ᵀ *ᵥ v) := by
    intro v
    unfold quadOf
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, mulVec_transpose]
  unfold gauss
  refine Fintype.sum_equiv
    { toFun := fun v => P.1ᵀ *ᵥ v
      invFun := fun v => (P⁻¹).1ᵀ *ᵥ v
      left_inv := fun v => by
        show (P⁻¹).1ᵀ *ᵥ (P.1ᵀ *ᵥ v) = v
        rw [mulVec_mulVec, ← transpose_mul, Units.mul_inv, transpose_one, one_mulVec]
      right_inv := fun v => by
        show P.1ᵀ *ᵥ ((P⁻¹).1ᵀ *ᵥ v) = v
        rw [mulVec_mulVec, ← transpose_mul, Units.inv_mul, transpose_one, one_mulVec] } _ _
    fun v => _root_.congrArg signOf (h₁ v)

/-- Adding χ + χᵀ doesn't change the quadratic function mod 2. -/
theorem gauss_even (A X : Matrix ι ι (ZMod 2)) : gauss (A + (X + Xᵀ)) = gauss A := by
  unfold gauss
  refine Finset.sum_congr rfl fun v _ => _root_.congrArg signOf ?_
  unfold quadOf
  rw [add_mulVec, dotProduct_add, add_mulVec, dotProduct_add, dot_transpose]
  have : ∀ a b : ZMod 2, a + (b + b) = a := by decide
  exact this _ _

end

/-- The reduction of a form mod 2. -/
noncomputable def EvenForm.reduced {R : GroupRingData.{u}} {ε : ℤˣ} {r : ℕ} (ψ : EvenForm R ε r) :
    Matrix (Fin r) (Fin r) (ZMod 2) :=
  ψ.matrix.map (reduce R)

theorem map_adjoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) R.carrier) :
    (adjoint R A).map (reduce R) = (A.map (reduce R))ᵀ := by
  ext i j
  exact reduce_bar R (A j i)

theorem reduce_sign (ε : ℤˣ) (x : R.carrier) : reduce R ((ε : ℤ) • x) = reduce R x := by
  rw [map_zsmul]
  rcases Int.units_eq_one_or ε with h | h
  · rw [h, Units.val_one, one_smul]
  · rw [h, Units.val_neg, Units.val_one, neg_smul, one_smul]
    exact ZMod.neg_eq_self_mod_two _

theorem map_sign {m n : ℕ} (ε : ℤˣ) (A : Matrix (Fin m) (Fin n) R.carrier) :
    ((ε : ℤ) • A).map (reduce R) = A.map (reduce R) := by
  ext i j
  exact reduce_sign R ε (A i j)

theorem EvenForm.reduced_nonsingular {ε : ℤˣ} {r : ℕ} (ψ : EvenForm R ε r) :
    IsUnit (ψ.reduced + ψ.reducedᵀ) := by
  have h := ψ.nonsingular.map (RingHom.mapMatrix (reduce R) :
    Matrix (Fin r) (Fin r) R.carrier →+* Matrix (Fin r) (Fin r) (ZMod 2))
  rw [map_add] at h
  have e : (RingHom.mapMatrix (reduce R)) ((ε : ℤ) • adjoint R ψ.matrix) = ψ.reducedᵀ :=
    (map_sign R ε _).trans (map_adjoint R _)
  rw [e] at h
  exact h

/-- The sign of a nonzero integer as a unit. -/
noncomputable def signUnit (a : ℤ) : ℤˣ := if 0 < a then 1 else -1

theorem signUnit_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    signUnit (a * b) = signUnit a * signUnit b := by
  unfold signUnit
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · rw [if_pos (mul_pos_of_neg_of_neg ha hb), if_neg ha.not_gt, if_neg hb.not_gt]; rfl
  · rw [if_neg (mul_neg_of_neg_of_pos ha hb).not_gt, if_neg ha.not_gt, if_pos hb]; rfl
  · rw [if_neg (mul_neg_of_pos_of_neg ha hb).not_gt, if_pos ha, if_neg hb.not_gt]; rfl
  · rw [if_pos (mul_pos ha hb), if_pos ha, if_pos hb]; rfl

/-- **The Arf invariant as a homomorphism** from the even L-group to {±1}, written additively: the
sign of the Gauss sum. -/
noncomputable def arfHom (ε : ℤˣ) : EvenLGroup R ε →+ Additive ℤˣ :=
  QuotientAddGroup.lift _
    (FreeAddCommGroup.lift fun ψ : Σ r, EvenForm R ε r =>
      Additive.ofMul (signUnit (gauss ψ.2.reduced)))
    (by
      rw [AddSubgroup.closure_le]
      intro x hx
      show FreeAddCommGroup.lift _ x = 0
      cases hx with
      | sum ψ φ θ h =>
        rw [map_sub, map_add, FreeAddCommGroup.lift_apply_of, FreeAddCommGroup.lift_apply_of,
          FreeAddCommGroup.lift_apply_of, sub_eq_zero]
        have e : θ.reduced =
            (fromBlocks ψ.reduced 0 0 φ.reduced).submatrix finSumFinEquiv.symm
              finSumFinEquiv.symm := by
          unfold EvenForm.reduced
          rw [h, blockSum, ← submatrix_map, fromBlocks_map]
          rw [Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]
        show Additive.ofMul (signUnit (gauss θ.reduced)) =
          Additive.ofMul (signUnit (gauss ψ.reduced) * signUnit (gauss φ.reduced))
        rw [e, gauss_submatrix, gauss_fromBlocks,
          signUnit_mul (gauss_ne_zero _ (ψ.reduced_nonsingular R))
            (gauss_ne_zero _ (φ.reduced_nonsingular R))]
      | even ψ φ χ h =>
        rw [map_sub, FreeAddCommGroup.lift_apply_of, FreeAddCommGroup.lift_apply_of, sub_eq_zero]
        have e : φ.reduced = ψ.reduced + (χ.map (reduce R) + (χ.map (reduce R))ᵀ) := by
          unfold EvenForm.reduced
          rw [h, Matrix.map_add _ (map_add _), Matrix.map_sub _ (map_sub _), map_sign, map_adjoint]
          ext i j
          rw [Matrix.add_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.add_apply]
          have : ∀ a b c : ZMod 2, a + (b - c) = a + (b + c) := by decide
          exact this _ _ _
        show Additive.ofMul (signUnit (gauss φ.reduced)) =
          Additive.ofMul (signUnit (gauss ψ.reduced))
        rw [e, gauss_even]
      | basis ψ φ P h =>
        rw [map_sub, FreeAddCommGroup.lift_apply_of, FreeAddCommGroup.lift_apply_of, sub_eq_zero]
        have e : φ.reduced = P.1.map (reduce R) * ψ.reduced * (P.1.map (reduce R))ᵀ := by
          unfold EvenForm.reduced
          rw [h, Matrix.map_mul, Matrix.map_mul, map_adjoint]
        have hP : IsUnit (P.1.map (reduce R)) :=
          P.isUnit.map (RingHom.mapMatrix (reduce R) :
            Matrix _ _ R.carrier →+* Matrix _ _ (ZMod 2))
        show Additive.ofMul (signUnit (gauss φ.reduced)) =
          Additive.ofMul (signUnit (gauss ψ.reduced))
        rw [e, gauss_basis _ _ hP]
      | hyperbolic ψ h =>
        rw [FreeAddCommGroup.lift_apply_of]
        have e : ψ.reduced = !![0, 1; 0, 0] := by
          unfold EvenForm.reduced
          rw [h]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [hyperbolicMatrix]
        show Additive.ofMul (signUnit (gauss ψ.reduced)) = Additive.ofMul 1
        rw [e]
        have : gauss (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 2 := by decide
        rw [this]
        rfl)

theorem arfHom_toL {ε : ℤˣ} {r : ℕ} (ψ : EvenForm R ε r) :
    arfHom R ε ψ.toL = Additive.ofMul (signUnit (gauss ψ.reduced)) :=
  FreeAddCommGroup.lift_apply_of _ _

/-! ### The elliptic form in degree 4k + 2 -/

/-- An integer matrix as a matrix over the group ring. -/
noncomputable def intMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin m) (Fin n) R.carrier :=
  A.map (Int.castRingHom R.carrier)

theorem bar_intCast (n : ℤ) : R.bar (n : R.carrier) = n := by
  have h : R.bar 1 = 1 := by
    show R.bar (MonoidAlgebra.single 1 1) = MonoidAlgebra.single 1 1
    rw [R.bar_single, inv_one, map_one, Units.val_one, mul_one]
  rw [← zsmul_one, R.bar_zsmul, h]

theorem adjoint_intMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    adjoint R (intMatrix R A) = intMatrix R Aᵀ := by
  refine Matrix.ext fun i j => ?_
  exact bar_intCast R (A j i)

theorem intMatrix_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℤ) (B : Matrix (Fin m) (Fin n) ℤ) :
    intMatrix R (A * B) = intMatrix R A * intMatrix R B :=
  Matrix.map_mul

theorem intMatrix_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    intMatrix R (A + B) = intMatrix R A + intMatrix R B :=
  Matrix.map_add _ (map_add _) A B

theorem intMatrix_one {n : ℕ} : intMatrix R (1 : Matrix (Fin n) (Fin n) ℤ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem intMatrix_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    intMatrix R (-A) = -intMatrix R A := by
  refine Matrix.ext fun i j => ?_
  exact map_neg (Int.castRingHom R.carrier) (A i j)

theorem intMatrix_blockSum {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) :
    intMatrix R (blockSum A B) = blockSum (intMatrix R A) (intMatrix R B) := by
  unfold intMatrix blockSum
  rw [← submatrix_map, fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Matrix.map_zero _ (map_zero _)]

/-- An invertible integer matrix over the group ring. -/
noncomputable def intUnit {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (h₁ : A * B = 1)
    (h₂ : B * A = 1) : (Matrix (Fin n) (Fin n) R.carrier)ˣ where
  val := intMatrix R A
  inv := intMatrix R B
  val_inv := by rw [← intMatrix_mul, h₁, intMatrix_one]
  inv_val := by rw [← intMatrix_mul, h₂, intMatrix_one]

/-- The skew-quadratic form of an integer matrix `A` with `A - Aᵀ` invertible. -/
noncomputable def intForm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (h₁ : (A - Aᵀ) * B = 1)
    (h₂ : B * (A - Aᵀ) = 1) : EvenForm R (evenSign 1) n where
  matrix := intMatrix R A
  nonsingular := by
    have e : intMatrix R A + ((evenSign 1 : ℤˣ) : ℤ) • adjoint R (intMatrix R A) =
        intMatrix R (A - Aᵀ) := by
      have hs : ((evenSign 1 : ℤˣ) : ℤ) = -1 := by decide
      rw [hs, neg_one_zsmul, adjoint_intMatrix, sub_eq_add_neg, intMatrix_add, intMatrix_neg]
    rw [e]
    exact (intUnit R _ B h₁ h₂).isUnit

/-- The elliptic form `x² + xy + y²` over ℤ[π]. -/
noncomputable def ellipticL : EvenForm R (evenSign 1) 2 :=
  intForm R !![1, 1; 0, 1] !![0, -1; 1, 0] (by decide) (by decide)

/-- The hyperbolic plane `xy` over ℤ[π]. -/
noncomputable def hyperbolicL : EvenForm R (evenSign 1) 2 :=
  intForm R !![0, 1; 0, 0] !![0, -1; 1, 0] (by decide) (by decide)

theorem hyperbolicL_toL : (hyperbolicL R).toL = 0 := by
  refine EvenForm.toL_hyperbolic R _ ?_
  refine Matrix.ext fun i j => ?_
  show ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j : R.carrier) = hyperbolicMatrix R i j
  fin_cases i <;> fin_cases j <;> simp [hyperbolicMatrix]

/-- The class of the elliptic form is not zero, for every group π: its Arf invariant is 1. -/
theorem ellipticL_ne_zero : (ellipticL R).toL ≠ 0 := by
  intro h
  have h₁ := (arfHom_toL R (ellipticL R)).symm.trans ((_root_.congrArg _ h).trans (map_zero _))
  have e : (ellipticL R).reduced = !![1, 1; 0, 1] := by
    ext i j
    show reduce R (((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : R.carrier) = _
    rw [map_intCast]
    fin_cases i <;> fin_cases j <;> rfl
  have g : gauss (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) = -2 := by decide
  rw [e, g] at h₁
  have h₂ : signUnit (-2) = 1 := h₁
  rw [signUnit, if_neg (by decide)] at h₂
  exact absurd h₂ (by decide)

/-- Twice the elliptic form is two hyperbolic planes, after a change of basis over ℤ and a change of
the matrix by some χ + χ*.  So its class has order 2. -/
theorem ellipticL_add_self : (ellipticL R).toL + (ellipticL R).toL = 0 := by
  let J : Matrix (Fin 4) (Fin 4) ℤ := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]
  let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 1; 0, 1, -1, 0; 1, 0, -1, -1; 1, 1, -1, -1]
  let P' : Matrix (Fin 4) (Fin 4) ℤ := !![1, -1, 1, 0; 0, 0, -1, 1; 0, -1, -1, 1; 1, 0, 1, -1]
  let X : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, -1, 0; 0, 1, 2, 3; 0, 0, 2, 4; 0, 0, 0, 3]
  let E : Matrix (Fin 4) (Fin 4) ℤ := !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 1; 0, 0, 0, 1]
  let H : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]
  let Q : Matrix (Fin 4) (Fin 4) ℤ := H + (X + Xᵀ)
  let e := intForm R E J (by decide) (by decide)
  let h := intForm R H J (by decide) (by decide)
  let q := intForm R Q J (by decide) (by decide)
  have he : e.toL = (ellipticL R).toL + (ellipticL R).toL :=
    EvenForm.toL_sum R (ellipticL R) (ellipticL R) e
      ((_root_.congrArg (intMatrix R)
        (show E = blockSum !![1, 1; 0, 1] !![1, 1; 0, 1] by
          decide)).trans (intMatrix_blockSum R _ _))
  have hh : h.toL = (hyperbolicL R).toL + (hyperbolicL R).toL :=
    EvenForm.toL_sum R (hyperbolicL R) (hyperbolicL R) h
      ((_root_.congrArg (intMatrix R)
        (show H = blockSum !![0, 1; 0, 0] !![0, 1; 0, 0] by
          decide)).trans (intMatrix_blockSum R _ _))
  have h₁ : q.toL = e.toL := by
    refine sub_eq_zero.1 ((QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure
      (.basis e q (intUnit R P P' (by decide) (by decide)) ?_)))
    show intMatrix R Q = intMatrix R P * intMatrix R E * adjoint R (intMatrix R P)
    rw [adjoint_intMatrix, ← intMatrix_mul, ← intMatrix_mul]
    exact _root_.congrArg (intMatrix R) (by decide)
  have h₂ : q.toL = h.toL := by
    refine sub_eq_zero.1 ((QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure
      (.even h q (intMatrix R X) ?_)))
    show intMatrix R (H + (X + Xᵀ)) = intMatrix R H + _
    have hs : ((evenSign 1 : ℤˣ) : ℤ) = -1 := by decide
    rw [hs, neg_one_zsmul, sub_neg_eq_add, adjoint_intMatrix, ← intMatrix_add, ← intMatrix_add]
  rw [← he, ← h₁, h₂, hh, hyperbolicL_toL, add_zero]

end ArfOnL

/-- The Wall group L₂ of the trivial group, given by forms over ℤ.  The Arf invariant is a
homomorphism from it to {±1} (`arfHom`); that this is an isomorphism is not proved here. -/
noncomputable def arfWallGroup : WallGroup.{0, 0} 2 :=
  evenWallGroup GroupRingData.trivial 1

/-- The class of the elliptic form is not zero in `L₂`, and twice it is. -/
theorem arfWallGroup_elliptic :
    (ellipticL GroupRingData.trivial).toL ≠ arfWallGroup.zero ∧
      arfWallGroup.add (ellipticL GroupRingData.trivial).toL
        (ellipticL GroupRingData.trivial).toL = arfWallGroup.zero :=
  ⟨ellipticL_ne_zero _, ellipticL_add_self _⟩
end SurgeryTheory
end Homotopy
end Path
end ComputationalPaths
