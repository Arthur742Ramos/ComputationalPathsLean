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
| `NormalMap` | Normal map (degree-one map with bundle data) |
| `SurgeryData` | Surgery on a manifold |
| `WallGroup` | Wall L-groups |
| `SurgeryExactSequence` | Surgery exact sequence |
| `surgery_identity_normal` | A map recorded with degree one is a normal map |
| `surgery_kills_homotopy` | Surgery raises the connectivity by one |
| `not_of_obstruction_ne_zero` | A nonzero obstruction rules out a manifold structure |
| `arf_eq_of_iso` | The Arf invariant is an isomorphism invariant |
| `hyperbolic_not_iso_elliptic` | Two forms with the same bilinear form that differ |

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

/-- A Poincaré duality space of formal dimension n. -/
structure PoincareDualitySpace (n : Nat) where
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

/-- A Poincaré duality pair (X, ∂X). -/
structure PoincarePair.{u_1} (n : Nat) where
  /-- The space X. -/
  space : PoincareDualitySpace.{u_1} n
  /-- The boundary ∂X. -/
  boundary : Type u
  /-- Inclusion ∂X → X. -/
  inclusion : boundary → space.carrier
  /-- Recorded formal dimension of the boundary `∂X`. -/
  boundaryDim : Nat
  /-- The boundary has one dimension less than the space. -/
  boundary_dim : Path (boundaryDim + 1) n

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

/-- A quadratic form over ℤ/2 with its bilinear form, on a finite group written
additively.  ℤ/2 is `Bool` with exclusive or as addition. -/
structure QuadraticRefinement (V : Type u) where
  /-- Addition of vectors. -/
  add : V → V → V
  /-- The quadratic form. -/
  form : V → Bool
  /-- The bilinear form. -/
  bilinear : V → V → Bool
  /-- The bilinear form is the deviation of the quadratic form from being
  additive. -/
  polarization : ∀ u v, Path (form (add u v)) (xor (xor (form u) (form v)) (bilinear u v))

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

/-- The hyperbolic form `x y`. -/
noncomputable def hyperbolicForm : QuadraticRefinement (Bool × Bool) where
  add := addPair
  form := fun v => v.1 && v.2
  bilinear := pairing
  polarization := fun u v => Path.stepChain (by revert u v; decide)

/-- The elliptic form `x² + x y + y²`. -/
noncomputable def ellipticForm : QuadraticRefinement (Bool × Bool) where
  add := addPair
  form := fun v => xor (xor v.1 (v.1 && v.2)) v.2
  bilinear := pairing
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
