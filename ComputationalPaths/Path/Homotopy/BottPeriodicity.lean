/-
# Bott Periodicity (computational paths)

This module records an axiom-free interface for Bott periodicity in the
computational paths framework. The definitions are structural: they specify
complex and real Bott periodicity data, clutching constructions, Adams
operations on K-theory, and cannibalistic classes.

## Key Results

- `PointedEquiv`: pointed equivalence between pointed types
- `BottPeriodicityData`: pi2(BU) ~= Int and BU ~= Omega^2 BU
- `RealBottPeriodicityData`: BO ~= Omega^8 BO
- `ClutchingConstruction`: a bundle over a suspension glued along a clutching map
- `ClutchingConstruction.action_const`: without a topology the gluing maps are identities
- `AdamsOperation`: Adams operations psi^k on K0, additive and with psi^k psi^l = psi^(kl)
- `sphereAdams`: the operations `k^n` on the reduced K-theory of the sphere `S^(2n)`
- `CannibalisticClass`: the class rho^k with psi^k U = rho^k U for the Thom class U
- `sphereCannibalistic`: rho^k = k^n for a bundle of rank n over a point

## References

- Bott, "The periodicity theorem for the classical groups"
- Atiyah, "K-Theory"
- Hatcher, "Vector Bundles and K-Theory"
-/

import ComputationalPaths.Path.Homotopy.IteratedLoopSpace
import ComputationalPaths.Path.Homotopy.HigherHomotopy
import ComputationalPaths.Path.Homotopy.SuspensionLoop
import ComputationalPaths.Path.Homotopy.FiberBundle
import ComputationalPaths.Path.Homotopy.VectorBundle
import ComputationalPaths.Path.CompPath.SuspensionSpace
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Algebra.KTheory
import ComputationalPaths.Path.Algebra.GroupStructures

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace BottPeriodicity

open SuspensionLoop
open IteratedLoopSpace
open FiberBundle
open ComputationalPaths.Path.Algebra

universe u

/-! ## Pointed equivalences -/

/-- A pointed equivalence between pointed types. -/
structure PointedEquiv (X Y : Pointed) where
  /-- Underlying equivalence. -/
  toEquiv : SimpleEquiv X.carrier Y.carrier
  /-- Basepoint preservation as a path. -/
  map_pt : Path (toEquiv.toFun X.pt) Y.pt

namespace PointedEquiv

/-- Convert a pointed equivalence to a pointed map. -/
noncomputable def toPointedMap {X Y : Pointed} (e : PointedEquiv X Y) : PointedMap X Y where
  toFun := e.toEquiv.toFun
  map_pt := e.map_pt.toEq

/-- Identity pointed equivalence. -/
noncomputable def refl (X : Pointed) : PointedEquiv X X where
  toEquiv := SimpleEquiv.refl X.carrier
  map_pt := Path.refl X.pt

end PointedEquiv

/-! ## Bott periodicity data -/

/-- The second homotopy group of a pointed type (universe-adjusted). -/
abbrev pi2 (X : Pointed) : Type (u + 2) :=
  HigherHomotopy.PiTwo X.carrier X.pt

/-- Two-fold loop space Omega^2 as a pointed type. -/
noncomputable abbrev omega2 (X : Pointed) : Pointed :=
  OmegaN 2 X

/-- Bott periodicity data for a BU-like pointed space.

No pointed type has such data (`BottPeriodicityData.false`).  `pi2` is the group of
genuine 2-loops modulo derivations, which has one element, so it is not equivalent
to `Int`.  The topological theorem concerns the space `BU`, which the genuine paths
of a type don't model. -/
structure BottPeriodicityData (BU : Pointed) where
  /-- Equivalence pi2(BU) ~= Int. -/
  pi2_equiv_int : SimpleEquiv (pi2 BU) Int
  /-- Pointed equivalence BU ~= Omega^2 BU. -/
  bott_equiv : PointedEquiv BU (omega2 BU)

/-- The second homotopy group of genuine 2-loops has at most one element. -/
theorem pi2_subsingleton (X : Pointed) (x y : pi2 X) : x = y := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  exact Quotient.sound ⟨OmegaGroupoid.contractibility₃ _ _⟩

namespace BottPeriodicityData

/-- No pointed type has Bott periodicity data. -/
theorem false {BU : Pointed} (B : BottPeriodicityData BU) : False := by
  have h := _root_.congrArg B.pi2_equiv_int.toFun
    (pi2_subsingleton BU (B.pi2_equiv_int.invFun 0) (B.pi2_equiv_int.invFun 1))
  rw [B.pi2_equiv_int.right_inv, B.pi2_equiv_int.right_inv] at h
  exact absurd h (by decide)

/-- The pi2 equivalence from Bott periodicity data. -/
noncomputable def pi2EquivInt {BU : Pointed} (B : BottPeriodicityData BU) :
    SimpleEquiv (pi2 BU) Int :=
  B.pi2_equiv_int

/-- The Bott equivalence as a pointed map. -/
noncomputable def bottMap {BU : Pointed} (B : BottPeriodicityData BU) :
    PointedMap BU (omega2 BU) :=
  B.bott_equiv.toPointedMap

end BottPeriodicityData

/-! ## Real Bott periodicity -/

/-- Eight-fold loop space Omega^8 as a pointed type. -/
noncomputable abbrev omega8 (X : Pointed) : Pointed :=
  OmegaN 8 X

/-- Real Bott periodicity data (8-periodicity).

As for the complex case this is not the topological theorem.  `omega8` is the type of eight-fold
genuine loops, that is iterated lists of steps, and not the loop space of a topological space, and
nothing here says that the pointed type is the space `BO`. -/
structure RealBottPeriodicityData (BO : Pointed) where
  /-- Pointed equivalence BO ~= Omega^8 BO. -/
  bott_equiv : PointedEquiv BO (omega8 BO)

namespace RealBottPeriodicityData

/-- The real Bott equivalence as a pointed map. -/
noncomputable def bottMap {BO : Pointed} (B : RealBottPeriodicityData BO) :
    PointedMap BO (omega8 BO) :=
  B.bott_equiv.toPointedMap

end RealBottPeriodicityData

/-! ## Clutching construction -/

/-- A pointed sphere-like type used for clutching data. -/
structure SphereData where
  /-- Underlying type. -/
  carrier : Type u
  /-- Basepoint. -/
  base : carrier

namespace SphereData

/-- View a sphere-like type as a pointed type. -/
noncomputable def toPointed (S : SphereData) : Pointed :=
  { carrier := S.carrier, pt := S.base }

end SphereData

/-- The suspension base used for clutching constructions. -/
noncomputable def clutchingBase (S : SphereData) : Pointed :=
  { carrier := CompPath.SuspensionCompPath S.carrier
    pt := CompPath.SuspensionCompPath.north (X := S.carrier) }

/-- The suspension of a pointed type has one point. -/
theorem suspension_eq_north (S : SphereData) (z : (clutchingBase S).carrier) :
    CompPath.SuspensionCompPath.north = z := by
  induction z using Quot.ind with
  | _ x =>
    cases x with
    | inl t => cases t; rfl
    | inr t => cases t; exact (CompPath.SuspensionCompPath.merid S.base).toEq

/-- Clutching construction for a clutching map from a pointed type `S` to a pointed type `BU` that
acts on the fibre: a bundle over the suspension of `S`, trivial over both cones, where the two
trivializations differ over `s` by the action of the clutching map at `s`.

For the usual construction `S` is a sphere and `BU` stands for the structure group.  Here `S` is any
pointed type without a topology.  Its suspension is a point, so the gluing maps are forced to be
the identity (`action_const`), and the bundle is trivial. -/
structure ClutchingConstruction (S : SphereData) (BU : Pointed) where
  /-- The clutching map on the equator sphere. -/
  clutchingMap : S.carrier → BU.carrier
  /-- Basepoint preservation for the clutching map. -/
  clutching_base : Path (clutchingMap S.base) BU.pt
  /-- Total space of the resulting bundle. -/
  total : Type u
  /-- Model fiber. -/
  fiber : Type u
  /-- The structure group acts on the fibre. -/
  action : BU.carrier → SimpleEquiv fiber fiber
  /-- The basepoint acts as the identity. -/
  action_base : ∀ v, Path ((action BU.pt).toFun v) v
  /-- Bundle over the suspension base. -/
  bundle : FiberBundleData (clutchingBase S).carrier total fiber
  /-- The bundle is glued from two trivial bundles: the point `v` of the fibre over the north pole
  is the point `φ(s) v` of the fibre over the south pole. -/
  glued : ∀ s v, Path (bundle.modelToFiber (CompPath.SuspensionCompPath.north) v).1
    (bundle.modelToFiber (CompPath.SuspensionCompPath.south)
      ((action (clutchingMap s)).toFun v)).1

namespace ClutchingConstruction

/-- The clutching map as a pointed map. -/
noncomputable def clutchingPointedMap {S : SphereData} {BU : Pointed}
    (C : ClutchingConstruction S BU) :
    PointedMap (S.toPointed) BU :=
  { toFun := C.clutchingMap
    map_pt := C.clutching_base.toEq }

/-- All values of the clutching map act as the identity.  Topologically nontrivial clutching maps
need a suspension whose meridians are not equal, which types without a topology don't have. -/
theorem action_const {S : SphereData} {BU : Pointed} (C : ClutchingConstruction S BU)
    (s : S.carrier) (v : C.fiber) : (C.action (C.clutchingMap s)).toFun v = v := by
  have h1 := (C.glued s v).toEq
  have h2 := (C.glued S.base v).toEq
  have h0 : (C.action (C.clutchingMap S.base)).toFun v = v := by
    rw [C.clutching_base.toEq]
    exact (C.action_base v).toEq
  rw [h0] at h2
  have h3 := Subtype.ext (h1.symm.trans h2)
  have h4 := _root_.congrArg (C.bundle.fiberToModel (CompPath.SuspensionCompPath.south)) h3
  exact ((C.bundle.model_roundtrip _ _).symm.trans h4).trans (C.bundle.model_roundtrip _ _)

/-- The trivial bundle over the suspension, for a constant clutching map. -/
noncomputable def trivial (S : SphereData) (BU : Pointed) (F : Type u) :
    ClutchingConstruction S BU where
  clutchingMap := fun _ => BU.pt
  clutching_base := Path.refl _
  total := F
  fiber := F
  action := fun _ => SimpleEquiv.refl F
  action_base := fun v => Path.refl v
  bundle :=
    { proj := fun _ => CompPath.SuspensionCompPath.north
      fiberEquiv := fun b =>
        { toFun := fun x => x.1
          invFun := fun v => ⟨v, suspension_eq_north S b⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } }
  glued := fun _ _ => Path.refl _

/-- Exchanging the two points of the fibre is not the action of a clutching map. -/
theorem no_swap (S : SphereData) (BU : Pointed) :
    ¬ ∃ C : ClutchingConstruction S BU, ∃ s v, (C.action (C.clutchingMap s)).toFun v ≠ v :=
  fun ⟨C, s, v, h⟩ => h (C.action_const s v)

end ClutchingConstruction

/-! ## Adams operations on K-theory -/

/-- Adams operations on K0: a family of additive maps with `ψ¹ = id` and `ψᵏ ψˡ = ψᵏˡ`.

For topological K-theory they are also ring homomorphisms with `ψᵏ L = Lᵏ` for line bundles, which
determines them.  That needs the product on K0, see `AdamsOperations`. -/
structure AdamsOperation {M : Type u} (S : StrictMonoid M) where
  /-- The Adams operation psi^k. -/
  psi : Nat → KTheory.K0 S → KTheory.K0 S
  /-- psi^1 is the identity. -/
  psi_one : ∀ x, psi 1 x = x
  /-- psi^0 fixes the zero class. -/
  psi_zero : psi 0 (KTheory.zero S) = KTheory.zero S
  /-- Each psi^k is additive. -/
  psi_add : ∀ k x y, psi k (KTheory.add x y) = KTheory.add (psi k x) (psi k y)
  /-- psi^k psi^l = psi^(k l). -/
  psi_comp : ∀ k l x, psi k (psi l x) = psi (k * l) x

namespace AdamsOperation

/-- Adams operations commute with each other. -/
theorem psi_commute {M : Type u} {S : StrictMonoid M} (A : AdamsOperation S) (k l : Nat)
    (x : KTheory.K0 S) : A.psi k (A.psi l x) = A.psi l (A.psi k x) := by
  rw [A.psi_comp, A.psi_comp, Nat.mul_comm]

/-- Path-typed psi^1 identity. -/
noncomputable def psi_one_path {M : Type u} {S : StrictMonoid M}
    (A : AdamsOperation S) (x : KTheory.K0 S) :
    Path (A.psi 1 x) x :=
  Path.stepChain (A.psi_one x)

/-- Path-typed psi^0 on zero. -/
noncomputable def psi_zero_path {M : Type u} {S : StrictMonoid M}
    (A : AdamsOperation S) :
    Path (A.psi 0 (KTheory.zero S)) (KTheory.zero S) :=
  Path.stepChain A.psi_zero

/-- Certificate for one Adams operation evaluation, including path algebra
coherence for the recorded action path. -/
structure ActionCertificate {M : Type u} (S : StrictMonoid M) where
  /-- Adams operation being sampled. -/
  operation : AdamsOperation S
  /-- Adams index. -/
  index : Nat
  /-- Source K-theory class. -/
  source : KTheory.K0 S
  /-- Target K-theory class. -/
  target : KTheory.K0 S
  /-- Computational path witnessing the sampled action. -/
  actionPath : Path (operation.psi index source) target
  /-- Right-unit rewrite coherence for the action witness. -/
  actionRightUnit : RwEq (Path.trans actionPath (Path.refl target)) actionPath
  /-- Inverse-cancellation rewrite coherence for the action witness. -/
  actionInverseCancel :
    RwEq (Path.trans actionPath (Path.symm actionPath))
      (Path.refl (operation.psi index source))

/-- Build an Adams action certificate from an explicit target path. -/
noncomputable def actionCertificate {M : Type u} {S : StrictMonoid M}
    (A : AdamsOperation S) (k : Nat) (x y : KTheory.K0 S)
    (p : Path (A.psi k x) y) : ActionCertificate S where
  operation := A
  index := k
  source := x
  target := y
  actionPath := p
  actionRightUnit := rweq_cmpA_refl_right p
  actionInverseCancel := rweq_cmpA_inv_right p

/-- The trivial Adams operation: all psi^k are the identity. -/
noncomputable def trivial {M : Type u} (S : StrictMonoid M) : AdamsOperation S where
  psi := fun _ x => x
  psi_one := by intro _; rfl
  psi_zero := rfl
  psi_add := fun _ _ _ => rfl
  psi_comp := fun _ _ _ => rfl

/-- The Adams operations on the reduced K-theory of the sphere `S²ⁿ`, which is `ℤ`: `ψᵏ` is
multiplication by `kⁿ`. -/
noncomputable def sphereAdams (n : Nat) : AdamsOperation KTheory.natMonoid where
  psi := fun k x => KTheory.k0Nat.invFun ((k : Int) ^ n * KTheory.k0Nat.toFun x)
  psi_one := fun x => by
    show KTheory.k0Nat.invFun (((1 : Nat) : Int) ^ n * _) = x
    rw [Int.natCast_one, Int.one_pow, Int.one_mul, KTheory.k0Nat.left_inv]
  psi_zero := by
    have h : KTheory.k0Nat.toFun (KTheory.zero KTheory.natMonoid) = 0 := rfl
    rw [h, Int.mul_zero]
    exact KTheory.k0Nat.left_inv (KTheory.zero KTheory.natMonoid)
  psi_add := fun k x y => by
    have h : ∀ u v : KTheory.K0 KTheory.natMonoid,
        KTheory.k0Nat.toFun u = KTheory.k0Nat.toFun v → u = v := fun u v h => by
      rw [← KTheory.k0Nat.left_inv u, h, KTheory.k0Nat.left_inv]
    apply h
    simp only [KTheory.k0Nat_add, KTheory.k0Nat.right_inv, Int.mul_add]
  psi_comp := fun k l x => by
    rw [KTheory.k0Nat.right_inv, ← Int.mul_assoc, ← Int.mul_pow, ← Int.natCast_mul]

/-- For `n > 0` the operation `ψ²` on the K-theory of `S²ⁿ` is not the identity. -/
theorem sphereAdams_ne_id (n : Nat) (hn : 0 < n) :
    (sphereAdams n).psi 2 (KTheory.toK0 KTheory.natMonoid 1) ≠
      KTheory.toK0 KTheory.natMonoid 1 := by
  intro h
  have h1 := _root_.congrArg KTheory.k0Nat.toFun h
  have h2 : KTheory.k0Nat.toFun (KTheory.toK0 KTheory.natMonoid 1) = 1 := rfl
  have h3 : KTheory.k0Nat.toFun ((sphereAdams n).psi 2 (KTheory.toK0 KTheory.natMonoid 1)) =
      ((2 : Nat) : Int) ^ n * 1 := KTheory.k0Nat.right_inv _
  rw [h2, h3, Int.mul_one, ← Int.natCast_pow] at h1
  have h4 : 2 ^ n = 1 := by exact_mod_cast h1
  have h5 := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.1 hn)
  omega

/-- Concrete action certificate for the trivial Adams operation. -/
noncomputable def trivialActionCertificate {M : Type u} (S : StrictMonoid M)
    (k : Nat) (x : KTheory.K0 S) : ActionCertificate S :=
  actionCertificate (trivial S) k x x (Path.stepChain rfl)

end AdamsOperation

/-! ## Cannibalistic classes -/

/-- The cannibalistic class `ρᵏ` of a vector bundle: the class of the base with
`ψᵏ(U) = ρᵏ · U` for the Thom class `U` of the bundle.

Both the K-theory of the base and that of the Thom space are given by the same group `K0 S`, and
the product between them is part of the data.  That `U` is a Thom class of the recorded bundle is
not part of the record; in `sphereCannibalistic` the operations depend on the rank of the
bundle. -/
structure CannibalisticClass {K B E V M : Type u} (S : StrictMonoid M) where
  /-- The underlying vector bundle. -/
  bundle : VectorBundle.VectorBundleData K B E V
  /-- Adams operations on the relevant K-theory. -/
  adams : AdamsOperation S
  /-- The Adams index k. -/
  k : Nat
  /-- Thom class in K-theory. -/
  thomClass : KTheory.K0 S
  /-- The product of a class of the base with a class of the Thom space. -/
  act : KTheory.K0 S → KTheory.K0 S → KTheory.K0 S
  /-- It is additive in the class of the base. -/
  act_add_left : ∀ x y u, act (KTheory.add x y) u = KTheory.add (act x u) (act y u)
  /-- It is additive in the class of the Thom space. -/
  act_add_right : ∀ x u v, act x (KTheory.add u v) = KTheory.add (act x u) (act x v)
  /-- The resulting cannibalistic class. -/
  cannibalistic : KTheory.K0 S
  /-- psi^k multiplies the Thom class by the cannibalistic class. -/
  psi_thom : adams.psi k thomClass = act cannibalistic thomClass

namespace CannibalisticClass

/-- Path-typed psi^k Thom identity. -/
noncomputable def psi_thom_path {K B E V M : Type u} {S : StrictMonoid M}
    (C : CannibalisticClass (K := K) (B := B) (E := E) (V := V) (S := S)) :
    Path (C.adams.psi C.k C.thomClass) (C.act C.cannibalistic C.thomClass) :=
  Path.stepChain C.psi_thom

/-- Certificate for the cannibalistic-class Thom identity, retaining the
sampled index and K-theory classes alongside path-algebra coherence. -/
structure PsiThomCertificate {K B E V M : Type u} (S : StrictMonoid M)
    (bundle : VectorBundle.VectorBundleData K B E V) where
  /-- The cannibalistic class package being sampled. -/
  classData : CannibalisticClass (K := K) (B := B) (E := E) (V := V) S
  /-- Recorded Adams index. -/
  index : Nat
  /-- Recorded Thom class. -/
  thom : KTheory.K0 S
  /-- Recorded cannibalistic value. -/
  target : KTheory.K0 S
  /-- The class stores the same bundle as the certificate anchor. -/
  bundlePath : Path classData.bundle bundle
  /-- The stored index agrees with the recorded index. -/
  indexPath : Path classData.k index
  /-- The stored Thom class agrees with the recorded Thom class. -/
  thomPath : Path classData.thomClass thom
  /-- The stored target agrees with the recorded cannibalistic value. -/
  targetPath : Path classData.cannibalistic target
  /-- Computational path for `psi^k` applied to the Thom class. -/
  psiPath : Path (classData.adams.psi classData.k classData.thomClass)
    (classData.act classData.cannibalistic classData.thomClass)
  /-- Rewrite coherence for composing the Thom path with a right unit. -/
  psiRightUnit :
    RwEq (Path.trans psiPath
      (Path.refl (classData.act classData.cannibalistic classData.thomClass))) psiPath

/-- Build a Thom certificate from an existing cannibalistic class package. -/
noncomputable def psiThomCertificate {K B E V M : Type u} {S : StrictMonoid M}
    (C : CannibalisticClass (K := K) (B := B) (E := E) (V := V) (S := S)) :
    PsiThomCertificate S C.bundle where
  classData := C
  index := C.k
  thom := C.thomClass
  target := C.cannibalistic
  bundlePath := Path.refl _
  indexPath := Path.refl _
  thomPath := Path.refl _
  targetPath := Path.refl _
  psiPath := C.psi_thom_path
  psiRightUnit := rweq_cmpA_refl_right C.psi_thom_path

/-- Trivial cannibalistic class built from the zero class in place of a Thom class, with the zero
product. -/
noncomputable def trivial {K B E V M : Type u} (S : StrictMonoid M)
    (bundle : VectorBundle.VectorBundleData K B E V) :
    CannibalisticClass (K := K) (B := B) (E := E) (V := V) (S := S) :=
  { bundle := bundle
    adams := AdamsOperation.trivial S
    k := 1
    thomClass := KTheory.zero S
    act := fun _ _ => KTheory.zero S
    act_add_left := fun _ _ _ => (KTheory.add_zero _).symm
    act_add_right := fun _ _ _ => (KTheory.add_zero _).symm
    cannibalistic := KTheory.zero S
    psi_thom := rfl }

/-- The product of integers on `K0` of the natural numbers. -/
noncomputable def intAct (x y : KTheory.K0 KTheory.natMonoid) : KTheory.K0 KTheory.natMonoid :=
  KTheory.k0Nat.invFun (KTheory.k0Nat.toFun x * KTheory.k0Nat.toFun y)

theorem k0Nat_injective {u v : KTheory.K0 KTheory.natMonoid}
    (h : KTheory.k0Nat.toFun u = KTheory.k0Nat.toFun v) : u = v := by
  rw [← KTheory.k0Nat.left_inv u, h, KTheory.k0Nat.left_inv]

/-- For a complex bundle of rank `n` over a point the Thom space is `S²ⁿ`, its reduced K-theory is
`ℤ`, and `ρᵏ = kⁿ`.  Only the rank of the given bundle is used; that its base is a point is not
checked. -/
noncomputable def sphereCannibalistic {K B E V : Type}
    (bundle : VectorBundle.VectorBundleData K B E V) (k : Nat) :
    CannibalisticClass (K := K) (B := B) (E := E) (V := V) (S := KTheory.natMonoid) where
  bundle := bundle
  adams := AdamsOperation.sphereAdams bundle.rank
  k := k
  thomClass := KTheory.toK0 KTheory.natMonoid 1
  act := intAct
  act_add_left := fun x y u => k0Nat_injective (by
    simp only [intAct, KTheory.k0Nat_add, KTheory.k0Nat.right_inv, Int.add_mul])
  act_add_right := fun x u v => k0Nat_injective (by
    simp only [intAct, KTheory.k0Nat_add, KTheory.k0Nat.right_inv, Int.mul_add])
  cannibalistic := KTheory.k0Nat.invFun ((k : Int) ^ bundle.rank)
  psi_thom := k0Nat_injective (by
    simp only [intAct, AdamsOperation.sphereAdams, KTheory.k0Nat.right_inv])

/-- The value of `ρᵏ` in `ℤ`. -/
theorem sphereCannibalistic_value {K B E V : Type}
    (bundle : VectorBundle.VectorBundleData K B E V) (k : Nat) :
    KTheory.k0Nat.toFun (sphereCannibalistic bundle k).cannibalistic = (k : Int) ^ bundle.rank :=
  KTheory.k0Nat.right_inv _

end CannibalisticClass

/-! ## Structural theorems -/

namespace PointedEquiv

/-- Converting to a pointed map keeps the recorded basepoint equality. -/
theorem toPointedMap_map_pt {X Y : Pointed} (e : PointedEquiv X Y) :
    (toPointedMap e).map_pt = e.map_pt.toEq :=
  rfl

/-- The identity pointed equivalence induces the identity function. -/
theorem refl_toPointedMap_toFun (X : Pointed) :
    (toPointedMap (refl X)).toFun = id :=
  rfl

/-- The identity pointed equivalence preserves the basepoint via refl. -/
theorem refl_map_pt (X : Pointed) :
    (refl X).map_pt = Path.refl X.pt :=
  rfl

/-- Composing the pointed-map conversion with identity gives the same function. -/
theorem toPointedMap_refl_toFun_eq (X : Pointed) (x : X.carrier) :
    (toPointedMap (refl X)).toFun x = x :=
  rfl

end PointedEquiv

namespace BottPeriodicityData

/-- The Bott map preserves basepoints by construction. -/
theorem bottMap_map_pt {BU : Pointed} (B : BottPeriodicityData BU) :
    (B.bottMap).map_pt = B.bott_equiv.map_pt.toEq :=
  rfl

/-- The pi2 equivalence function from Bott data agrees with the stored equiv. -/
theorem pi2EquivInt_eq {BU : Pointed} (B : BottPeriodicityData BU) :
    B.pi2EquivInt = B.pi2_equiv_int :=
  rfl

/-- The Bott map function agrees with the underlying equivalence. -/
theorem bottMap_toFun {BU : Pointed} (B : BottPeriodicityData BU) :
    (B.bottMap).toFun = B.bott_equiv.toEquiv.toFun :=
  rfl

end BottPeriodicityData

namespace RealBottPeriodicityData

/-- The real Bott map function agrees with the underlying equivalence. -/
theorem bottMap_toFun {BO : Pointed} (B : RealBottPeriodicityData BO) :
    (B.bottMap).toFun = B.bott_equiv.toEquiv.toFun :=
  rfl

/-- The real Bott map preserves basepoints by construction. -/
theorem bottMap_map_pt {BO : Pointed} (B : RealBottPeriodicityData BO) :
    (B.bottMap).map_pt = B.bott_equiv.map_pt.toEq :=
  rfl

end RealBottPeriodicityData

namespace SphereData

/-- The pointed type of a sphere-like type has the same basepoint. -/
theorem toPointed_pt (S : SphereData) : S.toPointed.pt = S.base :=
  rfl

/-- The carrier of the pointed conversion agrees with the original. -/
theorem toPointed_carrier (S : SphereData) : S.toPointed.carrier = S.carrier :=
  rfl

end SphereData

namespace ClutchingConstruction

/-- The clutching pointed map's function is the clutching map. -/
theorem clutchingPointedMap_toFun {S : SphereData} {BU : Pointed}
    (C : ClutchingConstruction S BU) :
    C.clutchingPointedMap.toFun = C.clutchingMap :=
  rfl

/-- The clutching pointed map preserves basepoints via the stored path. -/
theorem clutchingPointedMap_map_pt {S : SphereData} {BU : Pointed}
    (C : ClutchingConstruction S BU) :
    C.clutchingPointedMap.map_pt = C.clutching_base.toEq :=
  rfl

end ClutchingConstruction

namespace AdamsOperation

/-- The trivial Adams operation acts as identity at every index. -/
theorem trivial_psi_eval {M : Type u} (S : StrictMonoid M) (k : Nat) (x : KTheory.K0 S) :
    (AdamsOperation.trivial S).psi k x = x :=
  rfl

/-- The `psi^1` path of the trivial Adams operation is reflexive. -/
theorem trivial_psi_one_path {M : Type u} (S : StrictMonoid M) (x : KTheory.K0 S) :
    AdamsOperation.psi_one_path (AdamsOperation.trivial S) x = Path.stepChain rfl :=
  rfl

/-- psi^1 applied twice is the identity. -/
theorem psi_one_twice {M : Type u} {S : StrictMonoid M} (A : AdamsOperation S)
    (x : KTheory.K0 S) : A.psi 1 (A.psi 1 x) = x := by
  rw [A.psi_one, A.psi_one]

/-- Path witnessing psi^1 ∘ psi^1 = id. -/
noncomputable def psi_one_twice_path {M : Type u} {S : StrictMonoid M}
    (A : AdamsOperation S) (x : KTheory.K0 S) :
    Path (A.psi 1 (A.psi 1 x)) x :=
  Path.trans
    (Path.stepChain (_root_.congrArg (A.psi 1) (A.psi_one x)))
    (Path.stepChain (A.psi_one x))

/-- The trivial Adams operation's psi_zero is reflexive. -/
theorem trivial_psi_zero {M : Type u} (S : StrictMonoid M) :
    (AdamsOperation.trivial S).psi_zero = rfl :=
  rfl

end AdamsOperation

namespace CannibalisticClass

/-- The trivial cannibalistic class has k=1. -/
theorem trivial_k {K B E V M : Type u} (S : StrictMonoid M)
    (bundle : VectorBundle.VectorBundleData K B E V) :
    (CannibalisticClass.trivial S bundle).k = 1 :=
  rfl

/-- The trivial cannibalistic class has zero Thom class. -/
theorem trivial_thomClass {K B E V M : Type u} (S : StrictMonoid M)
    (bundle : VectorBundle.VectorBundleData K B E V) :
    (CannibalisticClass.trivial S bundle).thomClass = KTheory.zero S :=
  rfl

/-- The trivial cannibalistic class equals the zero class. -/
theorem trivial_cannibalistic {K B E V M : Type u} (S : StrictMonoid M)
    (bundle : VectorBundle.VectorBundleData K B E V) :
    (CannibalisticClass.trivial S bundle).cannibalistic = KTheory.zero S :=
  rfl

/-- Path from psi^k(thom) to the product with the cannibalistic class for trivial data. -/
noncomputable def trivial_psi_thom_path {K B E V M : Type u} (S : StrictMonoid M)
    (bundle : VectorBundle.VectorBundleData K B E V) :
    Path
      ((CannibalisticClass.trivial S bundle).adams.psi
        (CannibalisticClass.trivial S bundle).k
        (CannibalisticClass.trivial S bundle).thomClass)
      ((CannibalisticClass.trivial S bundle).act
        (CannibalisticClass.trivial S bundle).cannibalistic
        (CannibalisticClass.trivial S bundle).thomClass) :=
  (psiThomCertificate (CannibalisticClass.trivial S bundle)).psiPath

/-- Concrete certificate for the trivial cannibalistic class. -/
noncomputable def trivial_psi_thom_certificate {K B E V M : Type u} (S : StrictMonoid M)
    (bundle : VectorBundle.VectorBundleData K B E V) :
    PsiThomCertificate S bundle :=
  psiThomCertificate (CannibalisticClass.trivial S bundle)

end CannibalisticClass

/-! ## Summary -/

end BottPeriodicity
end Homotopy
end Path
end ComputationalPaths
