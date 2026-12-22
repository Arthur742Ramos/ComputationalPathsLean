/-
# Stable Splitting and Snaith Splitting

This module records data for stable splittings of pointed spaces and the
Snaith splitting pattern using smash powers and indexed wedges.

## Key Results

- `unitPtd`, `suspPtd`, `iteratedSuspensionPtd`
- `smashPower`, `symmetricSmash`
- `IndexedWedge`, `indexedWedgeIn`
- `PtdEquiv`, `StableSplittingData`, `SnaithSplitting`
- `smashSphereEquiv`: the zero-sphere is the unit for the smash product
- `snaithSummandZeroEquiv`: the first Snaith summand of `X` is `X`
- `iteratedSuspensionPtd_add`: suspension levels add

## References

- Snaith, "A stable decomposition of Omega Sigma X"
- HoTT Book, Chapter 8
-/

import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Homotopy.SuspensionLoop
import ComputationalPaths.Path.Homotopy.PointedMapCategory
import ComputationalPaths.Path.Homotopy.SmashProduct
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Logic.IsEmpty.Defs

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace StableSplitting

open PointedMapCategory

universe u v

/-! ## Basic pointed constructions -/

/-- The pointed unit type. -/
noncomputable def unitPtd : PtdType.{u} :=
  { carrier := ULift Unit, pt := ⟨()⟩ }

/-- Suspension of a pointed type as a pointed type. -/
noncomputable def suspPtd (X : PtdType.{u}) : PtdType.{u} where
  carrier := SuspensionLoop.Suspension X.carrier
  pt := SuspensionLoop.Suspension.north (X := X.carrier)

/-- Iterated suspension of a pointed type. -/
noncomputable def iteratedSuspensionPtd : Nat → PtdType.{u} → PtdType.{u}
  | 0, X => X
  | n + 1, X => suspPtd (iteratedSuspensionPtd n X)

/-! ## Smash powers -/

/-- The pointed zero-sphere: two points, one of them the basepoint.  This is the
unit for the smash product. -/
noncomputable def sphereZero : PtdType.{u} :=
  { carrier := ULift Bool, pt := ⟨false⟩ }

/-- Smash power X^{∧ n}.  The zeroth power is the zero-sphere. -/
noncomputable def smashPower : Nat → PtdType.{u} → PtdType.{u}
  | 0, _ => sphereZero
  | n + 1, X => SmashProduct.Smash X (smashPower n X)

/-- Formal symmetric smash power (symmetric quotient to be added later). -/
noncomputable def symmetricSmash (n : Nat) (X : PtdType.{u}) : PtdType.{u} :=
  smashPower n X

/-! ## Indexed wedges -/

/-- Relation identifying basepoints across a family of pointed types. -/
inductive IndexedWedgeRel {ι : Type u} (X : ι → PtdType.{v}) :
    (Sigma fun i => (X i).carrier) → (Sigma fun i => (X i).carrier) → Prop
  | base (i j : ι) :
      IndexedWedgeRel (X := X) ⟨i, (X i).pt⟩ ⟨j, (X j).pt⟩
  | refl (x) : IndexedWedgeRel (X := X) x x

/-- Wedge (coproduct) over an index type, identifying basepoints. -/
noncomputable def IndexedWedge {ι : Type u} [Inhabited ι] (X : ι → PtdType.{v}) :
    PtdType.{max u v} where
  carrier := Quot (IndexedWedgeRel X)
  pt := Quot.mk _ ⟨default, (X default).pt⟩

/-- Inclusion of a summand into the indexed wedge (same-universe version). -/
noncomputable def indexedWedgeIn {ι : Type u} [Inhabited ι] (X : ι → PtdType.{u}) (i : ι) :
    PtdMap (X i) (IndexedWedge X) where
  toFun := fun x => Quot.mk _ ⟨i, x⟩
  map_pt := by
    apply Quot.sound
    exact IndexedWedgeRel.base (X := X) i default

/-! ## Pointed equivalences -/

/-- Equivalence of pointed types via pointed maps. -/
structure PtdEquiv (X Y : PtdType.{u}) where
  /-- Forward pointed map. -/
  toMap : PtdMap X Y
  /-- Inverse pointed map. -/
  invMap : PtdMap Y X
  /-- Left inverse law. -/
  left_inv : Path (PtdMap.comp invMap toMap) (PtdMap.id X)
  /-- Right inverse law. -/
  right_inv : Path (PtdMap.comp toMap invMap) (PtdMap.id Y)

/-- Identity pointed equivalence. -/
noncomputable def PtdEquiv.refl (X : PtdType.{u}) : PtdEquiv X X where
  toMap := PtdMap.id X
  invMap := PtdMap.id X
  left_inv := Path.stepChain (PtdMap.id_comp (PtdMap.id X))
  right_inv := Path.stepChain (PtdMap.comp_id (PtdMap.id X))

/-! ## Stable splitting data -/

/-- A stable splitting of X into Y after `level` suspensions. -/
structure StableSplittingData (X Y : PtdType.{u}) where
  /-- The suspension level where the splitting is defined. -/
  level : Nat
  /-- The pointed equivalence at that level. -/
  equiv : PtdEquiv (iteratedSuspensionPtd level X) Y

/-- Trivial stable splitting at level 0. -/
noncomputable def stableSplittingData_refl (X : PtdType.{u}) : StableSplittingData X X where
  level := 0
  equiv := PtdEquiv.refl X

/-! ## Snaith splitting data -/

/-- Loop-suspension of a pointed type. -/
noncomputable def loopSigmaPtd (X : PtdType.{u}) : PtdType.{u} :=
  loopPtd (suspPtd X)

/-- Summand in the Snaith splitting: the symmetric smash power. -/
noncomputable def snaithSummand (X : PtdType.{u}) : Nat → PtdType.{u} :=
  fun n => symmetricSmash (Nat.succ n) X

/-- Wedge of Snaith summands. -/
noncomputable def snaithWedge (X : PtdType.{u}) : PtdType.{u} :=
  IndexedWedge (snaithSummand X)

/-- Snaith splitting data for a pointed type. -/
structure SnaithSplitting (X : PtdType.{u}) where
  /-- The suspension level where the splitting is defined. -/
  level : Nat
  /-- The pointed equivalence capturing the splitting. -/
  equiv : PtdEquiv (iteratedSuspensionPtd level (loopSigmaPtd X)) (snaithWedge X)

/-! ## The unit of the smash product -/

/-- The biased map `X × S⁰ → X` that keeps `x` over the second point of `S⁰` and
sends everything else to the basepoint. -/
noncomputable def smashSphereMap (X : PtdType.{u}) :
    SmashProduct.BiPtdMap X sphereZero X where
  toFun := fun x b => if b.down then x else X.pt
  map_baseL := fun _ => rfl
  map_baseR := fun b => by cases b.down <;> rfl

/-- Smashing with the zero-sphere changes nothing. -/
noncomputable def smashSphereEquiv (X : PtdType.{u}) :
    PtdEquiv (SmashProduct.Smash X sphereZero) X where
  toMap := SmashProduct.smash_universal (smashSphereMap X)
  invMap :=
    { toFun := fun x => SmashProduct.smashMk X sphereZero x ⟨true⟩
      map_pt := SmashProduct.smash_baseR X sphereZero ⟨true⟩ }
  left_inv := Path.stepChain (by
    apply PtdMap.ext
    funext z
    induction z using Quot.ind with
    | _ q =>
      obtain ⟨x, ⟨b⟩⟩ := q
      cases b with
      | true => rfl
      | false =>
          exact (SmashProduct.smash_baseR X sphereZero ⟨true⟩).trans
            (SmashProduct.smash_baseL X sphereZero x).symm)
  right_inv := Path.stepChain (by
    apply PtdMap.ext
    funext x
    rfl)

/-- The first smash power of `X` is `X`, and so is the first Snaith summand. -/
noncomputable def snaithSummandZeroEquiv (X : PtdType.{u}) :
    PtdEquiv (snaithSummand X 0) X :=
  smashSphereEquiv X

/-- Smashing with a one-point space gives a one-point space, so the one-point space
can't serve as the zeroth smash power. -/
theorem smash_unitPtd_eq_pt (X : PtdType.{u})
    (z : (SmashProduct.Smash X unitPtd).carrier) :
    z = (SmashProduct.Smash X unitPtd).pt := by
  induction z using Quot.ind with
  | _ q =>
    obtain ⟨x, ⟨⟨⟩⟩⟩ := q
    exact SmashProduct.smash_baseL X unitPtd x

/-- The zero-sphere has two points, and no pointed equivalence makes them one. -/
theorem sphereZero_not_equiv_unit : IsEmpty (PtdEquiv sphereZero.{u} unitPtd.{u}) := by
  constructor
  intro e
  have h : ∀ b : ULift.{u} Bool, e.invMap.toFun (e.toMap.toFun b) = b := fun b =>
    congrFun (_root_.congrArg PtdMap.toFun e.left_inv.toEq) b
  have h1 : e.toMap.toFun ⟨true⟩ = e.toMap.toFun ⟨false⟩ :=
    (fun ⟨()⟩ ⟨()⟩ => rfl : ∀ x y : ULift.{u} Unit, x = y) _ _
  have h2 : (⟨true⟩ : ULift.{u} Bool) = ⟨false⟩ :=
    (h ⟨true⟩).symm.trans ((_root_.congrArg e.invMap.toFun h1).trans (h ⟨false⟩))
  exact Bool.noConfusion (_root_.congrArg ULift.down h2)

/-! ## Adding suspension levels -/

/-- Suspending `n` times and then `m` times is suspending `m + n` times. -/
theorem iteratedSuspensionPtd_add (m n : Nat) (X : PtdType.{u}) :
    iteratedSuspensionPtd (m + n) X =
      iteratedSuspensionPtd m (iteratedSuspensionPtd n X) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
      rw [Nat.succ_add]
      exact _root_.congrArg suspPtd ih

/-- `iteratedSuspensionPtd_add` for the level of a stable splitting: suspending the
source `m` more times suspends the splitting level. -/
noncomputable def stableSplitting_level_path {X Y : PtdType.{u}}
    (d : StableSplittingData X Y) (m : Nat) :
    Path (iteratedSuspensionPtd (m + d.level) X)
      (iteratedSuspensionPtd m (iteratedSuspensionPtd d.level X)) :=
  Path.stepChain (iteratedSuspensionPtd_add m d.level X)

/-! ## Summary -/

-- We packaged stable splitting data, smash powers, indexed wedges, and a
-- Snaith-style splitting interface for pointed spaces, and proved that the
-- zero-sphere is the unit for the smash product.

end StableSplitting
end Homotopy
end Path
end ComputationalPaths
