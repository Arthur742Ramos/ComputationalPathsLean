/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.PointedMapCategory
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Logic.IsEmpty.Defs

/-!
# Smash Product of Pointed Path Spaces

This module formalizes the smash product of pointed types in the
computational paths framework. The smash product X ∧ Y is the quotient
of X × Y that collapses X ∨ Y to a point. It is the tensor product
in the symmetric monoidal category of pointed spaces.

## Key Results

| Definition/Theorem | Description |
|-------------------|-------------|
| `Smash` | Smash product of two pointed types |
| `smash_universal` | The universal property of the smash product |
| `smash_comm_equiv` | Commutativity X ∧ Y ≃ Y ∧ X |
| `smash_assoc_equiv` | Associativity (X ∧ Y) ∧ Z ≃ X ∧ (Y ∧ Z) |
| `smash_universal_unique` | Uniqueness of the universal factorization |
| `smashSphereEquiv` | The two-point space is the unit of the smash product |
| `sphereZero_not_equiv_unit` | The one-point space is not: smashing with it gives a point |
| `smashPower`, `smashPowerOneEquiv` | Smash powers; the first one is `X` |

## References

- HoTT Book, Chapter 6.7
- May, "A Concise Course in Algebraic Topology"
-/

namespace ComputationalPaths
namespace Path
namespace SmashProduct

open PointedMapCategory

universe u

/-! ## Smash Product Definition

The smash product X ∧ Y is the quotient of X × Y obtained by collapsing
the wedge X ∨ Y (the subspace {(x, y₀)} ∪ {(x₀, y)}) to the basepoint.
-/

/-- The relation that collapses the wedge in X × Y. -/
inductive SmashRel (X Y : PtdType.{u}) :
    X.carrier × Y.carrier → X.carrier × Y.carrier → Prop
  | baseL (x : X.carrier) :
      SmashRel X Y (x, Y.pt) (X.pt, Y.pt)
  | baseR (y : Y.carrier) :
      SmashRel X Y (X.pt, y) (X.pt, Y.pt)
  | refl (p : X.carrier × Y.carrier) :
      SmashRel X Y p p

/-- The smash product X ∧ Y as a pointed type. -/
noncomputable def Smash (X Y : PtdType.{u}) : PtdType.{u} where
  carrier := Quot (SmashRel X Y)
  pt := Quot.mk _ (X.pt, Y.pt)

/-- Canonical inclusion X × Y → X ∧ Y. -/
noncomputable def smashMk (X Y : PtdType.{u}) (x : X.carrier) (y : Y.carrier) :
    (Smash X Y).carrier :=
  Quot.mk _ (x, y)

/-- The basepoint of the smash product is the image of the basepoint pair. -/
theorem smash_pt (X Y : PtdType.{u}) :
    (Smash X Y).pt = smashMk X Y X.pt Y.pt := rfl

/-- `Path` witness for the smash-product basepoint. -/
noncomputable def smash_pt_path (X Y : PtdType.{u}) :
    Path (Smash X Y).pt (smashMk X Y X.pt Y.pt) :=
  Path.stepChain (smash_pt X Y)

/-- Left base relation: (x, y₀) ~ (x₀, y₀). -/
theorem smash_baseL (X Y : PtdType.{u}) (x : X.carrier) :
    smashMk X Y x Y.pt = (Smash X Y).pt :=
  Quot.sound (SmashRel.baseL x)

/-- `Path` witness for the left base relation. -/
noncomputable def smash_baseL_path (X Y : PtdType.{u}) (x : X.carrier) :
    Path (smashMk X Y x Y.pt) (Smash X Y).pt :=
  Path.stepChain (smash_baseL X Y x)

/-- Right base relation: (x₀, y) ~ (x₀, y₀). -/
theorem smash_baseR (X Y : PtdType.{u}) (y : Y.carrier) :
    smashMk X Y X.pt y = (Smash X Y).pt :=
  Quot.sound (SmashRel.baseR y)

/-- `Path` witness for the right base relation. -/
noncomputable def smash_baseR_path (X Y : PtdType.{u}) (y : Y.carrier) :
    Path (smashMk X Y X.pt y) (Smash X Y).pt :=
  Path.stepChain (smash_baseR X Y y)

/-- The two wedge branches meet through the common smash basepoint. -/
noncomputable def smash_wedge_path (X Y : PtdType.{u})
    (x : X.carrier) (y : Y.carrier) :
    Path (smashMk X Y x Y.pt) (smashMk X Y X.pt y) :=
  Path.trans
    (smash_baseL_path X Y x)
    (Path.symm (smash_baseR_path X Y y))

/-- The wedge-collapse route is coherently invertible. -/
noncomputable def smash_wedge_path_cancel (X Y : PtdType.{u})
    (x : X.carrier) (y : Y.carrier) :
    RwEq
      (Path.trans (smash_wedge_path X Y x y)
        (Path.symm (smash_wedge_path X Y x y)))
      (Path.refl (smashMk X Y x Y.pt)) :=
  rweq_cmpA_inv_right (smash_wedge_path X Y x y)

/-! ## Universal Property

A pointed map out of X ∧ Y is determined by a bipointed map f : X × Y → Z
that is trivial on the wedge.
-/

/-- A bipointed map: a function X → Y → Z that sends the basepoint to
the basepoint in each argument. -/
structure BiPtdMap (X Y Z : PtdType.{u}) where
  /-- The underlying binary function. -/
  toFun : X.carrier → Y.carrier → Z.carrier
  /-- Fixing basepoint of Y gives basepoint of Z. -/
  map_baseL : ∀ x, toFun x Y.pt = Z.pt
  /-- Fixing basepoint of X gives basepoint of Z. -/
  map_baseR : ∀ y, toFun X.pt y = Z.pt

/-- The universal property: a bipointed map induces a pointed map on the smash product. -/
noncomputable def smash_universal {X Y Z : PtdType.{u}} (f : BiPtdMap X Y Z) :
    PtdMap (Smash X Y) Z where
  toFun := Quot.lift (fun p => f.toFun p.1 p.2) (by
    intro a b r
    cases r with
    | baseL x =>
      show f.toFun x Y.pt = f.toFun X.pt Y.pt
      rw [f.map_baseL x, f.map_baseL X.pt]
    | baseR y =>
      show f.toFun X.pt y = f.toFun X.pt Y.pt
      rw [f.map_baseR y, f.map_baseR Y.pt]
    | refl _ => rfl)
  map_pt := by
    show f.toFun X.pt Y.pt = Z.pt
    exact f.map_baseR Y.pt

/-- The universal map restricted to smashMk agrees with the bipointed map. -/
theorem smash_universal_mk {X Y Z : PtdType.{u}} (f : BiPtdMap X Y Z)
    (x : X.carrier) (y : Y.carrier) :
    (smash_universal f).toFun (smashMk X Y x y) = f.toFun x y := rfl

/-- `Path` witness for the universal map on smash generators. -/
noncomputable def smash_universal_mk_path {X Y Z : PtdType.{u}} (f : BiPtdMap X Y Z)
    (x : X.carrier) (y : Y.carrier) :
    Path ((smash_universal f).toFun (smashMk X Y x y)) (f.toFun x y) :=
  Path.stepChain (smash_universal_mk f x y)

/-- Uniqueness: any pointed map agreeing with f on smashMk equals the universal map. -/
theorem smash_universal_unique {X Y Z : PtdType.{u}} (f : BiPtdMap X Y Z)
    (g : PtdMap (Smash X Y) Z)
    (hg : ∀ x y, g.toFun (smashMk X Y x y) = f.toFun x y) :
    ∀ z : (Smash X Y).carrier, g.toFun z = (smash_universal f).toFun z := by
  intro z
  induction z using Quot.ind with
  | _ p => exact hg p.1 p.2

/-! ## Commutativity: X ∧ Y ≃ Y ∧ X -/

/-- The swap map X ∧ Y → Y ∧ X. -/
noncomputable def smashSwap (X Y : PtdType.{u}) : PtdMap (Smash X Y) (Smash Y X) where
  toFun := Quot.lift (fun p => smashMk Y X p.2 p.1) (by
    intro a b r
    cases r with
    | baseL x =>
      exact smash_baseR Y X x
    | baseR y =>
      exact smash_baseL Y X y
    | refl _ => rfl)
  map_pt := rfl

/-- Swapping twice is the identity (underlying function). -/
theorem smashSwap_smashSwap (X Y : PtdType.{u})
    (z : (Smash X Y).carrier) :
    (smashSwap Y X).toFun ((smashSwap X Y).toFun z) = z := by
  induction z using Quot.ind with
  | _ p => rfl

/-- `Path` witness that swapping twice is the identity. -/
noncomputable def smashSwap_smashSwap_path (X Y : PtdType.{u})
    (z : (Smash X Y).carrier) :
    Path ((smashSwap Y X).toFun ((smashSwap X Y).toFun z)) z :=
  Path.stepChain (smashSwap_smashSwap X Y z)

/-- Commutativity equivalence: X ∧ Y ≃ Y ∧ X. -/
noncomputable def smash_comm_equiv (X Y : PtdType.{u}) :
    SimpleEquiv (Smash X Y).carrier (Smash Y X).carrier where
  toFun := (smashSwap X Y).toFun
  invFun := (smashSwap Y X).toFun
  left_inv := smashSwap_smashSwap X Y
  right_inv := smashSwap_smashSwap Y X

/-- `Path` witness for the left inverse of smash commutativity. -/
noncomputable def smash_comm_equiv_left_inv_path (X Y : PtdType.{u})
    (z : (Smash X Y).carrier) :
    Path ((smash_comm_equiv X Y).invFun ((smash_comm_equiv X Y).toFun z)) z :=
  Path.stepChain ((smash_comm_equiv X Y).left_inv z)

/-- `Path` witness for the right inverse of smash commutativity. -/
noncomputable def smash_comm_equiv_right_inv_path (X Y : PtdType.{u})
    (z : (Smash Y X).carrier) :
    Path ((smash_comm_equiv X Y).toFun ((smash_comm_equiv X Y).invFun z)) z :=
  Path.stepChain ((smash_comm_equiv X Y).right_inv z)

/-! ## Associativity: (X ∧ Y) ∧ Z ≃ X ∧ (Y ∧ Z) -/

/-- Helper map (X ∧ Y) → X ∧ (Y ∧ Z) for fixed z. -/
noncomputable def smashAssocFun (X Y Z : PtdType.{u}) (z : Z.carrier) :
    (Smash X Y).carrier → (Smash X (Smash Y Z)).carrier :=
  Quot.lift
    (fun p : X.carrier × Y.carrier =>
      smashMk X (Smash Y Z) p.1 (smashMk Y Z p.2 z))
    (by
      intro a b r
      cases r with
      | baseL x =>
        have hbase : smashMk Y Z Y.pt z = (Smash Y Z).pt := smash_baseR Y Z z
        calc
          smashMk X (Smash Y Z) x (smashMk Y Z Y.pt z)
              = smashMk X (Smash Y Z) x (Smash Y Z).pt := by simp [hbase]
          _ = (Smash X (Smash Y Z)).pt := smash_baseL X (Smash Y Z) x
          _ = smashMk X (Smash Y Z) X.pt (Smash Y Z).pt := by rfl
          _ = smashMk X (Smash Y Z) X.pt (smashMk Y Z Y.pt z) := by simp [hbase]
      | baseR y =>
        have h1 :
            smashMk X (Smash Y Z) X.pt (smashMk Y Z y z) =
              (Smash X (Smash Y Z)).pt :=
          smash_baseR X (Smash Y Z) (smashMk Y Z y z)
        have h2 :
            smashMk X (Smash Y Z) X.pt (smashMk Y Z Y.pt z) =
              (Smash X (Smash Y Z)).pt :=
          smash_baseR X (Smash Y Z) (smashMk Y Z Y.pt z)
        exact h1.trans h2.symm
      | refl _ => rfl)

/-- Fixed z = z₀ gives the basepoint. -/
theorem smashAssocFun_baseL (X Y Z : PtdType.{u}) (a : (Smash X Y).carrier) :
    smashAssocFun X Y Z Z.pt a = (Smash X (Smash Y Z)).pt := by
  induction a using Quot.ind with
  | _ p =>
      have hbase : smashMk Y Z p.2 Z.pt = (Smash Y Z).pt :=
        smash_baseL Y Z p.2
      calc
        smashMk X (Smash Y Z) p.1 (smashMk Y Z p.2 Z.pt)
            = smashMk X (Smash Y Z) p.1 (Smash Y Z).pt := by simp [hbase]
        _ = (Smash X (Smash Y Z)).pt := smash_baseL X (Smash Y Z) p.1

/-- Fixing the left basepoint gives the basepoint. -/
theorem smashAssocFun_baseR (X Y Z : PtdType.{u}) (z : Z.carrier) :
    smashAssocFun X Y Z z (Smash X Y).pt = (Smash X (Smash Y Z)).pt := by
  exact
    (smash_baseR X (Smash Y Z) (smashMk Y Z Y.pt z))

/-- Bipointed map for associativity. -/
noncomputable def smashAssocBi (X Y Z : PtdType.{u}) :
    BiPtdMap (Smash X Y) Z (Smash X (Smash Y Z)) where
  toFun := fun a z => smashAssocFun X Y Z z a
  map_baseL := fun a => smashAssocFun_baseL X Y Z a
  map_baseR := fun z => smashAssocFun_baseR X Y Z z

/-- The associativity map (X ∧ Y) ∧ Z → X ∧ (Y ∧ Z). -/
noncomputable def smashAssoc (X Y Z : PtdType.{u}) :
    PtdMap (Smash (Smash X Y) Z) (Smash X (Smash Y Z)) :=
  smash_universal (smashAssocBi X Y Z)

/-- Helper map X ∧ (Y ∧ Z) → (X ∧ Y) ∧ Z for fixed x. -/
noncomputable def smashAssocInvFun (X Y Z : PtdType.{u}) (x : X.carrier) :
    (Smash Y Z).carrier → (Smash (Smash X Y) Z).carrier :=
  Quot.lift
    (fun p : Y.carrier × Z.carrier =>
      smashMk (Smash X Y) Z (smashMk X Y x p.1) p.2)
    (by
      intro a b r
      cases r with
      | baseL y =>
        have h1 :
            smashMk (Smash X Y) Z (smashMk X Y x y) Z.pt =
              (Smash (Smash X Y) Z).pt :=
          smash_baseL (Smash X Y) Z (smashMk X Y x y)
        have h2 :
            smashMk (Smash X Y) Z (smashMk X Y x Y.pt) Z.pt =
              (Smash (Smash X Y) Z).pt :=
          smash_baseL (Smash X Y) Z (smashMk X Y x Y.pt)
        exact h1.trans h2.symm
      | baseR z =>
        have hbase : smashMk X Y x Y.pt = (Smash X Y).pt := smash_baseL X Y x
        calc
          smashMk (Smash X Y) Z (smashMk X Y x Y.pt) z
              = smashMk (Smash X Y) Z (Smash X Y).pt z := by simp [hbase]
          _ = (Smash (Smash X Y) Z).pt := smash_baseR (Smash X Y) Z z
          _ = smashMk (Smash X Y) Z (Smash X Y).pt Z.pt := by rfl
          _ = smashMk (Smash X Y) Z (smashMk X Y x Y.pt) Z.pt := by simp [hbase]
      | refl _ => rfl)

/-- Fixed z = z₀ gives the basepoint for the inverse map. -/
theorem smashAssocInvFun_baseL (X Y Z : PtdType.{u}) (x : X.carrier) :
    smashAssocInvFun X Y Z x (Smash Y Z).pt = (Smash (Smash X Y) Z).pt := by
  exact
    (smash_baseL (Smash X Y) Z (smashMk X Y x Y.pt))

/-- Fixing the left basepoint gives the basepoint for the inverse map. -/
theorem smashAssocInvFun_baseR (X Y Z : PtdType.{u}) (yz : (Smash Y Z).carrier) :
    smashAssocInvFun X Y Z X.pt yz = (Smash (Smash X Y) Z).pt := by
  induction yz using Quot.ind with
  | _ p =>
      have hbase : smashMk X Y X.pt p.1 = (Smash X Y).pt := smash_baseR X Y p.1
      calc
        smashMk (Smash X Y) Z (smashMk X Y X.pt p.1) p.2
            = smashMk (Smash X Y) Z (Smash X Y).pt p.2 := by simp [hbase]
        _ = (Smash (Smash X Y) Z).pt := smash_baseR (Smash X Y) Z p.2

/-- Bipointed map for the inverse associativity. -/
noncomputable def smashAssocInvBi (X Y Z : PtdType.{u}) :
    BiPtdMap X (Smash Y Z) (Smash (Smash X Y) Z) where
  toFun := fun x yz => smashAssocInvFun X Y Z x yz
  map_baseL := fun x => smashAssocInvFun_baseL X Y Z x
  map_baseR := fun yz => smashAssocInvFun_baseR X Y Z yz

/-- The inverse associativity map X ∧ (Y ∧ Z) → (X ∧ Y) ∧ Z. -/
noncomputable def smashAssocInv (X Y Z : PtdType.{u}) :
    PtdMap (Smash X (Smash Y Z)) (Smash (Smash X Y) Z) :=
  smash_universal (smashAssocInvBi X Y Z)

/-- Associativity composition (left to right) is the identity. -/
theorem smashAssocInv_smashAssoc (X Y Z : PtdType.{u})
    (w : (Smash (Smash X Y) Z).carrier) :
    (smashAssocInv X Y Z).toFun ((smashAssoc X Y Z).toFun w) = w := by
  induction w using Quot.ind with
  | _ p =>
      cases p with
      | mk a z =>
          induction a using Quot.ind with
          | _ q => rfl

/-- `Path` witness for the left-to-right associativity identity. -/
noncomputable def smashAssocInv_smashAssoc_path (X Y Z : PtdType.{u})
    (w : (Smash (Smash X Y) Z).carrier) :
    Path ((smashAssocInv X Y Z).toFun ((smashAssoc X Y Z).toFun w)) w :=
  Path.stepChain (smashAssocInv_smashAssoc X Y Z w)

/-- Associativity composition (right to left) is the identity. -/
theorem smashAssoc_smashAssocInv (X Y Z : PtdType.{u})
    (w : (Smash X (Smash Y Z)).carrier) :
    (smashAssoc X Y Z).toFun ((smashAssocInv X Y Z).toFun w) = w := by
  induction w using Quot.ind with
  | _ p =>
      cases p with
      | mk x yz =>
          induction yz using Quot.ind with
          | _ q => rfl

/-- `Path` witness for the right-to-left associativity identity. -/
noncomputable def smashAssoc_smashAssocInv_path (X Y Z : PtdType.{u})
    (w : (Smash X (Smash Y Z)).carrier) :
    Path ((smashAssoc X Y Z).toFun ((smashAssocInv X Y Z).toFun w)) w :=
  Path.stepChain (smashAssoc_smashAssocInv X Y Z w)

/-- Associativity equivalence: (X ∧ Y) ∧ Z ≃ X ∧ (Y ∧ Z). -/
noncomputable def smash_assoc_equiv (X Y Z : PtdType.{u}) :
    SimpleEquiv (Smash (Smash X Y) Z).carrier (Smash X (Smash Y Z)).carrier where
  toFun := (smashAssoc X Y Z).toFun
  invFun := (smashAssocInv X Y Z).toFun
  left_inv := smashAssocInv_smashAssoc X Y Z
  right_inv := smashAssoc_smashAssocInv X Y Z

/-- `Path` witness for the left inverse of smash associativity. -/
noncomputable def smash_assoc_equiv_left_inv_path (X Y Z : PtdType.{u})
    (w : (Smash (Smash X Y) Z).carrier) :
    Path ((smash_assoc_equiv X Y Z).invFun ((smash_assoc_equiv X Y Z).toFun w)) w :=
  Path.stepChain ((smash_assoc_equiv X Y Z).left_inv w)

/-- `Path` witness for the right inverse of smash associativity. -/
noncomputable def smash_assoc_equiv_right_inv_path (X Y Z : PtdType.{u})
    (w : (Smash X (Smash Y Z)).carrier) :
    Path ((smash_assoc_equiv X Y Z).toFun ((smash_assoc_equiv X Y Z).invFun w)) w :=
  Path.stepChain ((smash_assoc_equiv X Y Z).right_inv w)

/-! ## Wedge Inclusion

The wedge X ∨ Y embeds into X × Y and its image is collapsed in the smash product.
-/

/-- Left inclusion of X into the smash product: x ↦ (x, y₀) ~ *. -/
theorem smash_left_trivial (X Y : PtdType.{u}) (x : X.carrier) :
    smashMk X Y x Y.pt = (Smash X Y).pt :=
  smash_baseL X Y x

/-- `Path` witness for the trivial left inclusion into the smash product. -/
noncomputable def smash_left_trivial_path (X Y : PtdType.{u}) (x : X.carrier) :
    Path (smashMk X Y x Y.pt) (Smash X Y).pt :=
  Path.stepChain (smash_left_trivial X Y x)

/-- Right inclusion of Y into the smash product: y ↦ (x₀, y) ~ *. -/
theorem smash_right_trivial (X Y : PtdType.{u}) (y : Y.carrier) :
    smashMk X Y X.pt y = (Smash X Y).pt :=
  smash_baseR X Y y

/-- `Path` witness for the trivial right inclusion into the smash product. -/
noncomputable def smash_right_trivial_path (X Y : PtdType.{u}) (y : Y.carrier) :
    Path (smashMk X Y X.pt y) (Smash X Y).pt :=
  Path.stepChain (smash_right_trivial X Y y)

/-! ## Smash Product as a Universal Construction -/

/-- The smash product is characterized by the universal property:
maps out of X ∧ Y correspond to bipointed maps out of X × Y.
The universal map is the one given by `smash_universal`.
The uniqueness is given by `smash_universal_unique`. -/
theorem smash_universal_prop {X Y Z : PtdType.{u}} (f : BiPtdMap X Y Z) :
    ∃ (h : PtdMap (Smash X Y) Z),
      ∀ x y, h.toFun (smashMk X Y x y) = f.toFun x y :=
  ⟨smash_universal f, fun x y => smash_universal_mk f x y⟩

/-- The bipointed map that swaps arguments. -/
noncomputable def BiPtdMap.swap {X Y Z : PtdType.{u}} (f : BiPtdMap X Y Z) :
    BiPtdMap Y X Z where
  toFun := fun y x => f.toFun x y
  map_baseL := fun y => f.map_baseR y
  map_baseR := fun x => f.map_baseL x

/-- Swapping the bipointed map corresponds to precomposing with the swap on smash. -/
theorem smash_universal_swap {X Y Z : PtdType.{u}} (f : BiPtdMap X Y Z)
    (x : X.carrier) (y : Y.carrier) :
    (smash_universal f.swap).toFun (smashMk Y X y x) = f.toFun x y := rfl

/-- `Path` witness for the swapped universal map on smash generators. -/
noncomputable def smash_universal_swap_path {X Y Z : PtdType.{u}} (f : BiPtdMap X Y Z)
    (x : X.carrier) (y : Y.carrier) :
    Path ((smash_universal f.swap).toFun (smashMk Y X y x)) (f.toFun x y) :=
  Path.stepChain (smash_universal_swap f x y)

/-! ## The unit of the smash product -/

/-- The pointed unit type. -/
noncomputable def unitPtd : PtdType.{u} :=
  { carrier := ULift Unit, pt := ⟨()⟩ }

/-- The pointed zero-sphere: two points, one of them the basepoint.  This is the
unit for the smash product. -/
noncomputable def sphereZero : PtdType.{u} :=
  { carrier := ULift Bool, pt := ⟨false⟩ }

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

/-- The biased map `X × S⁰ → X` that keeps `x` over the second point of `S⁰` and
sends everything else to the basepoint. -/
noncomputable def smashSphereMap (X : PtdType.{u}) :
    BiPtdMap X sphereZero X where
  toFun := fun x b => if b.down then x else X.pt
  map_baseL := fun _ => rfl
  map_baseR := fun b => by cases b.down <;> rfl

/-- Smashing with the zero-sphere changes nothing. -/
noncomputable def smashSphereEquiv (X : PtdType.{u}) :
    PtdEquiv (Smash X sphereZero) X where
  toMap := smash_universal (smashSphereMap X)
  invMap :=
    { toFun := fun x => smashMk X sphereZero x ⟨true⟩
      map_pt := smash_baseR X sphereZero ⟨true⟩ }
  left_inv := Path.stepChain (by
    apply PtdMap.ext
    funext z
    induction z using Quot.ind with
    | _ q =>
      obtain ⟨x, ⟨b⟩⟩ := q
      cases b with
      | true => rfl
      | false =>
          exact (smash_baseR X sphereZero ⟨true⟩).trans
            (smash_baseL X sphereZero x).symm)
  right_inv := Path.stepChain (by
    apply PtdMap.ext
    funext x
    rfl)

/-- Smashing with a one-point space gives a one-point space, so the one-point space
can't serve as the zeroth smash power. -/
theorem smash_unitPtd_eq_pt (X : PtdType.{u})
    (z : (Smash X unitPtd).carrier) :
    z = (Smash X unitPtd).pt := by
  induction z using Quot.ind with
  | _ q =>
    obtain ⟨x, ⟨⟨⟩⟩⟩ := q
    exact smash_baseL X unitPtd x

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

/-! ## Smash powers -/

/-- The smash power `X^{∧ n}`.  The zeroth power is the two-point space. -/
noncomputable def smashPower : Nat → PtdType.{u} → PtdType.{u}
  | 0, _ => sphereZero
  | n + 1, X => Smash X (smashPower n X)

/-- The first smash power of `X` is `X`. -/
noncomputable def smashPowerOneEquiv (X : PtdType.{u}) : PtdEquiv (smashPower 1 X) X :=
  smashSphereEquiv X

end SmashProduct
end Path
end ComputationalPaths
