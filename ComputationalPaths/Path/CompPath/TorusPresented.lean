/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.PresentedFundamentalGroup
import ComputationalPaths.Path.Rewrite.SimpleEquiv

/-!
# The presented computational fundamental group of the torus

The torus is presented by one point, two generating loops `a` and `b`, and one
relator `a ⬝ b ~ b ⬝ a`.  Loops are raw expressions in the two generators, and
homotopy is generated from the relator and the groupoid laws.  Nothing in the
definition mentions integers.

## Main results

- `piOneEquivIntProd`: the fundamental group is `Int × Int`.
- `piOneGroupEquivIntProd`: the equivalence preserves products and inverses.
- `homotopy_iff_winding`: the relator and the groupoid laws identify two loops
  exactly when both winding numbers agree.
- `loopA_ne_loopB`, `loopA_ne_id`, `loopB_ne_id`: the generators are different
  and nontrivial.

This is the presented counterpart of `torusPiOneEquivIntProd` in
`TorusStep.lean`, whose relation is defined as equality of winding numbers.
Neither result is about the genuine quotient `PathRwQuot Torus`, which is
contractible.

## References

- Hatcher, *Algebraic Topology*, Section 1.2
-/

namespace ComputationalPaths
namespace Path
namespace CompPath
namespace TorusPresented

open Presented

/-- The two generating loops. -/
inductive Generator : Type where
  | a
  | b
  deriving DecidableEq

/-- One point and two generating loops. -/
def graph : Presented.Graph where
  Point := Unit
  Edge := fun _ _ => Generator

/-- The first generating loop as a raw path. -/
def rawA : Presented.RawPath graph () () := Presented.RawPath.edge Generator.a

/-- The second generating loop as a raw path. -/
def rawB : Presented.RawPath graph () () := Presented.RawPath.edge Generator.b

/-- The only relator: the two generating loops commute. -/
inductive Relator :
    {x y : graph.Point} →
    Presented.RawPath graph x y → Presented.RawPath graph x y → Prop where
  | commute :
      Relator (Presented.RawPath.trans rawA rawB) (Presented.RawPath.trans rawB rawA)

/-- The torus path presentation. -/
def presentation : Presented.Presentation graph where
  Relator := Relator

/-- Fundamental group of the presented torus. -/
abbrev PiOne : Type := Presented.PiOne presentation ()

/-- The class of the first generating loop. -/
noncomputable def loopA : PiOne := Presented.PiOne.ofRaw rawA

/-- The class of the second generating loop. -/
noncomputable def loopB : PiOne := Presented.PiOne.ofRaw rawB

/-! ## Encoding by the two winding numbers -/

/-- Signed number of occurrences of the first generator. -/
def windingA : {x y : graph.Point} → Presented.RawPath graph x y → Int
  | _, _, .refl _ => 0
  | _, _, .edge Generator.a => 1
  | _, _, .edge Generator.b => 0
  | _, _, .symm p => -(windingA p)
  | _, _, .trans p q => windingA p + windingA q

/-- Signed number of occurrences of the second generator. -/
def windingB : {x y : graph.Point} → Presented.RawPath graph x y → Int
  | _, _, .refl _ => 0
  | _, _, .edge Generator.a => 0
  | _, _, .edge Generator.b => 1
  | _, _, .symm p => -(windingB p)
  | _, _, .trans p q => windingB p + windingB q

/-- Homotopies preserve the first winding number. -/
theorem homotopy_windingA {x y : graph.Point} {p q : Presented.RawPath graph x y}
    (h : Presented.Homotopy presentation p q) : windingA p = windingA q := by
  induction h with
  | relator h => cases h; rfl
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | inv_congr _ ih => exact _root_.congrArg (fun z : Int => -z) ih
  | comp_congr _ _ ih₁ ih₂ => simp only [windingA, ih₁, ih₂]
  | refl_trans _ => exact Int.zero_add _
  | trans_refl _ => exact Int.add_zero _
  | trans_assoc _ _ _ => exact Int.add_assoc _ _ _
  | symm_trans _ => exact Int.add_left_neg _
  | trans_symm _ => exact Int.add_right_neg _
  | symm_symm _ => exact Int.neg_neg _
  | symm_refl _ => rfl
  | symm_comp _ _ =>
      simp only [windingA, Int.neg_add]
      rw [Int.add_comm]

/-- Homotopies preserve the second winding number. -/
theorem homotopy_windingB {x y : graph.Point} {p q : Presented.RawPath graph x y}
    (h : Presented.Homotopy presentation p q) : windingB p = windingB q := by
  induction h with
  | relator h => cases h; rfl
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | inv_congr _ ih => exact _root_.congrArg (fun z : Int => -z) ih
  | comp_congr _ _ ih₁ ih₂ => simp only [windingB, ih₁, ih₂]
  | refl_trans _ => exact Int.zero_add _
  | trans_refl _ => exact Int.add_zero _
  | trans_assoc _ _ _ => exact Int.add_assoc _ _ _
  | symm_trans _ => exact Int.add_left_neg _
  | trans_symm _ => exact Int.add_right_neg _
  | symm_symm _ => exact Int.neg_neg _
  | symm_refl _ => rfl
  | symm_comp _ _ =>
      simp only [windingB, Int.neg_add]
      rw [Int.add_comm]

/-- The pair of winding numbers of a loop class. -/
noncomputable def encode : PiOne → Int × Int :=
  Quot.lift (fun p => (windingA p, windingB p))
    (fun _ _ h => Prod.ext (homotopy_windingA h) (homotopy_windingB h))

theorem encode_mul (x y : PiOne) :
    encode (Presented.PiOne.mul x y) =
      ((encode x).1 + (encode y).1, (encode x).2 + (encode y).2) := by
  induction x using Quot.ind with
  | _ p =>
      induction y using Quot.ind with
      | _ q => rfl

theorem encode_inv (x : PiOne) :
    encode (Presented.PiOne.inv x) = (-(encode x).1, -(encode x).2) := by
  induction x using Quot.ind with
  | _ p => rfl

/-! ## Decoding by powers of the generators -/

/-- The relator makes the two generating classes commute. -/
theorem loopA_mul_loopB :
    Presented.PiOne.mul loopA loopB = Presented.PiOne.mul loopB loopA :=
  Quot.sound (Presented.Homotopy.relator Relator.commute)

/-- The loop class `aᵐ ⬝ bⁿ`. -/
noncomputable def decode (z : Int × Int) : PiOne :=
  letI := Presented.PiOne.group presentation ()
  loopA ^ z.1 * loopB ^ z.2

private theorem encode_zpow_loopA (z : Int) :
    letI := Presented.PiOne.group presentation ()
    encode (loopA ^ z : PiOne) = (z, 0) := by
  let _ := Presented.PiOne.group presentation ()
  change encode (loopA ^ z : PiOne) = (z, 0)
  induction z with
  | zero => rw [zpow_zero]; rfl
  | succ n ih =>
      rw [zpow_add_one]
      refine (encode_mul _ _).trans ?_
      rw [ih]; rfl
  | pred n ih =>
      rw [zpow_sub_one]
      refine (encode_mul _ _).trans ?_
      rw [ih]; rfl

private theorem encode_zpow_loopB (z : Int) :
    letI := Presented.PiOne.group presentation ()
    encode (loopB ^ z : PiOne) = (0, z) := by
  let _ := Presented.PiOne.group presentation ()
  change encode (loopB ^ z : PiOne) = (0, z)
  induction z with
  | zero => rw [zpow_zero]; rfl
  | succ n ih =>
      rw [zpow_add_one]
      refine (encode_mul _ _).trans ?_
      rw [ih]; rfl
  | pred n ih =>
      rw [zpow_sub_one]
      refine (encode_mul _ _).trans ?_
      rw [ih]; rfl

theorem encode_decode (z : Int × Int) : encode (decode z) = z := by
  let _ := Presented.PiOne.group presentation ()
  refine (encode_mul _ _).trans ?_
  rw [encode_zpow_loopA, encode_zpow_loopB]
  simp

/-- **Normal form**: every raw loop is homotopic to `aᵐ ⬝ bⁿ`, where `m` and
`n` are its winding numbers. -/
theorem ofRaw_eq_decode {x y : graph.Point} (p : Presented.RawPath graph x y) :
    (Presented.PiOne.ofRaw (P := presentation) (a := ()) p : PiOne) =
      decode (windingA p, windingB p) := by
  let _ := Presented.PiOne.group presentation ()
  have hcomm : Commute (loopA : PiOne) loopB := loopA_mul_loopB
  change _ = (loopA ^ windingA p * loopB ^ windingB p : PiOne)
  induction p with
  | refl _ =>
      change (1 : PiOne) = _
      simp [windingA, windingB]
  | edge e =>
      cases e with
      | a =>
          change loopA = _
          simp [windingA, windingB]
      | b =>
          change loopB = _
          simp [windingA, windingB]
  | symm p ih =>
      refine (_root_.congrArg Presented.PiOne.inv ih).trans ?_
      change (loopA ^ windingA p * loopB ^ windingB p : PiOne)⁻¹ =
        loopA ^ (-(windingA p)) * loopB ^ (-(windingB p))
      rw [mul_inv_rev, zpow_neg, zpow_neg]
      exact ((hcomm.zpow_zpow (windingA p) (windingB p)).inv_inv).eq.symm
  | trans p q ihp ihq =>
      refine (congrArg₂ Presented.PiOne.mul ihp ihq).trans ?_
      change (loopA ^ windingA p * loopB ^ windingB p : PiOne) *
          (loopA ^ windingA q * loopB ^ windingB q) =
        loopA ^ (windingA p + windingA q) * loopB ^ (windingB p + windingB q)
      rw [zpow_add, zpow_add]
      exact (hcomm.zpow_zpow (windingA q) (windingB p)).symm.mul_mul_mul_comm _ _

theorem decode_encode (x : PiOne) : decode (encode x) = x := by
  induction x using Quot.ind with
  | _ p => exact (ofRaw_eq_decode p).symm

/-- Two raw loops are related by the relator and the groupoid laws exactly when
they have the same two winding numbers. -/
theorem homotopy_iff_winding (p q : Presented.RawPath graph () ()) :
    Presented.Homotopy presentation p q ↔
      windingA p = windingA q ∧ windingB p = windingB q := by
  refine ⟨fun h => ⟨homotopy_windingA h, homotopy_windingB h⟩, fun h => ?_⟩
  have hclass : (Presented.PiOne.ofRaw p : PiOne) = Presented.PiOne.ofRaw q := by
    exact (ofRaw_eq_decode p).trans
      ((_root_.congrArg decode (Prod.ext h.1 h.2)).trans (ofRaw_eq_decode q).symm)
  exact Quotient.exact (s := Presented.homotopySetoid presentation () ()) hclass

/-! ## The equivalence -/

/-- **The fundamental group of the presented torus is `Int × Int`.** -/
noncomputable def piOneEquivIntProd : SimpleEquiv PiOne (Int × Int) where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode

/-- The equivalence is one of groups. -/
noncomputable def piOneGroupEquivIntProd :
    Presented.GroupEquiv PiOne (Int × Int)
      Presented.PiOne.mul Presented.PiOne.id Presented.PiOne.inv
      (fun x y => (x.1 + y.1, x.2 + y.2)) (0, 0) (fun x => (-x.1, -x.2)) where
  equiv := piOneEquivIntProd
  map_mul := encode_mul
  map_one := rfl
  map_inv := encode_inv

/-- The first generating loop is nontrivial. -/
theorem loopA_ne_id : loopA ≠ Presented.PiOne.id := by
  intro h
  exact absurd (_root_.congrArg encode h) (by decide)

/-- The second generating loop is nontrivial. -/
theorem loopB_ne_id : loopB ≠ Presented.PiOne.id := by
  intro h
  exact absurd (_root_.congrArg encode h) (by decide)

/-- The two generating loops are different. -/
theorem loopA_ne_loopB : loopA ≠ loopB := by
  intro h
  exact absurd (_root_.congrArg encode h) (by decide)

/-- Path from the encoding of a normal form back to its exponents. -/
noncomputable def encodeDecodePath (z : Int × Int) :
    Path (encode (decode z)) z :=
  Path.stepChain (encode_decode z)

end TorusPresented
end CompPath
end Path
end ComputationalPaths
