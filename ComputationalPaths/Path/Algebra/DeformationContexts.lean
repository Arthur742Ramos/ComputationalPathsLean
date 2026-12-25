/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.DualNumber
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Deformation Contexts

This module formalizes small extensions, a formal moduli problem with its tangent
space and obstruction, and the Maurer-Cartan equation in the computational paths
framework. The coherence conditions use Path witnesses.

## Mathematical Background

Deformation theory studies infinitesimal neighborhoods of points in moduli spaces:

1. **Small extensions**: surjections of Artinian rings whose kernel is annihilated by
   the maximal ideal
2. **Formal moduli problems**: functors on Artinian rings
3. **Tangent spaces**: the values on the dual numbers
4. **Obstruction theory**: which elements lift along a small extension
5. **Maurer-Cartan elements**: the deformations of a differential

The moduli problem used here is that of the elements with square zero.

## Key Results

| Definition/Theorem | Description |
|-------------------|-------------|
| `Jet` | The ring `k[x]/x³` |
| `SmallExtension` | Small extension data |
| `jetExtension` | `k[x]/x³` is a small extension of the dual numbers |
| `componentwise_not_small` | The componentwise product gives none |
| `SquareZero` | The moduli problem of elements with square zero |
| `tangentEquiv` | Its tangent space |
| `lift_iff` | A tangent vector lifts exactly if its obstruction is zero |
| `DGRing.twist_twist` | The square of a twisted differential |
| `DGRing.twist_square_zero` | It is zero for Maurer-Cartan elements |

## References

- Lurie, "Derived Algebraic Geometry X: Formal Moduli Problems"
- Pridham, "Unifying derived deformation theories"
- Hinich, "DG coalgebras as formal stacks"
- Manetti, "Deformation theory via differential graded Lie algebras"
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace DeformationContexts

universe u v w

/-! ## The ring of 2-jets -/

/-- The ring `k[x]/x³`: the coefficients of a polynomial of degree at most 2. -/
@[ext] structure Jet (k : Type u) where
  /-- The constant coefficient. -/
  c₀ : k
  /-- The coefficient of `x`. -/
  c₁ : k
  /-- The coefficient of `x²`. -/
  c₂ : k

namespace Jet

variable {k : Type u} [CommRing k]

instance : Add (Jet k) := ⟨fun x y => ⟨x.c₀ + y.c₀, x.c₁ + y.c₁, x.c₂ + y.c₂⟩⟩
instance : Zero (Jet k) := ⟨⟨0, 0, 0⟩⟩
instance : One (Jet k) := ⟨⟨1, 0, 0⟩⟩
instance : Neg (Jet k) := ⟨fun x => ⟨-x.c₀, -x.c₁, -x.c₂⟩⟩

/-- Multiplication of polynomials without the terms of degree at least 3. -/
instance : Mul (Jet k) :=
  ⟨fun x y => ⟨x.c₀ * y.c₀, x.c₀ * y.c₁ + x.c₁ * y.c₀,
    x.c₀ * y.c₂ + x.c₁ * y.c₁ + x.c₂ * y.c₀⟩⟩

@[simp] theorem add_c₀ (x y : Jet k) : (x + y).c₀ = x.c₀ + y.c₀ := rfl
@[simp] theorem add_c₁ (x y : Jet k) : (x + y).c₁ = x.c₁ + y.c₁ := rfl
@[simp] theorem add_c₂ (x y : Jet k) : (x + y).c₂ = x.c₂ + y.c₂ := rfl
@[simp] theorem zero_c₀ : (0 : Jet k).c₀ = 0 := rfl
@[simp] theorem zero_c₁ : (0 : Jet k).c₁ = 0 := rfl
@[simp] theorem zero_c₂ : (0 : Jet k).c₂ = 0 := rfl
@[simp] theorem one_c₀ : (1 : Jet k).c₀ = 1 := rfl
@[simp] theorem one_c₁ : (1 : Jet k).c₁ = 0 := rfl
@[simp] theorem one_c₂ : (1 : Jet k).c₂ = 0 := rfl
@[simp] theorem neg_c₀ (x : Jet k) : (-x).c₀ = -x.c₀ := rfl
@[simp] theorem neg_c₁ (x : Jet k) : (-x).c₁ = -x.c₁ := rfl
@[simp] theorem neg_c₂ (x : Jet k) : (-x).c₂ = -x.c₂ := rfl
@[simp] theorem mul_c₀ (x y : Jet k) : (x * y).c₀ = x.c₀ * y.c₀ := rfl
@[simp] theorem mul_c₁ (x y : Jet k) : (x * y).c₁ = x.c₀ * y.c₁ + x.c₁ * y.c₀ := rfl
@[simp] theorem mul_c₂ (x y : Jet k) :
    (x * y).c₂ = x.c₀ * y.c₂ + x.c₁ * y.c₁ + x.c₂ * y.c₀ := rfl

instance : CommRing (Jet k) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  neg_add_cancel x := by ext <;> simp
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  mul_comm x y := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec

end Jet

/-! ## Small Extensions -/

/-- A small extension of augmented rings: a surjection whose kernel is annihilated by the
augmentation ideal. -/
structure SmallExtension (B : Type u) (A : Type v) (k : Type w) [CommRing B] [CommRing A]
    [CommRing k] where
  /-- The surjection. -/
  proj : B →+* A
  /-- It is surjective. -/
  surj : Function.Surjective proj
  /-- The augmentation of the smaller ring. -/
  residue : A →+* k
  /-- The product of an element of the kernel and an element of the augmentation ideal. -/
  annihilated : ∀ x m, proj x = 0 → residue (proj m) = 0 → Path (x * m) 0

open DualNumber TrivSqZeroExt

/-- The 2-jets are a small extension of the dual numbers. -/
noncomputable def jetExtension (k : Type u) [CommRing k] :
    SmallExtension (Jet k) (DualNumber k) k where
  proj :=
    { toFun := fun x => inl x.c₀ + inr x.c₁
      map_zero' := by ext <;> simp
      map_one' := by ext <;> simp
      map_add' := fun x y => by ext <;> simp
      map_mul' := fun x y => by ext <;> simp [mul_comm] }
  surj := fun x => ⟨⟨fst x, snd x, 0⟩, by ext <;> simp⟩
  residue :=
    { toFun := fst
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  annihilated := fun x m hx hm => Path.stepChain (by
    have h0 : x.c₀ = 0 := by simpa using _root_.congrArg fst hx
    have h1 : x.c₁ = 0 := by simpa using _root_.congrArg snd hx
    have h2 : m.c₀ = 0 := by
      have h : fst (inl m.c₀ + inr m.c₁ : DualNumber k) = 0 := hm
      simpa using h
    ext <;> simp [h0, h1, h2])

/-- With the componentwise product the kernel of the first projection is not annihilated by the
augmentation ideal. -/
theorem componentwise_not_small :
    ¬ ∀ x m : Int × Int, x.1 = 0 → m.1 = 0 → x * m = 0 :=
  fun h => absurd (_root_.congrArg Prod.snd (h (0, 1) (0, 1) rfl rfl)) (by decide)

/-! ## A formal moduli problem -/

/-- The moduli problem of the elements with square zero: its value on an augmented ring. -/
def SquareZero {B : Type u} {k : Type v} [CommRing B] [CommRing k] (residue : B →+* k) : Type u :=
  { x : B // residue x = 0 ∧ x * x = 0 }

/-- The tangent space, that is, the value on the dual numbers, is the ground ring. -/
noncomputable def tangentEquiv (k : Type u) [CommRing k] :
    SquareZero (jetExtension k).residue ≃ k where
  toFun := fun x => snd x.1
  invFun := fun a => ⟨inr a, rfl, inr_mul_inr k a a⟩
  left_inv := fun x => Subtype.ext (by
    have h : fst x.1 = 0 := x.2.1
    ext
    · exact h.symm
    · rfl)
  right_inv := fun _ => rfl

/-- The tangent vector `a` lifts to the 2-jets exactly if its obstruction `a²` is zero. -/
theorem lift_iff {k : Type u} [CommRing k] (a : k) :
    (∃ y : Jet k, (jetExtension k).proj y = ((tangentEquiv k).symm a).1 ∧ y * y = 0) ↔
      a * a = 0 := by
  constructor
  · rintro ⟨y, h, hy⟩
    have h' : (inl y.c₀ + inr y.c₁ : DualNumber k) = inr a := h
    have h0 : y.c₀ = 0 := by simpa using _root_.congrArg fst h'
    have h1 : y.c₁ = a := by simpa using _root_.congrArg snd h'
    have h2 := _root_.congrArg Jet.c₂ hy
    simpa [h0, h1] using h2
  · intro h
    refine ⟨⟨0, a, 0⟩, ?_, ?_⟩
    · show (inl 0 + inr a : DualNumber k) = inr a
      rw [inl_zero, zero_add]
    · ext <;> simp [h]

/-- Over the integers only the zero vector lifts, although the tangent space is the whole
group of integers. -/
theorem lift_int (a : Int) :
    (∃ y : Jet Int, (jetExtension Int).proj y = ((tangentEquiv Int).symm a).1 ∧ y * y = 0) ↔
      a = 0 :=
  (lift_iff a).trans mul_self_eq_zero

/-! ## Maurer-Cartan elements -/

/-- A differential graded ring; the grading is given by its sign automorphism. -/
structure DGRing (A : Type u) [Ring A] where
  /-- The sign automorphism: the identity on even and minus the identity on odd elements. -/
  sign : A →+* A
  /-- It is an involution. -/
  sign_sign : ∀ x, Path (sign (sign x)) x
  /-- The differential. -/
  d : A →+ A
  /-- It is odd. -/
  d_sign : ∀ x, Path (d (sign x)) (-sign (d x))
  /-- Its square is zero. -/
  d_d : ∀ x, Path (d (d x)) 0
  /-- The graded Leibniz rule. -/
  leibniz : ∀ x y, Path (d (x * y)) (d x * y + sign x * d y)

namespace DGRing

variable {A : Type u} [Ring A] (X : DGRing A)

/-- The curvature of an element. -/
def curvature (x : A) : A := X.d x + x * x

/-- The differential twisted by an element: `y ↦ d y + [x, y]` with the graded commutator. -/
def twist (x y : A) : A := X.d y + x * y - X.sign y * x

/-- For an odd element the square of the twisted differential is the commutator with the
curvature. -/
noncomputable def twist_twist (x : A) (hx : X.sign x = -x) (y : A) :
    Path (X.twist x (X.twist x y)) (X.curvature x * y - y * X.curvature x) :=
  Path.stepChain (by
    unfold twist curvature
    simp only [map_sub, map_add, map_mul, (X.d_d _).toEq, (X.leibniz _ _).toEq,
      (X.d_sign _).toEq, (X.sign_sign _).toEq, hx]
    noncomm_ring)

/-- A Maurer-Cartan element: an odd element with curvature zero. -/
structure MaurerCartan (x : A) : Prop where
  /-- It is odd. -/
  odd : X.sign x = -x
  /-- Its curvature is zero. -/
  flat : X.curvature x = 0

/-- The twist by a Maurer-Cartan element is a differential again. -/
noncomputable def twist_square_zero {x : A} (h : X.MaurerCartan x) (y : A) :
    Path (X.twist x (X.twist x y)) 0 :=
  Path.trans (X.twist_twist x h.odd y)
    (Path.stepChain (by rw [h.flat, zero_mul, mul_zero, sub_zero]))

/-- The twist by an odd element is a differential exactly if the curvature is central. -/
theorem twist_square_zero_iff {x : A} (hx : X.sign x = -x) :
    (∀ y, X.twist x (X.twist x y) = 0) ↔ ∀ y, X.curvature x * y = y * X.curvature x :=
  forall_congr' (fun y => by rw [(X.twist_twist x hx y).toEq, sub_eq_zero])

end DGRing

end DeformationContexts
end Algebra
end Path
end ComputationalPaths
