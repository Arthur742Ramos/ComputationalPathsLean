/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.TorusStep
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Abelian Fundamental Groups via Eckmann-Hilton

This module packages an Eckmann-Hilton style criterion for commutativity and
applies it to the synthetic torus winding quotient computed as Z x Z.  The
generic criterion is independent of that example; `torusPiOne` here is not the
genuine `PathRwQuot` loop fiber.

## Key Results

- `PiOneOps`: minimal multiplication/unit data for a pi_1-style group.
- `PiOneInterchange`: a second multiplication with an interchange law.
- `piOne_comm_of_interchange`: Eckmann-Hilton commutativity lemma.
- `torusPiOne_interchange`: interchange law for the synthetic torus quotient.
- `torusPiOne_abelian`: the synthetic torus quotient is abelian.

## References

- Eckmann & Hilton (1962)
- HoTT Book, Theorem 2.1.6
- de Queiroz et al., Computational Paths
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy

universe u

/-! ## Eckmann-Hilton Data -/

/-- Multiplication and unit data for a fundamental-group-like structure. -/
structure PiOneOps (G : Type u) where
  /-- Multiplication. -/
  mul : G → G → G
  /-- Unit element. -/
  one : G
  /-- Left unit law. -/
  one_mul : ∀ x, mul one x = x
  /-- Right unit law. -/
  mul_one : ∀ x, mul x one = x

/-- A pi_1-style multiplication is abelian when it commutes. -/
noncomputable def PiOneAbelian (G : Type u) (ops : PiOneOps G) : Prop :=
  ∀ x y : G, ops.mul x y = ops.mul y x

/-- Interchange data for two multiplications with a common unit. -/
structure PiOneInterchange (G : Type u) (ops : PiOneOps G) where
  /-- Horizontal multiplication. -/
  hmul : G → G → G
  /-- Left unit for the horizontal multiplication. -/
  hmul_one_left : ∀ x, hmul ops.one x = x
  /-- Right unit for the horizontal multiplication. -/
  hmul_one_right : ∀ x, hmul x ops.one = x
  /-- Interchange law between vertical and horizontal multiplication. -/
  interchange : ∀ x1 x2 y1 y2,
      hmul (ops.mul x1 x2) (ops.mul y1 y2) =
        ops.mul (hmul x1 y1) (hmul x2 y2)

/-! ## Eckmann-Hilton Commutativity -/

/-- **Eckmann-Hilton**: interchange implies commutativity. -/
theorem piOne_comm_of_interchange {G : Type u} {ops : PiOneOps G}
    (H : PiOneInterchange G ops) : PiOneAbelian G ops := by
  intro x y
  have mul_eq_hmul : ops.mul x y = H.hmul x y := by
    calc
      ops.mul x y
          = ops.mul (H.hmul x ops.one) (H.hmul ops.one y) := by
              simp [H.hmul_one_left, H.hmul_one_right]
      _ = H.hmul (ops.mul x ops.one) (ops.mul ops.one y) := by
              simpa using (H.interchange x ops.one ops.one y).symm
      _ = H.hmul x y := by
              simp [ops.mul_one, ops.one_mul]
  calc
    ops.mul x y = H.hmul x y := mul_eq_hmul
    _ = H.hmul (ops.mul ops.one x) (ops.mul y ops.one) := by
          simp [ops.one_mul, ops.mul_one]
    _ = ops.mul (H.hmul ops.one y) (H.hmul x ops.one) := by
          simpa using (H.interchange ops.one x y ops.one)
    _ = ops.mul y x := by
          simp [H.hmul_one_left, H.hmul_one_right]

/-- `Path` witness for the Eckmann-Hilton commutativity conclusion. -/
noncomputable def piOne_comm_of_interchange_path {G : Type u} {ops : PiOneOps G}
    (H : PiOneInterchange G ops) (x y : G) :
    Path (ops.mul x y) (ops.mul y x) :=
  Path.stepChain (piOne_comm_of_interchange (H := H) x y)

/-! ## Synthetic torus winding quotient (Z x Z) -/

/-- Componentwise addition on integer pairs. -/
noncomputable def intProdAdd (x y : Int × Int) : Int × Int :=
  (x.1 + y.1, x.2 + y.2)

/-- Zero element in `Int × Int`. -/
noncomputable def intProdZero : Int × Int :=
  (0, 0)

@[simp] theorem intProdAdd_zero_left (x : Int × Int) :
    intProdAdd intProdZero x = x := by
  cases x
  simp [intProdAdd, intProdZero]

/-- `Path` witness for the left unit law on `Int × Int`. -/
noncomputable def intProdAdd_zero_left_path (x : Int × Int) :
    Path (intProdAdd intProdZero x) x :=
  Path.stepChain (intProdAdd_zero_left x)

@[simp] theorem intProdAdd_zero_right (x : Int × Int) :
    intProdAdd x intProdZero = x := by
  cases x
  simp [intProdAdd, intProdZero]

/-- `Path` witness for the right unit law on `Int × Int`. -/
noncomputable def intProdAdd_zero_right_path (x : Int × Int) :
    Path (intProdAdd x intProdZero) x :=
  Path.stepChain (intProdAdd_zero_right x)

theorem intProdAdd_interchange (x1 x2 y1 y2 : Int × Int) :
    intProdAdd (intProdAdd x1 x2) (intProdAdd y1 y2) =
      intProdAdd (intProdAdd x1 y1) (intProdAdd x2 y2) := by
  cases x1
  cases x2
  cases y1
  cases y2
  simp [intProdAdd, Int.add_comm, Int.add_left_comm]

/-- `Path` witness for the interchange law on `Int × Int`. -/
noncomputable def intProdAdd_interchange_path (x1 x2 y1 y2 : Int × Int) :
    Path
      (intProdAdd (intProdAdd x1 x2) (intProdAdd y1 y2))
      (intProdAdd (intProdAdd x1 y1) (intProdAdd x2 y2)) :=
  Path.stepChain (intProdAdd_interchange x1 x2 y1 y2)

section TorusPiOne

variable [HasTorusPiOneEncode]

local notation "encode" => HasTorusPiOneEncode.encode

@[simp] theorem encode_torusDecode (z : Int × Int) : encode (torusDecode z) = z :=
  (HasTorusPiOneEncode.encode_torusDecode z).toEq

/-- `Path` witness for `encode ∘ torusDecode`. -/
noncomputable def encode_torusDecode_path (z : Int × Int) :
    Path (encode (torusDecode z)) z :=
  Path.stepChain (encode_torusDecode z)

/-- Multiplication on the synthetic torus winding quotient induced by
Z x Z addition. -/
noncomputable def torusPiOneMul (x y : torusPiOne) : torusPiOne :=
  torusDecode (intProdAdd (encode x) (encode y))

/-- Identity element in the synthetic torus quotient. -/
noncomputable def torusPiOneOne : torusPiOne :=
  torusDecode intProdZero

@[simp] theorem torusPiOneEncode_mul (x y : torusPiOne) :
    encode (torusPiOneMul x y) = intProdAdd (encode x) (encode y) := by
  unfold torusPiOneMul
  simp [intProdAdd]

/-- `Path` witness for synthetic torus multiplication under encoding. -/
noncomputable def torusPiOneEncode_mul_path (x y : torusPiOne) :
    Path (encode (torusPiOneMul x y)) (intProdAdd (encode x) (encode y)) :=
  Path.stepChain (torusPiOneEncode_mul x y)

@[simp] theorem torusPiOneEncode_one :
    encode torusPiOneOne = intProdZero := by
  unfold torusPiOneOne
  simp

/-- `Path` witness for the identity element under encoding. -/
noncomputable def torusPiOneEncode_one_path :
    Path (encode torusPiOneOne) intProdZero :=
  Path.stepChain torusPiOneEncode_one

theorem torusPiOneEncode_injective {x y : torusPiOne}
    (h : encode x = encode y) : x = y := by
  calc
    x = torusDecode (encode x) :=
      (HasTorusPiOneEncode.torusDecode_encode (x := x)).toEq.symm
    _ = torusDecode (encode y) := by rw [h]
    _ = y := (HasTorusPiOneEncode.torusDecode_encode (x := y)).toEq

theorem torusPiOneMul_one_left (x : torusPiOne) :
    torusPiOneMul torusPiOneOne x = x := by
  apply torusPiOneEncode_injective
  calc
    encode (torusPiOneMul torusPiOneOne x) =
        intProdAdd (encode torusPiOneOne) (encode x) := by
          simp [torusPiOneEncode_mul]
    _ = intProdAdd intProdZero (encode x) := by
          rw [torusPiOneEncode_one]
    _ = encode x := by
          simp [intProdAdd_zero_left]

/-- `Path` witness for the left unit law on the synthetic torus quotient. -/
noncomputable def torusPiOneMul_one_left_path (x : torusPiOne) :
    Path (torusPiOneMul torusPiOneOne x) x :=
  Path.stepChain (torusPiOneMul_one_left x)

theorem torusPiOneMul_one_right (x : torusPiOne) :
    torusPiOneMul x torusPiOneOne = x := by
  apply torusPiOneEncode_injective
  calc
    encode (torusPiOneMul x torusPiOneOne) =
        intProdAdd (encode x) (encode torusPiOneOne) := by
          simp [torusPiOneEncode_mul]
    _ = intProdAdd (encode x) intProdZero := by
          rw [torusPiOneEncode_one]
    _ = encode x := by
          simp [intProdAdd_zero_right]

/-- `Path` witness for the right unit law on the synthetic torus quotient. -/
noncomputable def torusPiOneMul_one_right_path (x : torusPiOne) :
    Path (torusPiOneMul x torusPiOneOne) x :=
  Path.stepChain (torusPiOneMul_one_right x)

theorem torusPiOne_interchange (x1 x2 y1 y2 : torusPiOne) :
    torusPiOneMul (torusPiOneMul x1 x2) (torusPiOneMul y1 y2) =
      torusPiOneMul (torusPiOneMul x1 y1) (torusPiOneMul x2 y2) := by
  apply torusPiOneEncode_injective
  apply Prod.ext <;>
    simp [torusPiOneMul, intProdAdd, Int.add_assoc, Int.add_left_comm]

/-- `Path` witness for the interchange law on the synthetic torus quotient. -/
noncomputable def torusPiOne_interchange_path (x1 x2 y1 y2 : torusPiOne) :
    Path
      (torusPiOneMul (torusPiOneMul x1 x2) (torusPiOneMul y1 y2))
      (torusPiOneMul (torusPiOneMul x1 y1) (torusPiOneMul x2 y2)) :=
  Path.stepChain (torusPiOne_interchange x1 x2 y1 y2)

/-- Operations package for the synthetic torus quotient. -/
noncomputable def torusPiOneOps : PiOneOps torusPiOne where
  mul := torusPiOneMul
  one := torusPiOneOne
  one_mul := torusPiOneMul_one_left
  mul_one := torusPiOneMul_one_right

/-- Interchange data for the synthetic torus quotient. -/
noncomputable def torusPiOneInterchange : PiOneInterchange torusPiOne torusPiOneOps where
  hmul := torusPiOneMul
  hmul_one_left := torusPiOneMul_one_left
  hmul_one_right := torusPiOneMul_one_right
  interchange := torusPiOne_interchange

/-- The synthetic torus quotient is abelian (Eckmann-Hilton). -/
theorem torusPiOne_abelian : PiOneAbelian torusPiOne torusPiOneOps :=
  piOne_comm_of_interchange (H := torusPiOneInterchange)

/-- `Path` witness for commutativity of the synthetic torus quotient. -/
noncomputable def torusPiOne_abelian_path (x y : torusPiOne) :
    Path (torusPiOneOps.mul x y) (torusPiOneOps.mul y x) :=
  Path.stepChain (torusPiOne_abelian x y)

/-! ### Multi-step unit compositions and inverse rewrite coherences

The left- and right-unit witnesses of the synthetic torus multiplication both contract to
their argument, so they compose into a genuine two-step computational path identifying
the two unit insertions, and each satisfies the LND_EQ-TRS inverse law `p ∘ symm p ▷ refl`. -/

/-- Two-step path bridging the left- and right-unit products through `x`:
    `1 · x ⤳ x ⤟ x · 1`. -/
noncomputable def torusPiOneMul_unit_bridge_path (x : torusPiOne) :
    Path (torusPiOneMul torusPiOneOne x) (torusPiOneMul x torusPiOneOne) :=
  Path.trans (torusPiOneMul_one_left_path x)
    (Path.symm (torusPiOneMul_one_right_path x))

/-- Right-inverse coherence for the left-unit witness: `p ∘ symm p ▷ refl`. -/
noncomputable def torusPiOneMul_one_left_inv_right_rweq (x : torusPiOne) :
    RwEq
      (Path.trans (torusPiOneMul_one_left_path x)
        (Path.symm (torusPiOneMul_one_left_path x)))
      (Path.refl (torusPiOneMul torusPiOneOne x)) :=
  RwEq.step (Step.trans_symm (torusPiOneMul_one_left_path x))

end TorusPiOne

/-! ## Summary

We formulated an interchange criterion for commutativity (Eckmann-Hilton) and
applied it to the torus fundamental group by transporting multiplication
through the Z x Z encode/decode interface.
-/

end Homotopy
end Path
end ComputationalPaths
