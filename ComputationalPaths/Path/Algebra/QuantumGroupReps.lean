/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Group Representations

This module formalizes the quantum group of `sl₂` by its generators and relations
and the Yang-Baxter equation, using computational paths. Crystal and canonical
bases are not formalized.

## Key Constructions

| Definition/Theorem      | Description                                      |
|-------------------------|--------------------------------------------------|
| `QuantumSl2`            | Elements of a ring that satisfy the relations    |
| `vectorRep`             | The two-dimensional representation               |
| `coproduct`             | The coproduct of two commuting copies satisfies the relations |
| `naive_commutator`, `naive_coproduct_fails` | Without the factor `K` this fails |
| `braidOp`               | The R-matrix of the vector representation        |
| `braidOp_E`, `braidOp_F`, `braidOp_K` | It commutes with the action by the coproduct |
| `braidOp_quadratic`     | Its quadratic relation                           |
| `yangBaxter`            | The Yang-Baxter equation in its braid form       |
| `burau_yangBaxter`      | The same for the linear map `(a, b) ↦ (b, t a + (1 - t) b)` |
| `shear_not_yangBaxter`  | The map `(a, b) ↦ (b, a + b)` doesn't satisfy it |

## References

- Kashiwara, "On crystal bases of the q-analogue of universal enveloping algebras"
- Lusztig, "Canonical bases arising from quantized enveloping algebras"
- Jantzen, "Lectures on Quantum Groups"
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace QuantumGroupReps

universe u

/-! ## The quantum group of `sl₂` -/

/-- Elements of a ring that satisfy the relations of the quantized enveloping algebra of `sl₂`
with the central parameter `q` and its inverse `p`. -/
structure QuantumSl2 {A : Type u} [Ring A] (q p : A) where
  /-- `p` is the inverse of `q`. -/
  inverse : Path (q * p) 1
  /-- The parameter `q` is central.  Then its inverse is central too, see `p_comm`. -/
  central : ∀ x, Path (q * x) (x * q)
  /-- The raising operator. -/
  E : A
  /-- The lowering operator. -/
  F : A
  /-- The exponential of the weight. -/
  K : A
  /-- Its inverse. -/
  L : A
  /-- `L` is a right inverse. -/
  KL : Path (K * L) 1
  /-- `L` is a left inverse. -/
  LK : Path (L * K) 1
  /-- `E` has the weight 2. -/
  KE : Path (K * E) (q * q * (E * K))
  /-- `F` has the weight -2. -/
  KF : Path (K * F) (p * p * (F * K))
  /-- The commutator of `E` and `F` is `(K - K⁻¹) / (q - q⁻¹)`, here without a denominator. -/
  EF : Path ((q - p) * (E * F - F * E)) (K - L)

section Matrices

variable {k : Type u} [CommRing k]

/-- A scalar matrix. -/
def scalar (x : k) : Matrix (Fin 2) (Fin 2) k := !![x, 0; 0, x]

/-- Scalar matrices are central. -/
theorem scalar_central (x : k) (M : Matrix (Fin 2) (Fin 2) k) :
    scalar x * M = M * scalar x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scalar, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- The vector representation: `K` has the eigenvalues `q` and `q⁻¹`. -/
noncomputable def vectorRep (q p : k) (h : q * p = 1) : QuantumSl2 (scalar q) (scalar p) where
  inverse := Path.stepChain (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scalar, h])
  central := fun M => Path.stepChain (scalar_central q M)
  E := !![0, 1; 0, 0]
  F := !![0, 0; 1, 0]
  K := !![q, 0; 0, p]
  L := !![p, 0; 0, q]
  KL := Path.stepChain (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, mul_comm p q])
  LK := Path.stepChain (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, mul_comm p q])
  KE := Path.stepChain (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scalar]
    linear_combination -q * h)
  KF := Path.stepChain (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scalar]
    linear_combination -p * h)
  EF := Path.stepChain (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scalar])

end Matrices

section Coproduct

variable {A : Type u} [Ring A] {q p : A}

/-- The parameter commutes with all elements. -/
theorem QuantumSl2.q_comm (X : QuantumSl2 q p) (x : A) : q * x = x * q := (X.central x).toEq

/-- The inverse of the parameter commutes with all elements. -/
theorem QuantumSl2.p_comm (X : QuantumSl2 q p) (x : A) : p * x = x * p := by
  have h : p * q = 1 := by rw [← X.q_comm p, X.inverse.toEq]
  calc p * x = p * (x * (q * p)) := by rw [X.inverse.toEq, mul_one]
    _ = p * (x * q * p) := by rw [mul_assoc x]
    _ = p * (q * x * p) := by rw [X.q_comm x]
    _ = p * q * (x * p) := by simp only [mul_assoc]
    _ = x * p := by rw [h, one_mul]

/-- The square of a central element is central. -/
theorem central_square (hq : ∀ x, q * x = x * q) (x : A) : x * (q * q) = q * q * x := by
  rw [← mul_assoc, ← hq, mul_assoc, ← hq]

/-- The relation between `E` and the inverse of `K`. -/
theorem QuantumSl2.EL (X : QuantumSl2 q p) :
    X.E * X.L = q * q * (X.L * X.E) := by
  calc X.E * X.L = X.L * X.K * X.E * X.L := by rw [X.LK.toEq, one_mul]
    _ = X.L * (X.K * X.E) * X.L := by noncomm_ring
    _ = X.L * (q * q) * X.E * (X.K * X.L) := by rw [X.KE.toEq]; noncomm_ring
    _ = q * q * (X.L * X.E) := by
        rw [X.KL.toEq, mul_one, central_square X.q_comm, mul_assoc]

/-- Two copies of the quantum group in a ring that commute with each other, such as those on the
two factors of a tensor product, give a third one by the coproduct
`ΔE = E ⊗ K + 1 ⊗ E`, `ΔF = F ⊗ 1 + K⁻¹ ⊗ F`, `ΔK = K ⊗ K`. -/
noncomputable def coproduct (X Y : QuantumSl2 q p)
    (hc : ∀ x ∈ [X.E, X.F, X.K, X.L], ∀ y ∈ [Y.E, Y.F, Y.K, Y.L], y * x = x * y) :
    QuantumSl2 q p := by
  have hq := X.q_comm
  have hp := X.p_comm
  have hqp := X.inverse.toEq
  have c : ∀ x ∈ [X.E, X.F, X.K, X.L], ∀ y ∈ [Y.E, Y.F, Y.K, Y.L], ∀ z,
      y * (x * z) = x * (y * z) := fun x hx y hy z => by
    rw [← mul_assoc, hc x hx y hy, mul_assoc]
  exact
    { inverse := X.inverse
      central := X.central
      E := X.E * Y.K + Y.E
      F := X.F + X.L * Y.F
      K := X.K * Y.K
      L := X.L * Y.L
      KL := Path.stepChain (by
        rw [mul_assoc, c X.L (by simp) Y.K (by simp), Y.KL.toEq, mul_one, X.KL.toEq])
      LK := Path.stepChain (by
        rw [mul_assoc, c X.K (by simp) Y.L (by simp), Y.LK.toEq, mul_one, X.LK.toEq])
      KE := Path.stepChain (by
        have e1 : X.K * Y.K * (X.E * Y.K) = q * q * (X.E * Y.K * (X.K * Y.K)) := by
          rw [mul_assoc, c X.E (by simp) Y.K (by simp), ← mul_assoc, X.KE.toEq,
            mul_assoc X.E Y.K, c X.K (by simp) Y.K (by simp)]
          noncomm_ring
        have e2 : X.K * Y.K * Y.E = q * q * (Y.E * (X.K * Y.K)) := by
          rw [mul_assoc, Y.KE.toEq, c X.K (by simp) Y.E (by simp), ← mul_assoc,
            central_square hq, mul_assoc (q * q) X.K]
        rw [mul_add, e1, e2, add_mul, mul_add])
      KF := Path.stepChain (by
        have e1 : X.K * Y.K * X.F = p * p * (X.F * (X.K * Y.K)) := by
          rw [mul_assoc, hc X.F (by simp) Y.K (by simp), ← mul_assoc, X.KF.toEq]
          noncomm_ring
        have e2 : X.K * Y.K * (X.L * Y.F) = p * p * (X.L * Y.F * (X.K * Y.K)) := by
          rw [mul_assoc, c X.L (by simp) Y.K (by simp), ← mul_assoc, X.KL.toEq, one_mul,
            Y.KF.toEq, mul_assoc X.L, c X.K (by simp) Y.F (by simp), ← mul_assoc X.L,
            X.LK.toEq, one_mul]
        rw [mul_add, e1, e2, add_mul, mul_add])
      EF := Path.stepChain (by
        have e1 : X.E * Y.K * (X.L * Y.F) = X.L * Y.F * (X.E * Y.K) := by
          rw [mul_assoc X.E, c X.L (by simp) Y.K (by simp), ← mul_assoc, X.EL, Y.KF.toEq,
            mul_assoc X.L, c X.E (by simp) Y.F (by simp)]
          have h1 : ∀ a b : A, q * q * a * (p * p * b) = a * b := fun a b => by
            calc q * q * a * (p * p * b) = q * (q * a * p) * (p * b) := by noncomm_ring
              _ = q * (a * (q * p)) * (p * b) := by rw [hq a]; noncomm_ring
              _ = a * b := by
                  rw [hqp, mul_one, hq a, mul_assoc, ← mul_assoc q, hqp, one_mul]
          rw [h1]
          noncomm_ring
        have e2 : X.E * Y.K * X.F = X.E * X.F * Y.K := by
          rw [mul_assoc, hc X.F (by simp) Y.K (by simp), mul_assoc]
        have e3 : Y.E * X.F = X.F * Y.E := hc X.F (by simp) Y.E (by simp)
        have e4 : Y.E * (X.L * Y.F) = X.L * (Y.E * Y.F) := c X.L (by simp) Y.E (by simp) _
        have h2 : (X.E * Y.K + Y.E) * (X.F + X.L * Y.F) - (X.F + X.L * Y.F) * (X.E * Y.K + Y.E) =
            (X.E * X.F - X.F * X.E) * Y.K + X.L * (Y.E * Y.F - Y.F * Y.E) := by
          calc _ = X.E * Y.K * X.F + X.E * Y.K * (X.L * Y.F) + Y.E * X.F + Y.E * (X.L * Y.F) -
                (X.F * X.E * Y.K + X.F * Y.E + X.L * Y.F * (X.E * Y.K) + X.L * Y.F * Y.E) := by
                noncomm_ring
            _ = _ := by rw [e1, e2, e3, e4]; noncomm_ring
        have h3 : (q - p) * X.L = X.L * (q - p) := by rw [sub_mul, mul_sub, hq, hp]
        rw [h2, mul_add, ← mul_assoc, X.EF.toEq, ← mul_assoc, h3, mul_assoc, Y.EF.toEq]
        noncomm_ring) }

/-- Without the factor `K` the commutator is `(K ⊗ 1 - K⁻¹ ⊗ 1) + (1 ⊗ K - 1 ⊗ K⁻¹)`. -/
noncomputable def naive_commutator (X Y : QuantumSl2 q p) (hef : Y.E * X.F = X.F * Y.E)
    (hfe : Y.F * X.E = X.E * Y.F) :
    Path ((q - p) * ((X.E + Y.E) * (X.F + Y.F) - (X.F + Y.F) * (X.E + Y.E)))
      ((X.K - X.L) + (Y.K - Y.L)) :=
  Path.stepChain (by
    have h : (X.E + Y.E) * (X.F + Y.F) - (X.F + Y.F) * (X.E + Y.E) =
        (X.E * X.F - X.F * X.E) + (Y.E * Y.F - Y.F * Y.E) := by
      calc _ = X.E * X.F + X.E * Y.F + Y.E * X.F + Y.E * Y.F -
            (X.F * X.E + X.F * Y.E + Y.F * X.E + Y.F * Y.E) := by noncomm_ring
        _ = _ := by rw [hef, hfe]; noncomm_ring
    rw [h, mul_add, X.EF.toEq, Y.EF.toEq])

/-- This is not the value `K ⊗ K - K⁻¹ ⊗ K⁻¹` that the relation asks for: they differ if both
copies of `K` have the eigenvalue `q = 2`. -/
theorem naive_coproduct_fails :
    let q : Rat := 2
    (q - q⁻¹) + (q - q⁻¹) ≠ q * q - q⁻¹ * q⁻¹ := by
  norm_num

end Coproduct

/-! ## The R-matrix -/

section RMatrix

variable {R : Type u} [CommRing R]

/-- The R-matrix of the vector representation, in its braid form, on the coefficients `f a b` of a
tensor `∑ f a b • (e_a ⊗ e_b)` of degree two, where `false` stands for the first basis vector and
`true` for the second.  Here `p` is the inverse of `q`, the operator has the eigenvalues `q` and
`-p`, and it belongs to the coproduct in `coproduct`: see `braidOp_E`, `braidOp_F` and
`braidOp_K`. -/
def braidOp (q p : R) (f : Bool → Bool → R) : Bool → Bool → R
  | false, false => q * f false false
  | true, true => q * f true true
  | false, true => f true false
  | true, false => f false true + (q - p) * f true false

/-- The quadratic relation `T² = (q - q⁻¹) T + 1` of a Hecke algebra. -/
noncomputable def braidOp_quadratic (q p : R) (h : q * p = 1) (f : Bool → Bool → R)
    (a b : Bool) :
    Path (braidOp q p (braidOp q p f) a b) ((q - p) * braidOp q p f a b + f a b) :=
  Path.stepChain (by
    cases a <;> cases b <;> simp only [braidOp]
    · linear_combination f false false * h
    · ring
    · ring
    · linear_combination f true true * h)

/-! ### The action of the quantum group on tensors -/

/-- The number of a basis vector. -/
def index (a : Bool) : Fin 2 := if a then 1 else 0

/-- The action `M ⊗ 1` of a matrix on the first factor of a tensor. -/
def actLeft (M : Matrix (Fin 2) (Fin 2) R) (f : Bool → Bool → R) : Bool → Bool → R :=
  fun a b => M (index a) 0 * f false b + M (index a) 1 * f true b

/-- The action `1 ⊗ M` of a matrix on the second factor. -/
def actRight (M : Matrix (Fin 2) (Fin 2) R) (f : Bool → Bool → R) : Bool → Bool → R :=
  fun a b => M (index b) 0 * f a false + M (index b) 1 * f a true

/-- The action of `ΔE = E ⊗ K + 1 ⊗ E` on the square of the vector representation. -/
noncomputable def tensorE (q p : R) (h : q * p = 1) (f : Bool → Bool → R) : Bool → Bool → R :=
  fun a b => actLeft (vectorRep q p h).E (actRight (vectorRep q p h).K f) a b +
    actRight (vectorRep q p h).E f a b

/-- The action of `ΔF = F ⊗ 1 + K⁻¹ ⊗ F`. -/
noncomputable def tensorF (q p : R) (h : q * p = 1) (f : Bool → Bool → R) : Bool → Bool → R :=
  fun a b => actLeft (vectorRep q p h).F f a b +
    actLeft (vectorRep q p h).L (actRight (vectorRep q p h).F f) a b

/-- The action of `ΔK = K ⊗ K`. -/
noncomputable def tensorK (q p : R) (h : q * p = 1) (f : Bool → Bool → R) : Bool → Bool → R :=
  actLeft (vectorRep q p h).K (actRight (vectorRep q p h).K f)

/-- The coefficients of `ΔE f`. -/
theorem tensorE_apply (q p : R) (h : q * p = 1) (f : Bool → Bool → R) :
    tensorE q p h f false false = q * f true false + f false true ∧
      tensorE q p h f false true = p * f true true ∧
      tensorE q p h f true false = f true true ∧ tensorE q p h f true true = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [tensorE, actLeft, actRight, index, vectorRep]

/-- The coefficients of `ΔF f`. -/
theorem tensorF_apply (q p : R) (h : q * p = 1) (f : Bool → Bool → R) :
    tensorF q p h f false false = 0 ∧ tensorF q p h f false true = p * f false false ∧
      tensorF q p h f true false = f false false ∧
      tensorF q p h f true true = f false true + q * f true false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [tensorF, actLeft, actRight, index, vectorRep]

/-- The coefficients of `ΔK f`. -/
theorem tensorK_apply (q p : R) (h : q * p = 1) (f : Bool → Bool → R) :
    tensorK q p h f false false = q * (q * f false false) ∧
      tensorK q p h f false true = q * (p * f false true) ∧
      tensorK q p h f true false = p * (q * f true false) ∧
      tensorK q p h f true true = p * (p * f true true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [tensorK, actLeft, actRight, index, vectorRep]

/-- The R-matrix commutes with the action of `E`. -/
noncomputable def braidOp_E (q p : R) (h : q * p = 1) (f : Bool → Bool → R) (a b : Bool) :
    Path (braidOp q p (tensorE q p h f) a b) (tensorE q p h (braidOp q p f) a b) :=
  Path.stepChain (by
    obtain ⟨h1, h2, h3, h4⟩ := tensorE_apply q p h f
    obtain ⟨k1, k2, k3, k4⟩ := tensorE_apply q p h (braidOp q p f)
    cases a <;> cases b <;> simp only [k1, k2, k3, k4] <;> simp only [braidOp, h1, h2, h3, h4]
    · linear_combination f true false * h
    · linear_combination -f true true * h
    · ring
    · ring)

/-- The R-matrix commutes with the action of `F`. -/
noncomputable def braidOp_F (q p : R) (h : q * p = 1) (f : Bool → Bool → R) (a b : Bool) :
    Path (braidOp q p (tensorF q p h f) a b) (tensorF q p h (braidOp q p f) a b) :=
  Path.stepChain (by
    obtain ⟨h1, h2, h3, h4⟩ := tensorF_apply q p h f
    obtain ⟨k1, k2, k3, k4⟩ := tensorF_apply q p h (braidOp q p f)
    cases a <;> cases b <;> simp only [k1, k2, k3, k4] <;> simp only [braidOp, h1, h2, h3, h4]
    · ring
    · linear_combination -f false false * h
    · ring
    · linear_combination f true false * h)

/-- The R-matrix commutes with the action of `K`. -/
noncomputable def braidOp_K (q p : R) (h : q * p = 1) (f : Bool → Bool → R) (a b : Bool) :
    Path (braidOp q p (tensorK q p h f) a b) (tensorK q p h (braidOp q p f) a b) :=
  Path.stepChain (by
    obtain ⟨h1, h2, h3, h4⟩ := tensorK_apply q p h f
    obtain ⟨k1, k2, k3, k4⟩ := tensorK_apply q p h (braidOp q p f)
    cases a <;> cases b <;> simp only [k1, k2, k3, k4] <;>
      simp only [braidOp, h1, h2, h3, h4] <;> ring)

/-- The action on the first two places of a tensor of degree three. -/
def braid₁₂ (q p : R) (f : Bool → Bool → Bool → R) : Bool → Bool → Bool → R :=
  fun a b c => braidOp q p (fun x y => f x y c) a b

/-- The action on the last two places. -/
def braid₂₃ (q p : R) (f : Bool → Bool → Bool → R) : Bool → Bool → Bool → R :=
  fun a b c => braidOp q p (fun x y => f a x y) b c

/-- The Yang-Baxter equation in its braid form. -/
noncomputable def yangBaxter (q p : R) (h : q * p = 1) (f : Bool → Bool → Bool → R)
    (a b c : Bool) :
    Path (braid₁₂ q p (braid₂₃ q p (braid₁₂ q p f)) a b c)
      (braid₂₃ q p (braid₁₂ q p (braid₂₃ q p f)) a b c) :=
  Path.stepChain (by
    cases a <;> cases b <;> cases c <;> simp only [braid₁₂, braid₂₃, braidOp] <;>
      first
        | ring1
        | linear_combination (p - q) * f true false false * h
        | linear_combination (q - p) * f true true false * h)

/-- If the square of the parameter is not 1, the R-matrix is not symmetric: its square isn't the
identity. -/
theorem braidOp_square_ne (q p : R) (hq : q * q ≠ 1) :
    braidOp q p (braidOp q p (fun a b => if a && b then 1 else 0)) true true ≠ 1 := by
  show q * (q * 1) ≠ 1
  rwa [mul_one]

end RMatrix

/-! ## Maps on pairs -/

/-- A map on pairs acting on the first two entries of a triple. -/
def onFirst {X : Type u} (r : X × X → X × X) (x : X × X × X) : X × X × X :=
  ((r (x.1, x.2.1)).1, (r (x.1, x.2.1)).2, x.2.2)

/-- The action on the last two entries. -/
def onLast {X : Type u} (r : X × X → X × X) (x : X × X × X) : X × X × X :=
  (x.1, r (x.2.1, x.2.2))

/-- The map of the Burau representation. -/
def burauMap {R : Type u} [CommRing R] (t : R) (x : R × R) : R × R := (x.2, t * x.1 + (1 - t) * x.2)

/-- It satisfies the Yang-Baxter equation. -/
noncomputable def burau_yangBaxter {R : Type u} [CommRing R] (t : R) (x : R × R × R) :
    Path (onFirst (burauMap t) (onLast (burauMap t) (onFirst (burauMap t) x)))
      (onLast (burauMap t) (onFirst (burauMap t) (onLast (burauMap t) x))) :=
  Path.stepChain (by
    simp only [onFirst, onLast, burauMap]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring)

/-- The map `(a, b) ↦ (b, a + b)` doesn't. -/
theorem shear_not_yangBaxter :
    let r : Int × Int → Int × Int := fun x => (x.2, x.1 + x.2)
    onFirst r (onLast r (onFirst r (0, 0, 1))) ≠ onLast r (onFirst r (onLast r (0, 0, 1))) := by
  decide

end QuantumGroupReps
end Algebra
end Path
end ComputationalPaths
