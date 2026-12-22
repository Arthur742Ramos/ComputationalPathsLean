/-
# Quantum Group Representations via Computational Paths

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
| `braidOp_quadratic`     | Its quadratic relation                           |
| `yangBaxter`            | The Yang-Baxter equation in its braid form       |
| `burau_yangBaxter`      | The same for the linear map `(a, b) ↦ (b, t a + (1 - t) b)` |
| `shear_not_yangBaxter`  | The map `(a, b) ↦ (b, a + b)` doesn't satisfy it |

## References

- Kashiwara, "On crystal bases of the q-analogue of universal enveloping algebras"
- Lusztig, "Canonical bases arising from quantized enveloping algebras"
- Jantzen, "Lectures on Quantum Groups"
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

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace QuantumGroupReps

universe u

/-! ## The quantum group of `sl₂` -/

/-- Elements of a ring that satisfy the relations of the quantized enveloping algebra of `sl₂`
with the central parameter `q`. -/
structure QuantumSl2 {A : Type u} [Ring A] (q p : A) where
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
  /-- The commutator of `E` and `F` is `(K - K⁻¹) / (q - q⁻¹)`. -/
  EF : Path ((q - p) * (E * F - F * E)) (K - L)

section Matrices

variable {k : Type u} [CommRing k]

/-- A scalar matrix. -/
def scalar (x : k) : Matrix (Fin 2) (Fin 2) k := !![x, 0; 0, x]

/-- The vector representation: `K` has the eigenvalues `q` and `q⁻¹`. -/
noncomputable def vectorRep (q p : k) (h : q * p = 1) : QuantumSl2 (scalar q) (scalar p) where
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

/-- The square of a central element is central. -/
theorem central_square (hq : ∀ x, q * x = x * q) (x : A) : x * (q * q) = q * q * x := by
  rw [← mul_assoc, ← hq, mul_assoc, ← hq]

/-- The relation between `E` and the inverse of `K`. -/
theorem QuantumSl2.EL (X : QuantumSl2 q p) (hq : ∀ x, q * x = x * q) :
    X.E * X.L = q * q * (X.L * X.E) := by
  calc X.E * X.L = X.L * X.K * X.E * X.L := by rw [X.LK.toEq, one_mul]
    _ = X.L * (X.K * X.E) * X.L := by noncomm_ring
    _ = X.L * (q * q) * X.E * (X.K * X.L) := by rw [X.KE.toEq]; noncomm_ring
    _ = q * q * (X.L * X.E) := by
        rw [X.KL.toEq, mul_one, central_square hq, mul_assoc]

/-- Two copies of the quantum group in a ring that commute with each other, such as those on the
two factors of a tensor product, give a third one by the coproduct
`ΔE = E ⊗ K + 1 ⊗ E`, `ΔF = F ⊗ 1 + K⁻¹ ⊗ F`, `ΔK = K ⊗ K`. -/
noncomputable def coproduct (hq : ∀ x, q * x = x * q) (hp : ∀ x, p * x = x * p)
    (hqp : q * p = 1) (X Y : QuantumSl2 q p)
    (hc : ∀ x ∈ [X.E, X.F, X.K, X.L], ∀ y ∈ [Y.E, Y.F, Y.K, Y.L], y * x = x * y) :
    QuantumSl2 q p := by
  have c : ∀ x ∈ [X.E, X.F, X.K, X.L], ∀ y ∈ [Y.E, Y.F, Y.K, Y.L], ∀ z,
      y * (x * z) = x * (y * z) := fun x hx y hy z => by
    rw [← mul_assoc, hc x hx y hy, mul_assoc]
  exact
    { E := X.E * Y.K + Y.E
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
          rw [mul_assoc X.E, c X.L (by simp) Y.K (by simp), ← mul_assoc, X.EL hq, Y.KF.toEq,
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

/-- The R-matrix of the vector representation on the coefficients of a tensor of degree two,
in the normalisation with the eigenvalues `q` and -1. -/
def braidOp (q : R) (f : Bool → Bool → R) : Bool → Bool → R
  | false, false => q * f false false
  | true, true => q * f true true
  | false, true => (q - 1) * f false true + f true false
  | true, false => q * f false true

/-- The quadratic relation `T² = (q - 1) T + q` of a Hecke algebra. -/
noncomputable def braidOp_quadratic (q : R) (f : Bool → Bool → R) (a b : Bool) :
    Path (braidOp q (braidOp q f) a b) ((q - 1) * braidOp q f a b + q * f a b) :=
  Path.stepChain (by
    cases a <;> cases b <;> simp only [braidOp] <;> ring)

/-- The action on the first two places of a tensor of degree three. -/
def braid₁₂ (q : R) (f : Bool → Bool → Bool → R) : Bool → Bool → Bool → R :=
  fun a b c => braidOp q (fun x y => f x y c) a b

/-- The action on the last two places. -/
def braid₂₃ (q : R) (f : Bool → Bool → Bool → R) : Bool → Bool → Bool → R :=
  fun a b c => braidOp q (fun x y => f a x y) b c

/-- The Yang-Baxter equation in its braid form. -/
noncomputable def yangBaxter (q : R) (f : Bool → Bool → Bool → R) (a b c : Bool) :
    Path (braid₁₂ q (braid₂₃ q (braid₁₂ q f)) a b c)
      (braid₂₃ q (braid₁₂ q (braid₂₃ q f)) a b c) :=
  Path.stepChain (by
    cases a <;> cases b <;> cases c <;> simp only [braid₁₂, braid₂₃, braidOp] <;> ring)

/-- For a parameter other than 1 the R-matrix is not symmetric: its square isn't the
identity. -/
theorem braidOp_square_ne :
    braidOp (2 : Int) (braidOp 2 (fun a b => if a && b then 1 else 0)) true true ≠ 1 := by
  decide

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
