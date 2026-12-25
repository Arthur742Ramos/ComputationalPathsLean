/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core

/-!
# Automorphic forms

The modular form of weight 2 and level 11 and the elliptic curve
`y² + y = x³ - x²`, in numbers. The coefficients come from the product
`q ∏ (1 - qⁿ)² (1 - q¹¹ⁿ)²`, and the traces from counting points modulo primes.
That they agree for all primes is a theorem of Eichler and Shimura, which is not
proved here; the module checks it for the primes up to 13.

A coefficient of the infinite product is computed from the factors that can change
it. `etaPartial_stable` shows that further factors don't, so `coeff n` is the
correct coefficient for every `n`.

## Key Results

- `etaPartial_stable`: the coefficient of `qⁿ` depends only on the first `n` factors
- `coefficients`: the coefficients of the form up to the degree 14
- `coefficients_multiplicative`: `a₂ a₃ = a₆` and similar relations
- `hecke_eigenvalue`: the form is an eigenvector of the Hecke operator `T₂`
- `localGlobal`: the traces are the coefficients
- `wrong_level`: this fails for the product with 14 in place of 11

## References

- Diamond and Shurman, "A First Course in Modular Forms"
-/

namespace ComputationalPaths
namespace Arithmetic

open Path

/-! ## The modular form -/

/-- The coefficients of the product of a power series with `1 - qᵏ`. -/
def mulFactor (k : Nat) (f : Nat → Int) (n : Nat) : Int :=
  if k ≤ n then f n - f (n - k) else f n

/-- The coefficients of the product of a power series with the square of `1 - qᵏ`. -/
def mulSquare (k : Nat) (f : Nat → Int) : Nat → Int := mulFactor k (mulFactor k f)

/-- The coefficients of the product of `q` with the first `m` factors `(1 - qᵏ)² (1 - qᴺᵏ)²`. -/
def etaPartial (N : Nat) : Nat → Nat → Int
  | 0 => fun n => if n = 1 then 1 else 0
  | m + 1 => mulSquare (N * (m + 1)) (mulSquare (m + 1) (etaPartial N m))

/-- The coefficients of the infinite product `q ∏ (1 - qᵏ)² (1 - qᴺᵏ)²`.  The first `n` factors
give the coefficient of `qⁿ`, see `etaPartial_stable`. -/
def etaProduct (N n : Nat) : Int := etaPartial N n n

/-- A factor `1 - qᵏ` doesn't change the coefficients below the degree `k`. -/
theorem mulSquare_of_lt {k n : Nat} (h : n < k) (f : Nat → Int) : mulSquare k f n = f n := by
  have h1 : ∀ g : Nat → Int, mulFactor k g n = g n := fun g => if_neg (Nat.not_le.2 h)
  exact (h1 _).trans (h1 _)

/-- The factors after the first `n` don't change the coefficient of `qⁿ`. -/
theorem etaPartial_stable {N : Nat} (hN : 0 < N) (n d : Nat) :
    etaPartial N (n + d) n = etaProduct N n := by
  induction d with
  | zero => rfl
  | succ d ih =>
      have h1 : n < n + d + 1 := by omega
      have h2 : n < N * (n + d + 1) := Nat.lt_of_lt_of_le h1 (Nat.le_mul_of_pos_left _ hN)
      show mulSquare (N * (n + d + 1)) (mulSquare (n + d + 1) (etaPartial N (n + d))) n = _
      rw [mulSquare_of_lt h2, mulSquare_of_lt h1, ih]

/-- The coefficients of the form of level 11. -/
def coeff (n : Nat) : Int := etaProduct 11 n

/-- The coefficients up to the degree 14. -/
theorem coefficients : (List.range 15).map coeff =
    [0, 1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, -2, 4, 4] := by
  decide +kernel

/-- The coefficients are multiplicative for coprime indices, and at the square of a prime they
satisfy the Hecke relation. -/
theorem coefficients_multiplicative :
    coeff 6 = coeff 2 * coeff 3 ∧ coeff 10 = coeff 2 * coeff 5 ∧ coeff 12 = coeff 3 * coeff 4 ∧
      coeff 14 = coeff 2 * coeff 7 ∧
      coeff 4 = coeff 2 * coeff 2 - 2 ∧ coeff 9 = coeff 3 * coeff 3 - 3 := by
  decide +kernel

/-- The Hecke operator `Tₚ` in weight 2 on the coefficients of a form. -/
def hecke (p : Nat) (f : Nat → Int) (n : Nat) : Int :=
  f (p * n) + if n % p = 0 then p * f (n / p) else 0

/-- The form is an eigenvector of `T₂` with the eigenvalue `a₂ = -2`, up to the degree 7. -/
theorem hecke_eigenvalue : ∀ n < 8, hecke 2 coeff n = coeff 2 * coeff n := by
  decide +kernel

/-! ## The elliptic curve -/

/-- The number of solutions of `y² + y = x³ - x²` modulo `p`. -/
def affinePoints (p : Nat) : Nat :=
  ((List.range p).flatMap (fun x => (List.range p).filter (fun y =>
    (y * y + y + x * x) % p = (x * x * x) % p))).length

/-- The trace of the Frobenius element at `p` on the Tate module of the curve. -/
def trace (p : Nat) : Int := p - affinePoints p

/-- The traces agree with the coefficients of the form for the primes up to 13. -/
noncomputable def localGlobal : ∀ p ∈ [2, 3, 5, 7, 11, 13], Path (trace p) (coeff p) :=
  fun p hp => Path.stepChain (by
    have key : ∀ p ∈ [2, 3, 5, 7, 11, 13], trace p = coeff p := by
      decide +kernel
    exact key p hp)

/-- They don't agree with the coefficients of the product in which 11 is replaced by 14, a
different level. -/
theorem wrong_level : trace 5 ≠ etaProduct 14 5 ∨ trace 3 ≠ etaProduct 14 3 ∨
    trace 13 ≠ etaProduct 14 13 := by
  decide +kernel

end Arithmetic
end ComputationalPaths
