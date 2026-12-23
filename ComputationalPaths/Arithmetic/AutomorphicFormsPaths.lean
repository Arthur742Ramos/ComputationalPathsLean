/-
# Arithmetic geometry paths: automorphic forms

The modular form of weight 2 and level 11 and the elliptic curve
`y² + y = x³ - x²`, in numbers. The coefficients come from the product
`q ∏ (1 - qⁿ)² (1 - q¹¹ⁿ)²`, and the traces from counting points modulo primes.
That they agree for all primes is a theorem of Eichler and Shimura, which is not
proved here; the module checks it for the primes up to 13.

## Key Results

- `coefficients`: the first coefficients of the form
- `coefficients_multiplicative`: `a₂ a₃ = a₆` and similar relations
- `hecke_eigenvalue`: the form is an eigenvector of the Hecke operator `T₂`
- `localGlobal`: the traces are the coefficients
- `wrong_level`: this fails for the product with 14 in place of 11

## References

- Diamond and Shurman, "A First Course in Modular Forms"
-/

import ComputationalPaths.Path.Basic.Core

namespace ComputationalPaths
namespace Arithmetic

open Path

/-! ## The modular form -/

/-- The coefficients of the product of a power series with `1 - qᵏ`. -/
def mulFactor (k : Nat) (f : Nat → Int) (n : Nat) : Int :=
  if k ≤ n then f n - f (n - k) else f n

/-- A power series truncated at degree 14, as a list, to compute with it. -/
def truncate (f : Nat → Int) : List Int := (List.range 14).map f

/-- The product of a truncated series with the square of `1 - qᵏ`. -/
def mulSquare (k : Nat) (l : List Int) : List Int :=
  let once := fun l : List Int => truncate (mulFactor k (fun n => l.getD n 0))
  once (once l)

/-- The product `q ∏ (1 - qⁿ)² (1 - qᴺⁿ)²` up to the degree 13. -/
def etaProduct (N : Nat) : List Int :=
  (List.range 13).foldl (fun l k => mulSquare (N * (k + 1)) (mulSquare (k + 1) l))
    (truncate (fun n => if n = 1 then 1 else 0))

/-- The coefficients of the form of level 11. -/
def coeff (n : Nat) : Int := (etaProduct 11).getD n 0

/-- The coefficients up to the degree 13. -/
theorem coefficients : etaProduct 11 = [0, 1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, -2, 4] := by
  decide +kernel

/-- The coefficients are multiplicative for coprime indices, and at the square of a prime they
satisfy the Hecke relation. -/
theorem coefficients_multiplicative :
    coeff 6 = coeff 2 * coeff 3 ∧ coeff 10 = coeff 2 * coeff 5 ∧ coeff 12 = coeff 3 * coeff 4 ∧
      coeff 4 = coeff 2 * coeff 2 - 2 ∧ coeff 9 = coeff 3 * coeff 3 - 3 := by
  unfold coeff
  rw [coefficients]
  decide

/-- The Hecke operator `Tₚ` in weight 2 on the coefficients of a form. -/
def hecke (p : Nat) (f : Nat → Int) (n : Nat) : Int :=
  f (p * n) + if n % p = 0 then p * f (n / p) else 0

/-- The form is an eigenvector of `T₂` with the eigenvalue `a₂ = -2`, up to the degree 6. -/
theorem hecke_eigenvalue : ∀ n < 7, hecke 2 coeff n = coeff 2 * coeff n := by
  unfold coeff
  rw [coefficients]
  decide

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
    have key : ∀ p ∈ [2, 3, 5, 7, 11, 13],
        trace p = [0, 1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, -2, 4].getD p 0 := by
      decide +kernel
    unfold coeff
    rw [coefficients]
    exact key p hp)

/-- They don't agree with the coefficients of the product in which 11 is replaced by 14, a
different level. -/
theorem wrong_level : trace 5 ≠ (etaProduct 14).getD 5 0 ∨ trace 3 ≠ (etaProduct 14).getD 3 0 ∨
    trace 13 ≠ (etaProduct 14).getD 13 0 := by
  decide +kernel

end Arithmetic
end ComputationalPaths
