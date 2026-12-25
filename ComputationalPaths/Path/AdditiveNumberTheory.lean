/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.IntervalCases

/-!
# Additive Number Theory

Representations of natural numbers as sums: of powers (Waring's problem), of two
primes (Goldbach's problem) and of three primes (Vinogradov's theorem). The
general statements on primes are not proved here, only checked for small
numbers. For the circle method the module proves the identity it starts from: the
number of representations is a coefficient of a power of a generating function.

## Key Results

- `WaringRepresentation`: a number as a sum of `k`-th powers
- `four_squares`, `seven_not_three_squares`: four squares are enough, three are not
- `twenty_three_not_eight_cubes`: some number needs nine cubes
- `goldbach_small`, `eleven_not_goldbach`: Goldbach's problem up to 40, and for 11
- `vinogradov_small`: sums of three primes up to 40
- `representation_count`: the number of representations as a coefficient

## References

- Nathanson, "Additive Number Theory: The Classical Bases"
- Vaughan, "The Hardy-Littlewood Method"
-/

namespace ComputationalPaths
namespace Path
namespace AdditiveNumberTheory

/-! ## Waring's problem -/

/-- A representation of `n` as a sum of `length` powers with the exponent `k`. -/
structure WaringRepresentation (k length n : Nat) where
  /-- The numbers whose powers are added. -/
  terms : Fin length → Nat
  /-- The sum of the powers. -/
  sumPath : Path (∑ i, terms i ^ k) n

/-- Every number is a sum of four squares (Lagrange). -/
theorem four_squares (n : Nat) : Nonempty (WaringRepresentation 2 4 n) := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  refine ⟨⟨![a, b, c, d], Path.stepChain ?_⟩⟩
  simpa [Fin.sum_univ_four] using h

/-- The number 7 is not a sum of three squares, so four are needed. -/
theorem seven_not_three_squares : IsEmpty (WaringRepresentation 2 3 7) := by
  refine ⟨fun w => ?_⟩
  have h := w.sumPath.toEq
  rw [Fin.sum_univ_three] at h
  have b : ∀ i, w.terms i ^ 2 ≤ 7 → w.terms i ≤ 2 := fun i hi => by
    by_contra h1
    have : 3 ^ 2 ≤ w.terms i ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have h0 := b 0 (by omega)
  have h1 := b 1 (by omega)
  have h2 := b 2 (by omega)
  generalize w.terms 0 = x at *
  generalize w.terms 1 = y at *
  generalize w.terms 2 = z at *
  interval_cases x <;> interval_cases y <;> interval_cases z <;> omega

/-- The number 23 is not a sum of eight cubes: a cube of at most 23 is 0, 1 or 8, and 23 is
`8 + 8 + 7`. -/
theorem twenty_three_not_eight_cubes : IsEmpty (WaringRepresentation 3 8 23) := by
  refine ⟨fun w => ?_⟩
  have h := w.sumPath.toEq
  have b : ∀ i, ∃ u v, w.terms i ^ 3 = u + 8 * v ∧ u + v ≤ 1 := by
    intro i
    have h1 : w.terms i ^ 3 ≤ 23 :=
      (Finset.single_le_sum (f := fun i => w.terms i ^ 3) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans h.le
    have h2 : w.terms i ≤ 2 := by
      by_contra h3
      have : 3 ^ 3 ≤ w.terms i ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    generalize w.terms i = x at *
    interval_cases x
    · exact ⟨0, 0, rfl, by decide⟩
    · exact ⟨1, 0, rfl, by decide⟩
    · exact ⟨0, 1, rfl, by decide⟩
  choose u v h1 h2 using b
  have h3 : ∑ i, w.terms i ^ 3 = ∑ i, u i + 8 * ∑ i, v i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => h1 i)
  have h4 : ∑ i, u i + ∑ i, v i ≤ 8 := by
    rw [← Finset.sum_add_distrib]
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => u i + v i) 1 (fun i _ => h2 i)
  omega

/-- Nine cubes are enough for 23. -/
noncomputable def twenty_three_nine_cubes : WaringRepresentation 3 9 23 where
  terms := ![2, 2, 1, 1, 1, 1, 1, 1, 1]
  sumPath := Path.stepChain (by decide)

/-! ## Sums of primes -/

/-- A representation of `n` as a sum of two primes. -/
structure GoldbachRepresentation (n : Nat) where
  /-- The first prime. -/
  p : Nat
  /-- The second prime. -/
  q : Nat
  /-- `p` is prime. -/
  pPrime : p.Prime
  /-- `q` is prime. -/
  qPrime : q.Prime
  /-- The sum. -/
  sumPath : Path (p + q) n

/-- A representation of `n` as a sum of three primes. -/
structure VinogradovRepresentation (n : Nat) where
  /-- The first prime. -/
  p : Nat
  /-- The sum of the other two. -/
  rest : Nat
  /-- `p` is prime. -/
  pPrime : p.Prime
  /-- The other two primes. -/
  others : GoldbachRepresentation rest
  /-- The sum. -/
  sumPath : Path (p + rest) n

/-- Goldbach's problem for the even numbers from 4 to 40. -/
theorem goldbach_small (n : Nat) (h : 2 ≤ n) (h' : n ≤ 20) :
    Nonempty (GoldbachRepresentation (2 * n)) := by
  have key : ∀ n ∈ Finset.Icc 2 20, ∃ p ∈ Finset.range (2 * n + 1),
      p.Prime ∧ (2 * n - p).Prime := by
    decide
  obtain ⟨p, hp, h1, h2⟩ := key n (Finset.mem_Icc.2 ⟨h, h'⟩)
  have h3 := Finset.mem_range.1 hp
  exact ⟨⟨p, 2 * n - p, h1, h2, Path.stepChain (by omega)⟩⟩

/-- An odd number is a sum of two primes only if it is 2 more than a prime. -/
theorem goldbach_odd (n : Nat) (hn : n % 2 = 1) :
    Nonempty (GoldbachRepresentation n) ↔ (n - 2).Prime ∧ 2 ≤ n := by
  constructor
  · rintro ⟨⟨p, q, hp, hq, h⟩⟩
    have h1 := h.toEq
    rcases hp.eq_two_or_odd with rfl | h2
    · have h3 : n - 2 = q := by omega
      exact ⟨h3 ▸ hq, by omega⟩
    · rcases hq.eq_two_or_odd with rfl | h3
      · have h4 : n - 2 = p := by omega
        exact ⟨h4 ▸ hp, by omega⟩
      · omega
  · rintro ⟨h, h'⟩
    exact ⟨⟨2, n - 2, Nat.prime_two, h, Path.stepChain (by omega)⟩⟩

/-- The number 11 is not a sum of two primes. -/
theorem eleven_not_goldbach : IsEmpty (GoldbachRepresentation 11) := by
  refine ⟨fun w => ?_⟩
  exact absurd ((goldbach_odd 11 rfl).1 ⟨w⟩).1 (by decide)

/-- Every number from 6 to 40 is a sum of three primes. -/
theorem vinogradov_small (n : Nat) (h : 6 ≤ n) (h' : n ≤ 40) :
    Nonempty (VinogradovRepresentation n) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨w⟩ := goldbach_small (m - 1) (by omega) (by omega)
    exact ⟨⟨2, 2 * (m - 1), Nat.prime_two, w, Path.stepChain (by omega)⟩⟩
  · obtain ⟨w⟩ := goldbach_small (m - 1) (by omega) (by omega)
    exact ⟨⟨3, 2 * (m - 1), Nat.prime_three, w, Path.stepChain (by omega)⟩⟩

/-! ## The circle method -/

open Polynomial in
/-- The generating function of a finite set. -/
noncomputable def generating (A : Finset Nat) : Nat[X] := ∑ a ∈ A, X ^ a

/-- The number of representations of `n` as a sum of an element of `A` and one of `B`. -/
def representations (A B : Finset Nat) (n : Nat) : Nat :=
  ((A ×ˢ B).filter (fun p => p.1 + p.2 = n)).card

/-- It is a coefficient of the product of the generating functions. -/
noncomputable def representation_count (A B : Finset Nat) (n : Nat) :
    Path ((generating A * generating B).coeff n) (representations A B n) :=
  Path.stepChain (by
    unfold generating representations
    rw [Finset.sum_mul_sum, ← Finset.sum_product', Polynomial.finsetSum_coeff,
      Finset.card_filter]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← pow_add, Polynomial.coeff_X_pow]
    exact if_congr eq_comm rfl rfl)

/-- For the primes up to 10 there are three representations of 10 and none of 11. -/
theorem representations_example :
    representations {2, 3, 5, 7} {2, 3, 5, 7} 10 = 3 ∧
      representations {2, 3, 5, 7} {2, 3, 5, 7} 11 = 0 := by
  decide

end AdditiveNumberTheory
end Path
end ComputationalPaths
