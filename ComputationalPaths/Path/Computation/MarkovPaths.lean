/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Markov Chains as Path Systems

This module formalizes finite Markov chains with rational transition
probabilities. The Chapman-Kolmogorov equation and the equation of a stationary
distribution are computational paths between probabilities.

## Key Results

- `chapmanKolmogorov`: the probabilities for `m + n` steps
- `stochastic_pow`: the powers of a stochastic matrix are stochastic
- `Distribution`, `Stationary`: probability distributions, and those that a step doesn't change
- `zero_not_stationary`: the zero vector satisfies the equations and isn't a distribution
- `stationary_pow`: a stationary distribution is stationary for any number of steps
- `DetailedBalance.stationary`: detailed balance implies that a distribution is stationary
- `rotation_not_balanced`: the converse is false
- `absorbing_pow`: a chain doesn't leave an absorbing state
- `weather_stationary_unique`, `weather_convergence`: a chain on two states, its
  only stationary distribution, and the distance to it after `n` steps
- `exchange_not_convergent`: a periodic chain doesn't converge

## References

- Norris, "Markov Chains"
- Levin, Peres & Wilmer, "Markov Chains and Mixing Times"
-/

namespace ComputationalPaths
namespace Path
namespace Computation
namespace MarkovPaths

universe u

variable {S : Type u} [Fintype S]

/-! ## Transition matrices -/

/-- A stochastic matrix: the entries are not negative and every row has the sum 1. -/
structure Stochastic (P : Matrix S S Rat) : Prop where
  /-- The entries are not negative. -/
  nonneg : ∀ i j, 0 ≤ P i j
  /-- The rows have the sum 1. -/
  row_sum : ∀ i, ∑ j, P i j = 1

/-- The product of two stochastic matrices is stochastic. -/
theorem stochastic_mul {P Q : Matrix S S Rat} (hP : Stochastic P) (hQ : Stochastic Q) :
    Stochastic (P * Q) where
  nonneg := fun i j => by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hP.nonneg i k) (hQ.nonneg k j))
  row_sum := fun i => by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hQ.row_sum, mul_one, hP.row_sum]

section Powers

variable [DecidableEq S]

/-- The Chapman-Kolmogorov equation: to go from `i` to `j` in `m + n` steps, the chain is in some
state `k` after `m` steps. -/
noncomputable def chapmanKolmogorov (P : Matrix S S Rat) (m n : Nat) (i j : S) :
    Path ((P ^ (m + n)) i j) (∑ k, (P ^ m) i k * (P ^ n) k j) :=
  Path.stepChain (by rw [pow_add, Matrix.mul_apply])

/-- The powers of a stochastic matrix are stochastic. -/
theorem stochastic_pow {P : Matrix S S Rat} (hP : Stochastic P) (n : Nat) :
    Stochastic (P ^ n) := by
  induction n with
  | zero =>
      rw [pow_zero]
      refine ⟨fun i j => ?_, fun i => ?_⟩
      · rw [Matrix.one_apply]
        split_ifs <;> norm_num
      · simp [Matrix.one_apply]
  | succ n ih =>
      rw [pow_succ]
      exact stochastic_mul ih hP

end Powers

/-! ## Stationary distributions -/

/-- A probability distribution: the entries are not negative and have the sum 1. -/
structure Distribution (π : S → Rat) : Prop where
  /-- The entries are not negative. -/
  nonneg : ∀ i, 0 ≤ π i
  /-- The sum is 1. -/
  sum_one : ∑ i, π i = 1

/-- A probability distribution that one step doesn't change. -/
structure Stationary (P : Matrix S S Rat) (π : S → Rat) where
  /-- It is a probability distribution. -/
  distribution : Distribution π
  /-- The probability of `j` after one step. -/
  step : ∀ j, Path (∑ i, π i * P i j) (π j)

/-- The zero vector satisfies the equations for every matrix, and it isn't a stationary
distribution. -/
theorem zero_not_stationary (P : Matrix S S Rat) :
    (∀ j, ∑ i, (0 : S → Rat) i * P i j = (0 : S → Rat) j) ∧ IsEmpty (Stationary P 0) := by
  refine ⟨fun j => by simp, ⟨fun h => ?_⟩⟩
  have h1 := h.distribution.sum_one
  simp at h1

/-- A stationary distribution doesn't change in any number of steps. -/
noncomputable def stationary_pow [DecidableEq S] {P : Matrix S S Rat} {π : S →
    Rat} (h : Stationary P π)
    (n : Nat) : Stationary (P ^ n) π where
  distribution := h.distribution
  step := fun j => Path.stepChain (by
    induction n generalizing j with
    | zero => simp [Matrix.one_apply]
    | succ n ih =>
        have h1 : ∀ i, π i * (P ^ (n + 1)) i j = ∑ k, π i * (P ^ n) i k * P k j := fun i => by
          rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => (mul_assoc _ _ _).symm)
        simp only [h1]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, ih]
        exact (h.step j).toEq)

/-- Detailed balance: the flow from `i` to `j` is equal to the flow back. -/
structure DetailedBalance (P : Matrix S S Rat) (π : S → Rat) where
  /-- The two flows. -/
  balance : ∀ i j, Path (π i * P i j) (π j * P j i)

/-- Detailed balance implies that a probability distribution is stationary. -/
noncomputable def DetailedBalance.stationary {P : Matrix S S Rat} {π : S → Rat}
    (h : DetailedBalance P π) (hP : Stochastic P) (hπ : Distribution π) : Stationary P π where
  distribution := hπ
  step := fun j => Path.stepChain (by
    simp only [fun i => (h.balance i j).toEq]
    rw [← Finset.mul_sum, hP.row_sum, mul_one])

/-! ## Absorbing states -/

/-- A state that the chain doesn't leave in one step isn't left in any number of steps. -/
theorem absorbing_pow [DecidableEq S] {P : Matrix S S Rat} (hP : Stochastic P) (a : S)
    (ha : P a a = 1)
    (n : Nat) (j : S) : (P ^ n) a j = if j = a then 1 else 0 := by
  have h0 : ∀ j, j ≠ a → P a j = 0 := by
    intro j hj
    have h1 := hP.row_sum a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ha] at h1
    have h2 : ∑ j ∈ Finset.univ.erase a, P a j = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hP.nonneg a i)).1 h2 j
      (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  induction n with
  | zero =>
      rw [pow_zero, Matrix.one_apply]
      exact if_congr eq_comm rfl rfl
  | succ n ih =>
      rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single a]
      · rw [ha, one_mul, ih]
      · intro k _ hk
        rw [h0 k hk, zero_mul]
      · exact fun h => absurd (Finset.mem_univ a) h

/-! ## A chain on two states -/

/-- The weather: after a dry day the chance of rain is one half, and it never rains on two days
in succession. -/
def weather : Matrix (Fin 2) (Fin 2) Rat := !![1 / 2, 1 / 2; 1, 0]

/-- The matrix is stochastic. -/
theorem weather_stochastic : Stochastic weather := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [weather]
  · fin_cases i
    · simp [weather, Fin.sum_univ_two]
      norm_num
    · simp [weather, Fin.sum_univ_two]

/-- Two of three days are dry: this is the only stationary distribution. -/
theorem weather_stationary_unique (π : Fin 2 → Rat) :
    Nonempty (Stationary weather π) ↔ π 0 = 2 / 3 ∧ π 1 = 1 / 3 := by
  constructor
  · rintro ⟨h⟩
    have h1 := h.distribution.sum_one
    rw [Fin.sum_univ_two] at h1
    have h2 := (h.step 1).toEq
    rw [Fin.sum_univ_two] at h2
    simp only [weather, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    constructor <;> linarith
  · rintro ⟨h2, h3⟩
    refine ⟨⟨⟨fun i => ?_, ?_⟩, fun j => Path.stepChain ?_⟩⟩
    · fin_cases i <;> norm_num [h2, h3]
    · rw [Fin.sum_univ_two, h2, h3]
      norm_num
    rw [Fin.sum_univ_two, h2, h3]
    fin_cases j
    · simp only [weather]
      norm_num [h2]
    · simp only [weather]
      norm_num [h3]

/-- The probability of a dry day `n` days after a dry day and after a rainy day.  Both converge
to 2/3. -/
theorem weather_convergence (n : Nat) :
    (weather ^ n) 0 0 = 2 / 3 + 1 / 3 * (-1 / 2) ^ n ∧
      (weather ^ n) 1 0 = 2 / 3 - 2 / 3 * (-1 / 2) ^ n := by
  induction n with
  | zero =>
      rw [pow_zero]
      constructor <;> norm_num [Matrix.one_apply]
  | succ n ih =>
      rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
        ih.1, ih.2]
      simp only [weather, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val', Matrix.cons_val_fin_one]
      constructor <;> ring

/-! ## Chains without convergence and without balance -/

/-- The chain that exchanges two states. -/
def exchange : Matrix (Fin 2) (Fin 2) Rat := !![0, 1; 1, 0]

/-- It doesn't converge: the probability of a return is 1 after an even number of steps and 0
after an odd number. -/
theorem exchange_not_convergent (n : Nat) :
    (exchange ^ (2 * n)) 0 0 = 1 ∧ (exchange ^ (2 * n + 1)) 0 0 = 0 := by
  have h : exchange ^ 2 = 1 := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [exchange]
  rw [pow_succ, pow_mul, h, one_pow, one_mul]
  exact ⟨rfl, rfl⟩

/-- The rotation of three states. -/
def rotation : Matrix (Fin 3) (Fin 3) Rat := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

/-- The uniform distribution is stationary for it, without detailed balance. -/
theorem rotation_not_balanced :
    Nonempty (Stationary rotation (fun _ => 1 / 3)) ∧
      IsEmpty (DetailedBalance rotation (fun _ => 1 / 3)) := by
  refine ⟨⟨⟨⟨fun _ => by norm_num, ?_⟩, fun j => Path.stepChain ?_⟩⟩, ⟨fun h => ?_⟩⟩
  · rw [Fin.sum_univ_three]
    norm_num
  · rw [Fin.sum_univ_three]
    fin_cases j <;> simp [rotation]
  · have h1 := (h.balance 0 1).toEq
    simp [rotation] at h1

end MarkovPaths
end Computation
end Path
end ComputationalPaths
