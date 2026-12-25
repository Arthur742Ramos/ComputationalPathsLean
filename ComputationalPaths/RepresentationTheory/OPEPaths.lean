/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# OPE paths for vertex algebras

A vertex algebra over the integers is an abelian group with products `a₍ₙ₎ b` for all integers `n`,
which are the coefficients of the field `Y(a, z) b = ∑ a₍ₙ₎ b z⁻ⁿ⁻¹`, and with a vacuum. For each
pair the products are zero for large `n`. The laws are those of the vacuum, which is the identity
for the product with `n = -1`, and the identity of Borcherds. They are recorded with
computational `Path`s, together with rewrite-equivalence consequences.

The product isn't associative in the sense of `a₍ₘ₎ (b₍ₙ₎ c) = (a₍ₘ₎ b)₍ₙ₎ c`. The correct formula
for the right side is a sum (`OPEData.assoc`), and so is that for a commutator
(`OPEData.commutator_formula`).

## Key Results

- `OPEData.commutator_formula`, `OPEData.iterate_formula`: two cases of the identity of Borcherds
- `OPEData.current_commutator`: if `a₍₁₎ a` is the vacuum and the other `a₍ₙ₎ a` with `n ≥ 0` are
  zero, then `[a₍ₘ₎, a₍ₖ₎] = m` for `m + k = 0`, and `0` otherwise: the Heisenberg relations
- `OPEData.current_square`, `OPEData.not_associative`: for such an element `(a₍₋₁₎ a)₍₁₎ a = 2 a`,
  while `a₍₋₁₎ (a₍₁₎ a) = a`
- `ringOPEData`: a commutative ring, with the product of the ring for `n = -1`. This example has no
  products with `n ≥ 0`. The Heisenberg vertex algebra, which has an element as above, isn't
  constructed here

## References

- Borcherds, "Vertex algebras, Kac-Moody algebras, and the Monster"
- Kac, "Vertex Algebras for Beginners", Section 4.8
- Lepowsky and Li, "Introduction to Vertex Operator Algebras and Their Representations",
  Chapter 3
-/

namespace ComputationalPaths
namespace VertexAlgebra

open Path

universe u

/-! ## Signs and binomial coefficients -/

/-- The sign `(-1)ⁿ` of an integer `n`. -/
def sign (n : Int) : Int := if Even n then 1 else -1

/-- The binomial coefficient `m (m - 1) ⋯ (m - j + 1) / j!` of an integer `m`. For a negative upper
entry `-1 - p` it is `(-1)ʲ (p + j choose j)`. -/
def binomial : Int → Nat → Int
  | .ofNat m, j => m.choose j
  | .negSucc p, j => (-1) ^ j * (p + j).choose j

theorem binomial_natCast (m j : Nat) : binomial (m : Int) j = m.choose j := rfl

theorem binomial_neg (p j : Nat) : binomial (-1 - (p : Int)) j = (-1) ^ j * (p + j).choose j := by
  rw [show -1 - (p : Int) = Int.negSucc p by omega]
  rfl

theorem binomial_zero (m : Int) : binomial m 0 = 1 := by
  cases m with
  | ofNat m => exact _root_.congrArg Nat.cast (Nat.choose_zero_right m)
  | negSucc p =>
    show (-1) ^ 0 * ((p + 0).choose 0 : Int) = 1
    rw [Nat.choose_zero_right]
    rfl

theorem binomial_one (m : Int) : binomial m 1 = m := by
  cases m with
  | ofNat m => exact _root_.congrArg Nat.cast (Nat.choose_one_right m)
  | negSucc p =>
    show (-1) ^ 1 * ((p + 1).choose 1 : Int) = _
    rw [Nat.choose_one_right]
    omega

theorem sign_natCast (n : Nat) : sign (n : Int) = (-1) ^ n := by
  unfold sign
  by_cases h : Even n
  · rw [if_pos ((Int.even_coe_nat n).2 h), h.neg_one_pow]
  · rw [if_neg fun h' => h ((Int.even_coe_nat n).1 h'), (Nat.not_even_iff_odd.1 h).neg_one_pow]

theorem sign_neg_succ (n : Nat) : sign (-1 - (n : Int)) = -(-1) ^ n := by
  rw [← sign_natCast]
  have h : Even (-1 - (n : Int)) ↔ ¬ Even (n : Int) := by
    rw [Int.even_iff, Int.even_iff]
    omega
  unfold sign
  by_cases h1 : Even (n : Int)
  · rw [if_neg (fun h2 => h.1 h2 h1), if_pos h1]
  · rw [if_pos (h.2 h1), if_neg h1, neg_neg]

/-- Carrier for vertex-algebra data: an abelian group with a chosen element. -/
structure VertexAlgebraData where
  /-- State space. -/
  State : Type u
  [group : AddCommGroup State]
  /-- Vacuum state. -/
  vacuum : State

attribute [instance] VertexAlgebraData.group

/-- The products of a vertex algebra. `coeff a b n` is `a₍ₙ₎ b`. In the identity of Borcherds the
sums over `j ≥ 0` are finite, because the products vanish for large `n`. They are written up to any
bound `N` from which on all products that occur are zero. -/
structure OPEData (V : VertexAlgebraData.{u}) where
  /-- The product `a₍ₙ₎ b`. -/
  coeff : V.State → V.State → Int → V.State
  /-- The products are additive in both factors. -/
  addLeftPath : ∀ (a a' b : V.State) (n : Int),
    Path (coeff (a + a') b n) (coeff a b n + coeff a' b n)
  addRightPath : ∀ (a b b' : V.State) (n : Int),
    Path (coeff a (b + b') n) (coeff a b n + coeff a b' n)
  /-- For each pair the products vanish for large `n`. -/
  truncation : ∀ a b : V.State, ∃ N : Nat, ∀ n : Int, N ≤ n → coeff a b n = 0
  /-- The vacuum acts as the identity at mode `-1`, and as zero at the other modes. -/
  vacuum_left : ∀ a : V.State, Path (coeff V.vacuum a (-1)) a
  vacuum_left_other : ∀ (a : V.State) (n : Int), n ≠ -1 → Path (coeff V.vacuum a n) 0
  /-- Every state is created from the vacuum. -/
  vacuum_right : ∀ a : V.State, Path (coeff a V.vacuum (-1)) a
  vacuum_right_nonneg : ∀ (a : V.State) (n : Int), 0 ≤ n → Path (coeff a V.vacuum n) 0
  /-- The identity of Borcherds. -/
  borcherds : ∀ (a b c : V.State) (m n k : Int) (N : Nat),
    (∀ j : Nat, N ≤ j → coeff a b (n + j) = 0) → (∀ j : Nat, N ≤ j → coeff b c (k + j) = 0) →
    (∀ j : Nat, N ≤ j → coeff a c (m + j) = 0) →
    Path
      (∑ j ∈ Finset.range N, binomial m j • coeff (coeff a b (n + j)) c (m + k - j))
      (∑ j ∈ Finset.range N, (sign j * binomial n j) •
        (coeff a (coeff b c (k + j)) (m + n - j) -
          sign n • coeff b (coeff a c (m + j)) (n + k - j)))

namespace OPEData

variable {V : VertexAlgebraData.{u}} (O : OPEData V)

theorem coeff_zero_left (b : V.State) (n : Int) : O.coeff 0 b n = 0 := by
  have h := (O.addLeftPath 0 0 b n).toEq
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem coeff_zero_right (a : V.State) (n : Int) : O.coeff a 0 n = 0 := by
  have h := (O.addRightPath a 0 0 n).toEq
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- A bound from which on the products `a₍ₙ₊ⱼ₎ b` vanish. -/
theorem exists_bound (a b : V.State) (n : Int) :
    ∃ N : Nat, ∀ j : Nat, N ≤ j → O.coeff a b (n + j) = 0 := by
  obtain ⟨N, hN⟩ := O.truncation a b
  exact ⟨((N : Int) - n).toNat, fun j hj => hN _ (by omega)⟩

/-- The commutator formula: `[a₍ₘ₎, b₍ₖ₎] c = ∑ⱼ (m choose j) (a₍ⱼ₎ b)₍ₘ₊ₖ₋ⱼ₎ c`. This is the identity
of Borcherds for `n = 0`. -/
theorem commutator_formula (a b c : V.State) (m k : Int) (N : Nat)
    (h : ∀ j : Nat, N ≤ j → O.coeff a b j = 0) :
    O.coeff a (O.coeff b c k) m - O.coeff b (O.coeff a c m) k =
      ∑ j ∈ Finset.range N, binomial m j • O.coeff (O.coeff a b j) c (m + k - j) := by
  obtain ⟨N₁, h₁⟩ := O.exists_bound b c k
  obtain ⟨N₂, h₂⟩ := O.exists_bound a c m
  have h3 := (O.borcherds a b c m 0 k (N + N₁ + N₂ + 1)
    (fun j hj => by rw [zero_add]; exact h j (by omega)) (fun j hj => h₁ j (by omega))
    (fun j hj => h₂ j (by omega))).toEq
  have h4 : ∑ j ∈ Finset.range (N + N₁ + N₂ + 1),
      binomial m j • O.coeff (O.coeff a b (0 + j)) c (m + k - j) =
      ∑ j ∈ Finset.range N, binomial m j • O.coeff (O.coeff a b j) c (m + k - j) := by
    simp only [zero_add]
    refine (Finset.sum_subset (fun j hj => ?_) fun j _ hj => ?_).symm
    · rw [Finset.mem_range] at hj ⊢
      omega
    · rw [Finset.mem_range] at hj
      rw [h j (by omega), O.coeff_zero_left, smul_zero]
  rw [h4] at h3
  rw [h3, Finset.sum_eq_single 0]
  · have h5 : sign 0 = 1 := by decide
    have h6 : binomial 0 0 = 1 := by decide
    show _ = (sign 0 * binomial 0 0) • (O.coeff a (O.coeff b c (k + (0 : Nat)))
      (m + 0 - (0 : Nat)) -
      sign 0 • O.coeff b (O.coeff a c (m + (0 : Nat))) (0 + k - (0 : Nat)))
    rw [h5, h6, mul_one, one_smul, one_smul]
    simp only [Nat.cast_zero, add_zero, sub_zero, zero_add]
  · intro j _ hj
    have h5 : binomial 0 j = 0 := by
      have h6 : binomial ((0 : Nat) : Int) j = 0 := by
        rw [binomial_natCast, Nat.choose_eq_zero_of_lt (by omega)]
        rfl
      exact h6
    rw [h5, mul_zero, zero_smul]
  · intro h5
    exact absurd (Finset.mem_range.2 (by omega)) h5

/-- The sum over `j < N` that expresses `(a₍ₘ₎ b)₍ₙ₎ c` by products of products with `c`. -/
def iterateSum (a b c : V.State) (m n : Int) (N : Nat) : V.State :=
  ∑ j ∈ Finset.range N, (sign j * binomial m j) •
    (O.coeff a (O.coeff b c (n + j)) (m - j) -
      sign m • O.coeff b (O.coeff a c j) (m + n - j))

/-- The iterate formula, which takes the place of an associative law. It is the identity of
Borcherds for `m = 0`. -/
theorem iterate_formula (a b c : V.State) (m n : Int) (N : Nat)
    (h₁ : ∀ j : Nat, N ≤ j → O.coeff b c (n + j) = 0)
    (h₂ : ∀ j : Nat, N ≤ j → O.coeff a c j = 0) :
    O.coeff (O.coeff a b m) c n = O.iterateSum a b c m n N := by
  obtain ⟨N₀, h₀⟩ := O.exists_bound a b m
  have h3 := (O.borcherds a b c 0 m n (N + N₀ + 1) (fun j hj => h₀ j (by omega))
    (fun j hj => h₁ j (by omega))
    (fun j hj => by rw [zero_add]; exact h₂ j (by omega))).toEq
  have h4 : ∑ j ∈ Finset.range (N + N₀ + 1), (sign j * binomial m j) •
      (O.coeff a (O.coeff b c (n + j)) (0 + m - j) -
        sign m • O.coeff b (O.coeff a c (0 + j)) (m + n - j)) = O.iterateSum a b c m n N := by
    simp only [zero_add]
    refine (Finset.sum_subset (fun j hj => ?_) fun j _ hj => ?_).symm
    · rw [Finset.mem_range] at hj ⊢
      omega
    · rw [Finset.mem_range] at hj
      rw [h₁ j (by omega), h₂ j (by omega), O.coeff_zero_right, O.coeff_zero_right, smul_zero,
        sub_zero, smul_zero]
  rw [h4] at h3
  rw [← h3, Finset.sum_eq_single 0]
  · rw [binomial_zero, one_smul]
    simp only [Nat.cast_zero, add_zero, sub_zero, zero_add]
  · intro j _ hj
    have h5 : binomial ((0 : Nat) : Int) j = 0 := by
      rw [binomial_natCast, Nat.choose_eq_zero_of_lt (by omega)]
      rfl
    rw [show binomial 0 j = 0 from h5, zero_smul]
  · intro h5
    exact absurd (Finset.mem_range.2 (by omega)) h5

/-- A bound for the sum in the iterate formula. -/
theorem exists_iterate_bound (a b c : V.State) (n : Int) : ∃ N : Nat,
    (∀ j : Nat, N ≤ j → O.coeff b c (n + j) = 0) ∧ ∀ j : Nat, N ≤ j → O.coeff a c j = 0 := by
  obtain ⟨N₁, h₁⟩ := O.exists_bound b c n
  obtain ⟨N₂, h₂⟩ := O.truncation a c
  exact ⟨N₁ + N₂, fun j hj => h₁ j (by omega), fun j hj => h₂ j (by omega)⟩

/-- The right side of the iterate formula, with a bound chosen by `exists_iterate_bound`. By
`iterate_formula` any other bound gives the same element. -/
noncomputable def iterate (a b c : V.State) (m n : Int) : V.State :=
  O.iterateSum a b c m n (O.exists_iterate_bound a b c n).choose

/-- The iterate formula as a path from `(a₍ₘ₎ b)₍ₙ₎ c`. -/
noncomputable def assoc (a b c : V.State) (m n : Int) :
    Path (O.coeff (O.coeff a b m) c n) (O.iterate a b c m n) :=
  Path.stepChain (O.iterate_formula a b c m n _ (O.exists_iterate_bound a b c n).choose_spec.1
    (O.exists_iterate_bound a b c n).choose_spec.2)

/-! ### An element with the relations of the Heisenberg algebra -/

section Current

variable {a : V.State} (h1 : O.coeff a a 1 = V.vacuum)
  (h0 : ∀ j : Nat, j ≠ 1 → O.coeff a a j = 0)

include h1 h0

/-- The modes of such an element satisfy the relations of the Heisenberg algebra. -/
theorem current_commutator (c : V.State) (m k : Int) :
    O.coeff a (O.coeff a c k) m - O.coeff a (O.coeff a c m) k =
      if m + k = 0 then m • c else 0 := by
  rw [O.commutator_formula a a c m k 2 (fun j hj => h0 j (by omega)), Finset.sum_range_succ,
    Finset.sum_range_one, h0 0 (by decide), O.coeff_zero_left, smul_zero, zero_add, binomial_one,
    show O.coeff a a ((1 : Nat) : Int) = V.vacuum from h1]
  by_cases h : m + k = 0
  · rw [if_pos h, h]
    exact _root_.congrArg _ (O.vacuum_left c).toEq
  · rw [if_neg h, (O.vacuum_left_other c _ (by omega)).toEq, smul_zero]

/-- For such an element `(a₍₋₁₎ a)₍₁₎ a = 2 a`. -/
theorem current_square : O.coeff (O.coeff a a (-1)) a 1 = a + a := by
  have h2 : ∀ j : Nat, O.coeff a a (1 + ((j + 1 : Nat) : Int)) = 0 := fun j => by
    have h := h0 (j + 2) (by omega)
    rwa [show ((j + 2 : Nat) : Int) = 1 + ((j + 1 : Nat) : Int) by omega] at h
  rw [O.iterate_formula a a a (-1) 1 2
    (fun j hj => by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact h2 i)
    (fun j hj => h0 j (by omega)), iterateSum, Finset.sum_range_succ, Finset.sum_range_one,
    h2 0, h0 0 (by decide), O.coeff_zero_right, O.coeff_zero_right,
    show O.coeff a a (1 + ((0 : Nat) : Int)) = V.vacuum from h1,
    show O.coeff a a ((1 : Nat) : Int) = V.vacuum from h1,
    show (sign ((0 : Nat) : Int) * binomial (-1) 0) = 1 by decide,
    show (sign ((1 : Nat) : Int) * binomial (-1) 1) = 1 by decide,
    show sign (-1) = -1 by decide]
  have h3 : O.coeff a V.vacuum (-1 - ((0 : Nat) : Int)) = a := (O.vacuum_right a).toEq
  have h4 : O.coeff a V.vacuum (-1 + 1 - ((1 : Nat) : Int)) = a := (O.vacuum_right a).toEq
  rw [h3, h4]
  simp

/-- So the rule `a₍ₘ₎ (b₍ₙ₎ c) = (a₍ₘ₎ b)₍ₙ₎ c` fails, unless `a = 0`. -/
theorem not_associative (ha : a ≠ 0) :
    ¬ ∀ (b c d : V.State) (m n : Int),
      O.coeff b (O.coeff c d n) m = O.coeff (O.coeff b c m) d n := by
  intro h
  have h2 := h a a a (-1) 1
  rw [h1, (O.vacuum_right a).toEq, O.current_square h1 h0] at h2
  exact ha (left_eq_add.1 h2)

end Current

/-- Associator with two explicit right-unit insertions (left-associated form). -/
noncomputable def assocWithUnitsLeft (a b c : V.State) (m n : Int) :
    Path (O.coeff (O.coeff a b m) c n) (O.iterate a b c m n) :=
  Path.trans (Path.trans (O.assoc a b c m n) (Path.refl _)) (Path.refl _)

/-- Associator with two explicit right-unit insertions (right-associated form). -/
noncomputable def assocWithUnitsRight (a b c : V.State) (m n : Int) :
    Path (O.coeff (O.coeff a b m) c n) (O.iterate a b c m n) :=
  Path.trans (O.assoc a b c m n) (Path.trans (Path.refl _) (Path.refl _))

/-- Reassociating the unit-extended associator is a primitive rewrite step. -/
noncomputable def assocWithUnitsStep (a b c : V.State) (m n : Int) :
    Path.Step (O.assocWithUnitsLeft a b c m n) (O.assocWithUnitsRight a b c m n) := by
  simpa [assocWithUnitsLeft, assocWithUnitsRight] using
    (Path.Step.trans_assoc
      (O.assoc a b c m n)
      (Path.refl (O.iterate a b c m n))
      (Path.refl (O.iterate a b c m n)))

/-- Reassociating the unit-extended associator as rewrite equivalence. -/
noncomputable def assocWithUnitsRwEq (a b c : V.State) (m n : Int) :
    RwEq (O.assocWithUnitsLeft a b c m n) (O.assocWithUnitsRight a b c m n) :=
  rweq_of_step (O.assocWithUnitsStep a b c m n)

/-- Associator followed by its inverse contracts to reflexivity. -/
noncomputable def assocCancelRightRwEq (a b c : V.State) (m n : Int) :
    RwEq
      (Path.trans (O.assoc a b c m n) (Path.symm (O.assoc a b c m n)))
      (Path.refl (O.coeff (O.coeff a b m) c n)) :=
  rweq_cmpA_inv_right (O.assoc a b c m n)

/-- Inverse associator followed by associator contracts to reflexivity. -/
noncomputable def assocCancelLeftRwEq (a b c : V.State) (m n : Int) :
    RwEq
      (Path.trans (Path.symm (O.assoc a b c m n)) (O.assoc a b c m n))
      (Path.refl (O.iterate a b c m n)) :=
  rweq_cmpA_inv_left (O.assoc a b c m n)

/-- Left-unit insertion on the vacuum path normalizes by rewrite. -/
noncomputable def vacuumLeftUnitRwEq (a : V.State) :
    RwEq
      (Path.trans (Path.refl (O.coeff V.vacuum a (-1))) (O.vacuum_left a))
      (O.vacuum_left a) :=
  rweq_cmpA_refl_left (O.vacuum_left a)

/-- Right-unit insertion on the vacuum path normalizes by rewrite. -/
noncomputable def vacuumRightUnitRwEq (a : V.State) :
    RwEq
      (Path.trans (O.vacuum_left a) (Path.refl a))
      (O.vacuum_left a) :=
  rweq_cmpA_refl_right (O.vacuum_left a)

/-- Vacuum insertion path contracts with its inverse by rewrite normalization. -/
noncomputable def vacuumCancelRwEq (a : V.State) :
    RwEq
      (Path.trans (O.vacuum_left a) (Path.symm (O.vacuum_left a)))
      (Path.refl (O.coeff V.vacuum a (-1))) :=
  rweq_cmpA_inv_right (O.vacuum_left a)

end OPEData

/-- The zero group as vertex-algebra data. -/
noncomputable def unitVertexAlgebraData : VertexAlgebraData.{u} where
  State := PUnit
  vacuum := PUnit.unit

/-- The products on the zero group. -/
noncomputable def unitOPEData : OPEData unitVertexAlgebraData.{u} where
  coeff := fun _ _ _ => PUnit.unit
  addLeftPath := fun _ _ _ _ => Path.refl _
  addRightPath := fun _ _ _ _ => Path.refl _
  truncation := fun _ _ => ⟨0, fun _ _ => rfl⟩
  vacuum_left := fun _ => Path.refl _
  vacuum_left_other := fun _ _ _ => Path.refl _
  vacuum_right := fun _ => Path.refl _
  vacuum_right_nonneg := fun _ _ _ => Path.refl _
  borcherds := fun _ _ _ _ _ _ _ _ _ _ => Path.stepChain rfl

/-! ## Commutative rings -/

section CommutativeRing

/-- The scalar identity behind the identity of Borcherds for a commutative ring. The three terms
belong to the values of `j` for which the products have the mode `-1`. -/
theorem binomial_exchange (m n k : Int) (h : m + n + k = -2) :
    (if n ≤ -1 then binomial m (-1 - n).toNat else 0) =
      (if k ≤ -1 then sign (-1 - k).toNat * binomial n (-1 - k).toNat else 0) -
        if m ≤ -1 then sign (-1 - m).toNat * binomial n (-1 - m).toNat * sign n else 0 := by
  by_cases hn : n ≤ -1
  · obtain ⟨p, rfl⟩ : ∃ p : Nat, n = -1 - p := ⟨(-1 - n).toNat, by omega⟩
    rw [if_pos hn, show (-1 - (-1 - (p : Int))).toNat = p by omega]
    by_cases hm : m ≤ -1
    · obtain ⟨r, rfl⟩ : ∃ r : Nat, m = -1 - r := ⟨(-1 - m).toNat, by omega⟩
      rw [if_neg (by omega), if_pos hm, show (-1 - (-1 - (r : Int))).toNat = r by omega,
        binomial_neg, binomial_neg, sign_natCast, sign_neg_succ, Nat.add_comm p r,
        Nat.choose_symm_add]
      have h1 : ((-1 : Int) ^ r) * (-1) ^ r = 1 := by
        rw [← mul_pow]
        simp
      linear_combination (-(-1 : Int) ^ p * ((r + p).choose p : Int)) * h1
    · obtain ⟨m, rfl⟩ : ∃ q : Nat, m = q := ⟨m.toNat, by omega⟩
      rw [if_neg hm, sub_zero, binomial_natCast]
      by_cases hk : k ≤ -1
      · obtain ⟨q, rfl⟩ : ∃ q : Nat, k = -1 - q := ⟨(-1 - k).toNat, by omega⟩
        obtain rfl : m = p + q := by omega
        rw [if_pos hk, show (-1 - (-1 - (q : Int))).toNat = q by omega, binomial_neg,
          sign_natCast, ← mul_assoc, ← mul_pow, Nat.choose_symm_add]
        simp
      · rw [if_neg hk, Nat.choose_eq_zero_of_lt (by omega)]
        rfl
  · obtain ⟨n, rfl⟩ : ∃ q : Nat, n = q := ⟨n.toNat, by omega⟩
    rw [if_neg hn]
    by_cases hk : k ≤ -1
    · obtain ⟨q, rfl⟩ : ∃ q : Nat, k = -1 - q := ⟨(-1 - k).toNat, by omega⟩
      rw [if_pos hk, show (-1 - (-1 - (q : Int))).toNat = q by omega]
      by_cases hm : m ≤ -1
      · obtain ⟨r, rfl⟩ : ∃ r : Nat, m = -1 - r := ⟨(-1 - m).toNat, by omega⟩
        obtain rfl : n = q + r := by omega
        rw [if_pos hm, show (-1 - (-1 - (r : Int))).toNat = r by omega, binomial_natCast,
          binomial_natCast, sign_natCast, sign_natCast, sign_natCast, Nat.choose_symm_add, pow_add]
        have h1 : ((-1 : Int) ^ r) * (-1) ^ r = 1 := by
          rw [← mul_pow]
          simp
        linear_combination ((-1 : Int) ^ q * ((q + r).choose r : Int)) * h1
      · rw [if_neg hm, binomial_natCast, Nat.choose_eq_zero_of_lt (by omega)]
        simp
    · rw [if_neg hk, if_pos (by omega), binomial_natCast, Nat.choose_eq_zero_of_lt (by omega)]
      simp

variable (R : Type u) [CommRing R]

/-- A commutative ring with its unit as vacuum. -/
noncomputable def ringVertexAlgebraData : VertexAlgebraData.{u} where
  State := R
  vacuum := 1

/-- The product `a₍ₙ₎ b`: the product of the ring for `n = -1`, and zero otherwise. -/
def ringCoeff (a b : R) (n : Int) : R := if n = -1 then a * b else 0

variable {R}

theorem ringCoeff_self (a b : R) : ringCoeff R a b (-1) = a * b := if_pos rfl

theorem ringCoeff_of_ne (a b : R) {n : Int} (h : n ≠ -1) : ringCoeff R a b n = 0 := if_neg h

/-- A sum of twofold products in which the inner one has the mode `i + j` and the outer one the
mode `l - j` has one term that isn't zero, for `j = -1 - i`. -/
theorem ringCoeff_sum (f : Nat → Int) (g : R → Int → R) (x y : R) (i l : Int) (N : Nat)
    (h0 : ∀ n, g 0 n = 0) (h1 : ∀ z n, n ≠ -1 → g z n = 0)
    (hN : ∀ j : Nat, N ≤ j → ringCoeff R x y (i + j) = 0) :
    ∑ j ∈ Finset.range N, f j • g (ringCoeff R x y (i + j)) (l - j) =
      if i + l = -2 then (if i ≤ -1 then f (-1 - i).toNat else 0) • g (x * y) (-1) else 0 := by
  by_cases hi : i ≤ -1
  · obtain ⟨p, rfl⟩ : ∃ p : Nat, i = -1 - p := ⟨(-1 - i).toNat, by omega⟩
    rw [if_pos hi, show (-1 - (-1 - (p : Int))).toNat = p by omega, Finset.sum_eq_single p]
    · rw [show -1 - (p : Int) + p = -1 by omega, ringCoeff_self]
      by_cases hl : -1 - (p : Int) + l = -2
      · rw [if_pos hl, show l - (p : Int) = -1 by omega]
      · rw [if_neg hl, h1 _ _ (by omega), smul_zero]
    · intro j _ hj
      rw [ringCoeff_of_ne _ _ (by omega), h0, smul_zero]
    · intro hp
      have h2 := hN p (by simpa using hp)
      rw [h2, h0, smul_zero]
  · rw [if_neg hi, zero_smul, ite_self]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ringCoeff_of_ne _ _ (by omega), h0, smul_zero]

/-- The products of a commutative ring satisfy the identity of Borcherds. -/
theorem ringCoeff_borcherds (a b c : R) (m n k : Int) (N : Nat)
    (h1 : ∀ j : Nat, N ≤ j → ringCoeff R a b (n + j) = 0)
    (h2 : ∀ j : Nat, N ≤ j → ringCoeff R b c (k + j) = 0)
    (h3 : ∀ j : Nat, N ≤ j → ringCoeff R a c (m + j) = 0) :
    ∑ j ∈ Finset.range N, binomial m j • ringCoeff R (ringCoeff R a b (n + j)) c (m + k - j) =
      ∑ j ∈ Finset.range N, (sign j * binomial n j) •
        (ringCoeff R a (ringCoeff R b c (k + j)) (m + n - j) -
          sign n • ringCoeff R b (ringCoeff R a c (m + j)) (n + k - j)) := by
  have hl : ∀ (x : R) (l : Int), ringCoeff R 0 x l = 0 := fun x l => by
    unfold ringCoeff
    rw [zero_mul, ite_self]
  have hr : ∀ (x : R) (l : Int), ringCoeff R x 0 l = 0 := fun x l => by
    unfold ringCoeff
    rw [mul_zero, ite_self]
  have e1 := ringCoeff_sum (binomial m) (fun z => ringCoeff R z c) a b n (m + k) N (hl c)
    (fun z _ h => ringCoeff_of_ne z c h) h1
  have e2 := ringCoeff_sum (fun j => sign j * binomial n j) (ringCoeff R a) b c k (m + n) N (hr a)
    (fun z _ h => ringCoeff_of_ne a z h) h2
  have e3 := ringCoeff_sum (fun j => sign j * binomial n j * sign n) (ringCoeff R b) a c m (n + k) N
    (hr b) (fun z _ h => ringCoeff_of_ne b z h) h3
  have e4 : ∑ j ∈ Finset.range N, (sign j * binomial n j) •
        (ringCoeff R a (ringCoeff R b c (k + j)) (m + n - j) -
          sign n • ringCoeff R b (ringCoeff R a c (m + j)) (n + k - j)) =
      ∑ j ∈ Finset.range N, (sign j * binomial n j) •
          ringCoeff R a (ringCoeff R b c (k + j)) (m + n - j) -
        ∑ j ∈ Finset.range N, (sign j * binomial n j * sign n) •
          ringCoeff R b (ringCoeff R a c (m + j)) (n + k - j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_sub, mul_smul (sign j * binomial n j)]
  rw [e4]
  refine e1.trans (Eq.trans ?_ (_root_.congrArg₂ (· - ·) e2 e3).symm)
  by_cases h : m + n + k = -2
  · rw [if_pos (show n + (m + k) = -2 by omega), if_pos (show k + (m + n) = -2 by omega),
      if_pos (show m + (n + k) = -2 by omega), ringCoeff_self, ringCoeff_self,
      ringCoeff_self, binomial_exchange m n k h, sub_smul, mul_assoc a b c, mul_left_comm b a c]
  · rw [if_neg (show ¬ n + (m + k) = -2 by omega), if_neg (show ¬ k + (m + n) = -2 by omega),
      if_neg (show ¬ m + (n + k) = -2 by omega), sub_zero]

theorem ringCoeff_add_left (a a' b : R) (n : Int) :
    ringCoeff R (a + a') b n = ringCoeff R a b n + ringCoeff R a' b n := by
  by_cases h : n = -1
  · rw [h, ringCoeff_self, ringCoeff_self, ringCoeff_self, add_mul]
  · rw [ringCoeff_of_ne _ _ h, ringCoeff_of_ne _ _ h, ringCoeff_of_ne _ _ h, add_zero]

theorem ringCoeff_add_right (a b b' : R) (n : Int) :
    ringCoeff R a (b + b') n = ringCoeff R a b n + ringCoeff R a b' n := by
  by_cases h : n = -1
  · rw [h, ringCoeff_self, ringCoeff_self, ringCoeff_self, mul_add]
  · rw [ringCoeff_of_ne _ _ h, ringCoeff_of_ne _ _ h, ringCoeff_of_ne _ _ h, add_zero]

variable (R)

/-- A commutative ring as a vertex algebra. The translation operator is zero. -/
noncomputable def ringOPEData : OPEData (ringVertexAlgebraData R) where
  coeff := ringCoeff R
  addLeftPath := fun a a' b n => Path.stepChain (ringCoeff_add_left (R := R) a a' b n)
  addRightPath := fun a b b' n => Path.stepChain (ringCoeff_add_right (R := R) a b b' n)
  truncation := fun a b => ⟨0, fun n hn =>
    ringCoeff_of_ne (R := R) a b (by have h : (0 : Int) ≤ n := hn; omega)⟩
  vacuum_left := fun a =>
    Path.stepChain ((ringCoeff_self (R := R) 1 a).trans (one_mul (M := R) a))
  vacuum_left_other := fun a _ h => Path.stepChain (ringCoeff_of_ne (R := R) 1 a h)
  vacuum_right := fun a =>
    Path.stepChain ((ringCoeff_self (R := R) a 1).trans (mul_one (M := R) a))
  vacuum_right_nonneg := fun a _ _ => Path.stepChain (ringCoeff_of_ne (R := R) a 1 (by omega))
  borcherds := fun a b c m n k N h1 h2 h3 =>
    Path.stepChain (ringCoeff_borcherds (R := R) a b c m n k N h1 h2 h3)

end CommutativeRing

end VertexAlgebra
end ComputationalPaths
