/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Seeds and mutations

A seed is a skew-symmetric integer matrix with a variable for each index. The
mutation in the direction `k` changes the matrix by the rule of Fomin and Zelevinsky
and replaces the variable `x_k` by the exchange relation. The mutation of matrices is
an involution. It leaves a skew-symmetric matrix unchanged exactly if the column `k` is zero.
The variables here are values in a field, so the mutation of a seed
needs that `x_k` and the numerator of the exchange relation aren't zero. With these
hypotheses it is an involution as well.

## Key Results

- `mutateMatrix`: matrix mutation
- `mutateMatrix_skew`, `mutateMatrix_involutive`: it keeps skew-symmetry and is an involution
- `two_mul_mutateMatrix`: the formula as Fomin and Zelevinsky state it, with absolute values
- `mutateMatrix_eq_self_iff`: a skew-symmetric matrix is fixed by the mutation in the direction
  `k` exactly if `b_ik = 0` for all `i`
- `exchangePath`: the exchange relation
- `mutateVars_involutive`: the mutation of the variables is an involution if `x_k` and
  the numerator aren't zero
- `mutateVars_not_involutive`: it isn't one if the numerator is zero
- `mutate`, `mutate_mutate`: the mutation of a seed, and mutation twice
- `naive_not_involutive`: the rule without the signs isn't one

## References

- Fomin and Zelevinsky, "Cluster algebras I: Foundations"
-/

namespace ComputationalPaths
namespace Cluster
namespace SeedMutationPaths

open Path

universe u v

variable {ι : Type u} [DecidableEq ι]

/-! ## Matrix mutation -/

/-- The positive part of an integer. -/
def pos (a : Int) : Int := max a 0

/-- The mutation of a matrix in the direction `k`. -/
def mutateMatrix (k : ι) (B : ι → ι → Int) (i j : ι) : Int :=
  if i = k ∨ j = k then -B i j
  else B i j + (pos (B i k) * pos (B k j) - pos (-B i k) * pos (-B k j))

/-- Mutation twice in the same direction gives the matrix back. -/
noncomputable def mutateMatrix_involutive (k : ι) (B : ι → ι → Int) (i j : ι) :
    Path (mutateMatrix k (mutateMatrix k B) i j) (B i j) :=
  Path.stepChain (by
    by_cases h : i = k ∨ j = k
    · simp only [mutateMatrix, if_pos h, neg_neg]
    · have h1 : mutateMatrix k B i k = -B i k := if_pos (Or.inr rfl)
      have h2 : mutateMatrix k B k j = -B k j := if_pos (Or.inl rfl)
      rw [mutateMatrix, if_neg h, h1, h2, mutateMatrix, if_neg h, neg_neg, neg_neg]
      ring)

/-- The mutation of a skew-symmetric matrix is skew-symmetric. -/
noncomputable def mutateMatrix_skew (k : ι) (B : ι → ι → Int) (hB : ∀ i j, B i j = -B j i)
    (i j : ι) : Path (mutateMatrix k B i j) (-mutateMatrix k B j i) :=
  Path.stepChain (by
    by_cases h : i = k ∨ j = k
    · rw [mutateMatrix, if_pos h, mutateMatrix, if_pos h.symm, hB i j]
    · rw [mutateMatrix, if_neg h, mutateMatrix, if_neg (fun h' => h h'.symm), hB i j, hB i k,
        hB k j, neg_neg, neg_neg]
      ring)

/-- The formula as Fomin and Zelevinsky state it:
`2 b'_{ij} = 2 b_{ij} + |b_{ik}| b_{kj} + b_{ik} |b_{kj}|` for `i, j ≠ k`. -/
theorem two_mul_mutateMatrix (k : ι) (B : ι → ι → Int) {i j : ι} (hi : i ≠ k) (hj : j ≠ k) :
    2 * mutateMatrix k B i j =
      2 * B i j + (|B i k| * B k j + B i k * |B k j|) := by
  rw [mutateMatrix, if_neg (not_or.mpr ⟨hi, hj⟩)]
  unfold pos
  generalize B i k = x
  generalize B k j = y
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    simp [hx, hy, abs_of_nonneg, abs_of_nonpos] <;> ring

/-- Mutation in the direction `k` leaves a skew-symmetric matrix unchanged exactly if its column
`k` is zero. -/
theorem mutateMatrix_eq_self_iff (k : ι) (B : ι → ι → Int) (hB : ∀ i j, B i j = -B j i) :
    mutateMatrix k B = B ↔ ∀ i, B i k = 0 := by
  constructor
  · intro h i
    have hik : mutateMatrix k B i k = B i k := by rw [h]
    rw [mutateMatrix, if_pos (Or.inr rfl)] at hik
    omega
  · intro h
    have hrow : ∀ j, B k j = 0 := fun j => by rw [hB k j, h j, neg_zero]
    funext i j
    by_cases hij : i = k ∨ j = k
    · have h0 : B i j = 0 := by
        rcases hij with rfl | rfl
        · exact hrow j
        · exact h i
      simp [mutateMatrix, hij, h0]
    · simp [mutateMatrix, hij, h i, hrow j, pos]

/-- In the quiver with arrows `0 → 1` and `2 → 1` the middle vertex is a sink: mutation there
creates no arrow between the outer vertices. -/
theorem sink_mutate_middle :
    mutateMatrix 1 (!![0, 1, 0; -1, 0, -1; 0, 1, 0] : Fin 3 → Fin 3 → Int) 0 2 = 0 := by
  decide

/-- The rule without signs, where the product `b_ik b_kj` is added to `b_ij`. -/
def naiveMutation (k : ι) (B : ι → ι → Int) (i j : ι) : Int :=
  if i = k ∨ j = k then -B i j else B i j + B i k * B k j

/-- The matrix of the linear quiver with three vertices. -/
def linearQuiver : Fin 3 → Fin 3 → Int := !![0, 1, 0; -1, 0, 1; 0, -1, 0]

/-- The naive rule isn't an involution for this matrix, and its result isn't skew-symmetric.  The
correct rule adds an arrow between the outer vertices. -/
theorem naive_not_involutive :
    naiveMutation 1 (naiveMutation 1 linearQuiver) 0 2 ≠ linearQuiver 0 2 ∧
      naiveMutation 1 linearQuiver 0 2 ≠ -naiveMutation 1 linearQuiver 2 0 ∧
      mutateMatrix 1 linearQuiver 0 2 = 1 ∧ mutateMatrix 1 linearQuiver 2 0 = -1 := by
  decide

/-! ## Seeds -/

/-- A cluster seed with exchange matrix, variables, and skew-symmetry witness. -/
structure SeedPathData (ι : Type u) (Val : Type v) where
  /-- The matrix. -/
  exchangeMatrix : ι → ι → Int
  /-- The variables. -/
  vars : ι → Val
  /-- The matrix is skew-symmetric. -/
  skewPath : ∀ i j : ι, Path (exchangeMatrix i j) (-(exchangeMatrix j i))

omit [DecidableEq ι] in
/-- The diagonal of the matrix of a seed is zero. -/
theorem SeedPathData.diagonal {Val : Type v} (S : SeedPathData ι Val) (k : ι) :
    S.exchangeMatrix k k = 0 := by
  have h := (S.skewPath k k).toEq
  omega

section Variables

variable [Fintype ι] {F : Type v} [Field F]

/-- The numerator of the exchange relation: a product over the arrows to `k` and a product over
the arrows from `k`. -/
def exchangeNumerator (k : ι) (B : ι → ι → Int) (x : ι → F) : F :=
  ∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat

/-- The mutation of the variables. -/
def mutateVars (k : ι) (B : ι → ι → Int) (x : ι → F) (i : ι) : F :=
  if i = k then exchangeNumerator k B x / x k else x i

/-- The exchange relation. -/
noncomputable def exchangePath (k : ι) (B : ι → ι → Int) (x : ι → F) (hx : x k ≠ 0) :
    Path (x k * mutateVars k B x k) (exchangeNumerator k B x) :=
  Path.stepChain (by rw [mutateVars, if_pos rfl, mul_div_cancel₀ _ hx])

/-- The numerator doesn't contain `x_k`, and the mutation of the matrix exchanges its two
products. -/
theorem exchangeNumerator_mutate (k : ι) (B : ι → ι → Int) (hk : B k k = 0) (x : ι → F) :
    exchangeNumerator k (mutateMatrix k B) (mutateVars k B x) = exchangeNumerator k B x := by
  have h1 : ∀ i, mutateMatrix k B i k = -B i k := fun i => if_pos (Or.inr rfl)
  have h2 : ∀ i (n : Int), n = 0 ∨ i ≠ k →
      mutateVars k B x i ^ n.toNat = x i ^ n.toNat := by
    rintro i n (rfl | h)
    · rw [Int.toNat_zero, pow_zero, pow_zero]
    · rw [mutateVars, if_neg h]
  have h3 : ∀ i, B i k = 0 ∨ i ≠ k := fun i => by
    by_cases h : i = k
    · exact Or.inl (h ▸ hk)
    · exact Or.inr h
  unfold exchangeNumerator
  simp only [h1, neg_neg]
  rw [add_comm]
  congr 1
  · exact Finset.prod_congr rfl (fun i _ => h2 i _ (h3 i))
  · exact Finset.prod_congr rfl (fun i _ => h2 i _ ((h3 i).imp (fun h => by rw [h, neg_zero])
      (fun h => h)))

/-- Mutation twice in the same direction gives the variables back. -/
noncomputable def mutateVars_involutive (k : ι) (B : ι → ι → Int) (hk : B k k = 0) (x : ι → F)
    (hx : x k ≠ 0) (hn : exchangeNumerator k B x ≠ 0) (i : ι) :
    Path (mutateVars k (mutateMatrix k B) (mutateVars k B x) i) (x i) :=
  Path.stepChain (by
    by_cases h : i = k
    · subst h
      have h1 : mutateVars i B x i = exchangeNumerator i B x / x i := if_pos rfl
      rw [mutateVars, if_pos rfl, exchangeNumerator_mutate i B hk x, h1]
      field_simp
    · rw [mutateVars, if_neg h, mutateVars, if_neg h])

/-- If the numerator of the exchange relation is zero, then mutation twice gives 0 in place of
`x_k`.  So `mutateVars_involutive` needs its hypothesis on the numerator. -/
theorem mutateVars_not_involutive (k : ι) (B : ι → ι → Int) (hk : B k k = 0) (x : ι → F)
    (hx : x k ≠ 0) (hn : exchangeNumerator k B x = 0) :
    mutateVars k (mutateMatrix k B) (mutateVars k B x) k ≠ x k := by
  rw [mutateVars, if_pos rfl, exchangeNumerator_mutate k B hk x, hn, zero_div]
  exact hx.symm

/-- The mutation of a seed in the direction `k`.  The variable `x_k` and the numerator of its
exchange relation must not be zero. -/
noncomputable def mutate (k : ι) (S : SeedPathData ι F) (_hx : S.vars k ≠ 0)
    (_hn : exchangeNumerator k S.exchangeMatrix S.vars ≠ 0) : SeedPathData ι F where
  exchangeMatrix := mutateMatrix k S.exchangeMatrix
  vars := mutateVars k S.exchangeMatrix S.vars
  skewPath := mutateMatrix_skew k S.exchangeMatrix (fun i j => (S.skewPath i j).toEq)

/-- The mutated seed satisfies the hypotheses again, so it can be mutated in the same
direction. -/
theorem mutate_ne_zero (k : ι) (S : SeedPathData ι F) (hx : S.vars k ≠ 0)
    (hn : exchangeNumerator k S.exchangeMatrix S.vars ≠ 0) :
    (mutate k S hx hn).vars k ≠ 0 ∧
      exchangeNumerator k (mutate k S hx hn).exchangeMatrix (mutate k S hx hn).vars ≠ 0 := by
  constructor
  · show mutateVars k S.exchangeMatrix S.vars k ≠ 0
    rw [mutateVars, if_pos rfl]
    exact div_ne_zero hn hx
  · show exchangeNumerator k (mutateMatrix k S.exchangeMatrix)
      (mutateVars k S.exchangeMatrix S.vars) ≠ 0
    rw [exchangeNumerator_mutate k _ (S.diagonal k)]
    exact hn

/-- Mutation of a seed twice in the same direction gives the matrix and the variables back. -/
theorem mutate_mutate (k : ι) (S : SeedPathData ι F) (hx : S.vars k ≠ 0)
    (hn : exchangeNumerator k S.exchangeMatrix S.vars ≠ 0) :
    let T := mutate k (mutate k S hx hn) (mutate_ne_zero k S hx hn).1 (mutate_ne_zero k S hx hn).2
    T.exchangeMatrix = S.exchangeMatrix ∧ T.vars = S.vars :=
  ⟨funext fun i => funext fun j => (mutateMatrix_involutive k S.exchangeMatrix i j).toEq,
    funext fun i =>
      (mutateVars_involutive k S.exchangeMatrix (S.diagonal k) S.vars hx hn i).toEq⟩

end Variables

end SeedMutationPaths
end Cluster
end ComputationalPaths
