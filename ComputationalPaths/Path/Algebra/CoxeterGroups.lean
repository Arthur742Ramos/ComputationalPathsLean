/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Coxeter Groups

This module formalizes Coxeter groups using computational paths: braid moves on
words, the parity of the length, the dihedral groups, Hecke algebras with their
characters, and the Bruhat order of a symmetric group.

## Key Constructions

| Definition/Theorem         | Description                                       |
|----------------------------|---------------------------------------------------|
| `CoxeterStep`              | Braid moves and cancellation on words              |
| `CoxeterStep.wordPath`     | A step doesn't change the element                  |
| `CoxeterStep.parityPath`   | Nor the parity of the number of letters            |
| `dihedral_order`           | The product of two generators has the given order  |
| `HeckeAlgebra`             | Hecke algebra with Path relations                  |
| `HeckeAlgebra.character_values` | A character takes the values `q` and `-1`     |
| `HeckeAlgebra.character_eq` | It is constant on generators with an odd braid relation |
| `poincare_symmetric`       | Elements of the symmetric group by their length    |
| `Bruhat`                   | Bruhat order on permutations                       |

The groups, words and lengths are those of Mathlib (`CoxeterSystem`).

## References

- Humphreys, "Reflection Groups and Coxeter Groups"
- Björner & Brenti, "Combinatorics of Coxeter Groups"
- Kazhdan & Lusztig, "Representations of Coxeter groups and Hecke algebras"
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace CoxeterGroups

universe u v

/-! ## Words -/

/-- Rewrite steps between words in the generators of a Coxeter group. -/
inductive CoxeterStep {B : Type u} (M : CoxeterMatrix B) : List B → List B → Type u
  /-- A generator cancels with itself. -/
  | square (v w : List B) (s : B) : CoxeterStep M (v ++ s :: s :: w) (v ++ w)
  /-- The braid relation between two generators. -/
  | braid (v w : List B) (s t : B) :
      CoxeterStep M (v ++ CoxeterSystem.braidWord M s t ++ w)
        (v ++ CoxeterSystem.braidWord M t s ++ w)

/-- A step doesn't change the element of the group. -/
noncomputable def CoxeterStep.wordPath {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {v w : List B} (s : CoxeterStep M v w) :
    Path (cs.wordProd v) (cs.wordProd w) :=
  Path.stepChain (by
    cases s with
    | square v w s =>
        rw [cs.wordProd_append, cs.wordProd_append, cs.wordProd_cons, cs.wordProd_cons,
          cs.simple_mul_simple_cancel_left]
    | braid v w s t =>
        rw [cs.wordProd_append, cs.wordProd_append, cs.wordProd_append, cs.wordProd_append,
          cs.wordProd_braidWord_eq])

/-- The parity of the number of letters doesn't change either.  The number itself changes when
a generator cancels. -/
noncomputable def CoxeterStep.parityPath {B : Type u} {M : CoxeterMatrix B} {v w : List B}
    (s : CoxeterStep M v w) : Path (v.length % 2) (w.length % 2) :=
  Path.stepChain (by
    cases s with
    | square v w s =>
        simp only [List.length_append, List.length_cons]
        omega
    | braid v w s t =>
        simp only [List.length_append, CoxeterSystem.braidWord,
          CoxeterSystem.length_alternatingWord]
        rw [M.symmetric s t])

/-- The length of an element has the parity of every word for it. -/
theorem length_parity {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : List B) : cs.length (cs.wordProd w) % 2 = w.length % 2 := by
  induction w with
  | nil => simp
  | cons s w ih =>
      rw [cs.wordProd_cons, cs.length_mul_mod_two, cs.length_simple, List.length_cons]
      omega

/-- So a product of an odd number of generators is not 1. -/
theorem odd_word_ne_one {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : List B) (hw : w.length % 2 = 1) : cs.wordProd w ≠ 1 := by
  intro h
  have h1 := length_parity cs w
  rw [h, cs.length_one, hw] at h1
  exact absurd h1 (by decide)

/-! ## Dihedral groups -/

/-- The homomorphism to the dihedral group that sends the generators to two reflections. -/
noncomputable def toDihedral (m : Nat) : (CoxeterMatrix.I m).Group →* DihedralGroup (m + 2) :=
  (CoxeterMatrix.I m).toCoxeterSystem.lift
    ⟨fun i => DihedralGroup.sr (if i = 0 then 0 else 1), by
      have h1 : (DihedralGroup.r 1 : DihedralGroup (m + 2)) ^ (m + 2) = 1 := by
        have h := pow_orderOf_eq_one (DihedralGroup.r 1 : DihedralGroup (m + 2))
        rwa [DihedralGroup.orderOf_r_one] at h
      have h2 : (DihedralGroup.r (-1) : DihedralGroup (m + 2)) ^ (m + 2) = 1 := by
        rw [← DihedralGroup.inv_r, inv_pow, h1, inv_one]
      intro i j
      fin_cases i <;> fin_cases j
      · simp [CoxeterMatrix.I, DihedralGroup.sr_mul_sr]
      · simp [CoxeterMatrix.I, DihedralGroup.sr_mul_sr]
      · simp [CoxeterMatrix.I, DihedralGroup.sr_mul_sr]
      · simp [CoxeterMatrix.I, DihedralGroup.sr_mul_sr]⟩

/-- In the group with two generators and the relation `(s t)^(m + 2) = 1` the product `s t` has
exactly the order `m + 2`: the relations don't imply a shorter one. -/
noncomputable def dihedral_order (m : Nat) :
    Path (orderOf ((CoxeterMatrix.I m).toCoxeterSystem.simple 0 *
      (CoxeterMatrix.I m).toCoxeterSystem.simple 1)) (m + 2) :=
  Path.stepChain (by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_
    · have h := (CoxeterMatrix.I m).toCoxeterSystem.simple_mul_simple_pow 0 1
      simpa [CoxeterMatrix.I] using h
    · have h := orderOf_map_dvd (toDihedral m)
        ((CoxeterMatrix.I m).toCoxeterSystem.simple 0 *
          (CoxeterMatrix.I m).toCoxeterSystem.simple 1)
      have e : ∀ i, toDihedral m ((CoxeterMatrix.I m).toCoxeterSystem.simple i) =
          DihedralGroup.sr (if i = 0 then 0 else 1) :=
        fun i => (CoxeterMatrix.I m).toCoxeterSystem.lift_apply_simple _ i
      rw [map_mul, e, e, DihedralGroup.sr_mul_sr] at h
      simpa [DihedralGroup.orderOf_r_one] using h)

/-! ## Hecke Algebra -/

/-- Elements of a ring with the relations of a Hecke algebra. -/
structure HeckeAlgebra {B : Type u} (M : CoxeterMatrix B) (H : Type v) [Ring H] where
  /-- The parameter. -/
  q : H
  /-- It is central. -/
  q_central : ∀ x, q * x = x * q
  /-- The generators. -/
  basis : B → H
  /-- The quadratic relation `T² = (q - 1) T + q`. -/
  quadratic : ∀ s, Path (basis s * basis s) ((q - 1) * basis s + q)
  /-- The braid relation. -/
  hecke_braid : ∀ s t, Path ((CoxeterSystem.braidWord M s t).map basis).prod
    ((CoxeterSystem.braidWord M t s).map basis).prod

namespace HeckeAlgebra

variable {B : Type u} {M : CoxeterMatrix B}

/-- The quadratic relation as a product. -/
noncomputable def quadratic_factor {H : Type v} [Ring H] (X : HeckeAlgebra M H) (s : B) :
    Path ((X.basis s - X.q) * (X.basis s + 1)) 0 :=
  Path.stepChain (by
    rw [sub_mul, mul_add, mul_add, (X.quadratic s).toEq, sub_mul, mul_one, mul_one, one_mul]
    abel)

/-- If the parameter is a unit, the generators are invertible. -/
noncomputable def basis_inverse {H : Type v} [Ring H] (X : HeckeAlgebra M H) (s : B) (p : H)
    (hp : X.q * p = 1) :
    Path (X.basis s * ((X.basis s - (X.q - 1)) * p)) 1 :=
  Path.stepChain (by
    have h1 : X.basis s * (X.q - 1) = (X.q - 1) * X.basis s := by
      rw [mul_sub, sub_mul, X.q_central, mul_one, one_mul]
    rw [← mul_assoc, mul_sub, h1, (X.quadratic s).toEq, add_sub_cancel_left, hp])

/-- For the parameter 1 the generators are involutions, as in the group. -/
noncomputable def involution_of_q_one {H : Type v} [Ring H] (X : HeckeAlgebra M H) (h : X.q = 1)
    (s : B) : Path (X.basis s * X.basis s) 1 :=
  Path.stepChain (by rw [(X.quadratic s).toEq, h, sub_self, zero_mul, zero_add])

/-- In a domain, that is, for a character of the algebra, a generator has the value `q` or
-1. -/
theorem character_values {K : Type v} [CommRing K] [IsDomain K] (X : HeckeAlgebra M K) (s : B) :
    X.basis s = X.q ∨ X.basis s = -1 := by
  rcases mul_eq_zero.1 (X.quadratic_factor s).toEq with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

/-- The value of an alternating word in a commutative ring. -/
theorem braidWord_prod {K : Type v} [CommRing K] (T : B → K) (s t : B) (h : M s t = 3) :
    ((CoxeterSystem.braidWord M s t).map T).prod = T t * T s * T t := by
  unfold CoxeterSystem.braidWord
  rw [h]
  simp [CoxeterSystem.alternatingWord]
  ring

/-- Two generators with the braid relation of length 3 have the same value. -/
theorem character_eq {K : Type v} [CommRing K] [IsDomain K] (X : HeckeAlgebra M K) (s t : B)
    (h : M s t = 3) (h0 : X.q ≠ 0) : X.basis s = X.basis t := by
  have h1 := (X.hecke_braid s t).toEq
  rw [braidWord_prod X.basis s t h, braidWord_prod X.basis t s ((M.symmetric t s).trans h)] at h1
  have hn : ∀ r, X.basis r ≠ 0 := by
    intro r hr
    rcases X.character_values r with e | e
    · exact h0 (e.symm.trans hr)
    · exact neg_ne_zero.2 one_ne_zero (e.symm.trans hr)
  have h2 : X.basis s * X.basis t * (X.basis t - X.basis s) = 0 := by linear_combination h1
  exact (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (mul_ne_zero (hn s) (hn t)))).symm

end HeckeAlgebra

/-! ## The symmetric group on three letters -/

/-- The number of inversions of a permutation, which is its length. -/
def inversions {n : Nat} (σ : Equiv.Perm (Fin n)) : Nat :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1)).card

/-- The number of elements of each length in the symmetric group on three letters: the
coefficients of `(1 + q) (1 + q + q²)`. -/
theorem poincare_symmetric :
    (List.range 5).map (fun k =>
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => inversions σ = k)).card) =
      [1, 2, 2, 1, 0] := by
  decide +kernel

/-- The Bruhat order: for all positions `i` and values `j` the first permutation has at most as
many of the first `i + 1` values that are at least `j` as the second one. -/
def Bruhat {n : Nat} (σ τ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, (Finset.univ.filter (fun a => a ≤ i ∧ j ≤ σ a)).card ≤
    (Finset.univ.filter (fun a => a ≤ i ∧ j ≤ τ a)).card

instance {n : Nat} (σ τ : Equiv.Perm (Fin n)) : Decidable (Bruhat σ τ) :=
  inferInstanceAs (Decidable (∀ _ _, _))

/-- It is transitive. -/
theorem Bruhat.trans {n : Nat} {σ τ ρ : Equiv.Perm (Fin n)} (h : Bruhat σ τ)
    (h' : Bruhat τ ρ) : Bruhat σ ρ :=
  fun i j => (h i j).trans (h' i j)

/-- The two adjacent transpositions are not comparable, and both are below the two products of
them. -/
theorem bruhat_example :
    let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let t : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    ¬ Bruhat s t ∧ ¬ Bruhat t s ∧ Bruhat s (s * t) ∧ Bruhat t (s * t) ∧ Bruhat s (t * s) ∧
      Bruhat t (t * s) ∧ ¬ Bruhat (s * t) (t * s) := by
  decide +kernel

end CoxeterGroups
end Algebra
end Path
end ComputationalPaths
