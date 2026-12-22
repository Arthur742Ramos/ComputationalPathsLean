/-
# Hyperplane Arrangements via Computational Paths

This module formalizes hyperplane arrangements using computational paths:
the characteristic polynomial as the number of points over a finite ring, the
deletion-restriction formula, and Zaslavsky's theorem for the braid arrangement.

## Key Constructions

| Definition/Theorem        | Description                                       |
|---------------------------|---------------------------------------------------|
| `Hyperplane`              | Hyperplane with integral coefficients             |
| `Arrangement`             | Hyperplane arrangement                            |
| `countPoints`             | Points on some hyperplanes and off others         |
| `deletion_restriction`    | The counts for deletion and restriction           |
| `braid_count`             | Points off the braid arrangement                  |
| `braidPoly_eq_count`      | Its characteristic polynomial, with roots 0, …, n-1 |
| `chamber_unique`          | A chamber is an ordering of the coordinates       |
| `zaslavsky_braid`         | `|χ(-1)|` is the number of chambers               |

## References

- Orlik–Terao, "Arrangements of Hyperplanes"
- Stanley, "An Introduction to Hyperplane Arrangements"
- Zaslavsky, "Facing up to arrangements"
-/

import ComputationalPaths.Path.Basic.Core
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace ArrangementsPaths

/-! ## Hyperplanes and Arrangements -/

/-- A hyperplane in dimension `d` with integral coefficients. -/
@[ext] structure Hyperplane (d : Nat) where
  /-- The coefficients of the equation. -/
  normal : Fin d → Int
  /-- The right side of the equation. -/
  offset : Int

/-- A point with coordinates in a ring lies on the hyperplane. -/
def Hyperplane.Contains {d : Nat} (H : Hyperplane d) {R : Type} [CommRing R] (x : Fin d → R) :
    Prop :=
  ∑ i, (H.normal i : R) * x i = (H.offset : R)

instance {d : Nat} (H : Hyperplane d) (q : Nat) (x : Fin d → ZMod q) :
    Decidable (H.Contains x) :=
  inferInstanceAs (Decidable (_ = _))

/-- An arrangement: a list of hyperplanes. -/
abbrev Arrangement (d : Nat) : Type := List (Hyperplane d)

/-! ## Characteristic polynomial by counting -/

/-- The number of points over the integers modulo `q` that lie off the hyperplanes of `A` and
on those of `B`.  For `B = []` and a prime `q` that is large enough this is the value of the
characteristic polynomial of `A` at `q`. -/
def countPoints {d : Nat} (A B : Arrangement d) (q : Nat) [NeZero q] : Nat :=
  (Finset.univ.filter (fun x : Fin d → ZMod q =>
    (∀ H ∈ A, ¬ H.Contains x) ∧ ∀ H ∈ B, H.Contains x)).card

/-- Without hyperplanes all points are counted. -/
noncomputable def count_empty (d q : Nat) [NeZero q] :
    Path (countPoints ([] : Arrangement d) [] q) (q ^ d) :=
  Path.stepChain (by simp [countPoints, ZMod.card])

/-- The deletion-restriction formula: the points off `A` are those off `H` as well and those on
`H`. -/
noncomputable def deletion_restriction {d : Nat} (H : Hyperplane d) (A B : Arrangement d)
    (q : Nat) [NeZero q] :
    Path (countPoints A B q) (countPoints (H :: A) B q + countPoints A (H :: B) q) :=
  Path.stepChain (by
    unfold countPoints
    rw [← Finset.card_filter_add_card_filter_not (fun x : Fin d → ZMod q => ¬ H.Contains x),
      Finset.filter_filter, Finset.filter_filter]
    congr 2
    · ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.forall_mem_cons]
      tauto
    · ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.forall_mem_cons, not_not]
      tauto)

/-! ## The braid arrangement -/

/-- The hyperplane `x i = x j`. -/
def diagonal {n : Nat} (i j : Fin n) : Hyperplane n where
  normal := fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)
  offset := 0

/-- Its points. -/
theorem diagonal_contains {n : Nat} (i j : Fin n) {R : Type} [CommRing R] (x : Fin n → R) :
    (diagonal i j).Contains x ↔ x i = x j := by
  have h : ∑ k, ((diagonal i j).normal k : R) * x k = x i - x j := by
    simp [diagonal, sub_mul, Finset.sum_sub_distrib]
  unfold Hyperplane.Contains
  rw [h]
  simp [diagonal, sub_eq_zero]

/-- The braid arrangement: all hyperplanes `x i = x j`. -/
def braid (n : Nat) : Arrangement n :=
  (List.finRange n).flatMap (fun i =>
    ((List.finRange n).filter (fun j => i < j)).map (diagonal i))

/-- The points off the braid arrangement have different coordinates. -/
theorem off_braid_iff {n : Nat} {R : Type} [CommRing R] (x : Fin n → R) :
    (∀ H ∈ braid n, ¬ H.Contains x) ↔ Function.Injective x := by
  constructor
  · intro h i j hij
    by_contra hne
    have hmem : ∀ a b : Fin n, a < b → diagonal a b ∈ braid n := by
      intro a b hab
      simp only [braid, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq]
      exact ⟨a, b, hab, rfl⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h _ (hmem i j hlt) ((diagonal_contains i j x).2 hij)
    · exact h _ (hmem j i hlt) ((diagonal_contains j i x).2 hij.symm)
  · intro h H hH
    simp only [braid, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at hH
    obtain ⟨i, j, hij, rfl⟩ := hH
    rw [diagonal_contains]
    exact fun e => absurd (h e) (ne_of_lt hij)

/-- The number of points off the braid arrangement: `q (q - 1) ⋯ (q - n + 1)`. -/
noncomputable def braid_count (n q : Nat) [NeZero q] :
    Path (countPoints (braid n) [] q) (q.descFactorial n) :=
  Path.stepChain (by
    have h : countPoints (braid n) [] q =
        Fintype.card {x : Fin n → ZMod q // Function.Injective x} := by
      rw [Fintype.card_subtype]
      unfold countPoints
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.not_mem_nil, false_implies,
        implies_true, and_true]
      exact off_braid_iff x
    rw [h, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin n) (ZMod q)),
      Fintype.card_embedding_eq, ZMod.card, Fintype.card_fin])

/-- The characteristic polynomial of the braid arrangement.  Its roots `0, …, n - 1` are the
exponents of the arrangement. -/
def braidPoly : Nat → Int → Int
  | 0, _ => 1
  | n + 1, t => (t - n) * braidPoly n t

/-- Its values at natural numbers count the points. -/
noncomputable def braidPoly_eq_count (n q : Nat) [NeZero q] :
    Path (braidPoly n q) (countPoints (braid n) [] q : Int) :=
  Path.stepChain (by
    rw [(braid_count n q).toEq]
    induction n with
    | zero => rfl
    | succ n ih =>
        show ((q : Int) - n) * braidPoly n q = _
        rw [ih, Nat.descFactorial_succ]
        by_cases h : n ≤ q
        · rw [Nat.cast_mul, Nat.cast_sub h]
        · rw [Nat.descFactorial_of_lt (Nat.lt_of_not_le h)]
          simp)

/-- The value at -1. -/
theorem braidPoly_neg_one (n : Nat) : braidPoly n (-1) = (-1) ^ n * (n.factorial : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show ((-1 : Int) - n) * braidPoly n (-1) = _
      rw [ih, Nat.factorial_succ, pow_succ]
      push_cast
      ring

/-! ## Chambers -/

/-- A point off the braid arrangement over the integers lies in exactly one chamber: there is
one permutation with the same order of the coordinates. -/
theorem chamber_unique {n : Nat} (x : Fin n → Int) (hx : Function.Injective x) :
    ∃! σ : Equiv.Perm (Fin n), ∀ i j, x i < x j ↔ σ i < σ j := by
  let s : Finset Int := Finset.univ.image x
  have hs : s.card = n := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  let e : Fin n ≃o s := s.orderIsoOfFin hs
  let g : Fin n → Fin n := fun i => e.symm ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  have hg : Function.Injective g := by
    intro i j h
    exact hx (_root_.congrArg Subtype.val (e.symm.injective h))
  have hlt : ∀ i j, x i < x j ↔ g i < g j := fun i j => by
    rw [OrderIso.lt_iff_lt]
    exact Iff.rfl
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg), hlt, fun τ hτ => ?_⟩
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg)
  have hmono : ∀ i j, σ i < σ j ↔ τ i < τ j := fun i j => (hlt i j).symm.trans (hτ i j)
  let o : Fin n ≃o Fin n :=
    { toEquiv := σ.symm.trans τ
      map_rel_iff' := by
        intro a b
        have h := hmono (σ.symm b) (σ.symm a)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
        rw [← not_lt, ← not_lt]
        exact not_congr h.symm }
  have ho : o = OrderIso.refl (Fin n) := Subsingleton.elim _ _
  ext i
  have h1 : o (σ i) = σ i := by rw [ho]; rfl
  have h2 : τ (σ.symm (σ i)) = σ i := h1
  rw [Equiv.symm_apply_apply] at h2
  exact _root_.congrArg Fin.val h2

/-- Zaslavsky's theorem for the braid arrangement: the absolute value of the characteristic
polynomial at -1 is the number of chambers. -/
noncomputable def zaslavsky_braid (n : Nat) :
    Path (braidPoly n (-1)).natAbs (Fintype.card (Equiv.Perm (Fin n))) :=
  Path.stepChain (by
    rw [braidPoly_neg_one, Fintype.card_perm, Fintype.card_fin, Int.natAbs_mul,
      Int.natAbs_pow, Int.natAbs_natCast]
    simp)

/-- Three lines through a point: `x₀ = x₁`, `x₀ = x₂` and `x₁ = x₂` have 6 chambers.  Three
lines in general position have 7. -/
theorem braid_three : (braidPoly 3 (-1)).natAbs = 6 ∧ (braid 3).length = 3 := by
  decide

end ArrangementsPaths
end Algebra
end Path
end ComputationalPaths
