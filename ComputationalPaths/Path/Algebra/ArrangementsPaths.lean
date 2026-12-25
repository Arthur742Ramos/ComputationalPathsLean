/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# Hyperplane Arrangements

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
| `Chamber`                 | Points off an arrangement, up to being on the same sides |
| `chamber_unique`          | A point off the braid arrangement orders the coordinates |
| `braidChamberEquiv`       | Its chambers correspond to the permutations       |
| `zaslavsky_braid`         | `|χ(-1)|` is the number of chambers               |

## References

- Orlik–Terao, "Arrangements of Hyperplanes"
- Stanley, "An Introduction to Hyperplane Arrangements"
- Zaslavsky, "Facing up to arrangements"
-/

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

/-- The left side of its equation. -/
theorem diagonal_sum {n : Nat} (i j : Fin n) {R : Type} [CommRing R] (x : Fin n → R) :
    ∑ k, ((diagonal i j).normal k : R) * x k = x i - x j := by
  simp [diagonal, sub_mul, Finset.sum_sub_distrib]

/-- Its points. -/
theorem diagonal_contains {n : Nat} (i j : Fin n) {R : Type} [CommRing R] (x : Fin n → R) :
    (diagonal i j).Contains x ↔ x i = x j := by
  unfold Hyperplane.Contains
  rw [diagonal_sum]
  simp [diagonal, sub_eq_zero]

/-- The braid arrangement: all hyperplanes `x i = x j`. -/
def braid (n : Nat) : Arrangement n :=
  (List.finRange n).flatMap (fun i =>
    ((List.finRange n).filter (fun j => i < j)).map (diagonal i))

/-- The hyperplane `x i = x j` with `i < j` belongs to it. -/
theorem diagonal_mem_braid {n : Nat} {i j : Fin n} (h : i < j) : diagonal i j ∈ braid n := by
  simp only [braid, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  exact ⟨i, j, h, rfl⟩

/-- The points off the braid arrangement have different coordinates. -/
theorem off_braid_iff {n : Nat} {R : Type} [CommRing R] (x : Fin n → R) :
    (∀ H ∈ braid n, ¬ H.Contains x) ↔ Function.Injective x := by
  constructor
  · intro h i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h _ (diagonal_mem_braid hlt) ((diagonal_contains i j x).2 hij)
    · exact h _ (diagonal_mem_braid hlt) ((diagonal_contains j i x).2 hij.symm)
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

/-- The left side of the equation of a hyperplane minus the right side. -/
def Hyperplane.value {d : Nat} (H : Hyperplane d) {R : Type} [CommRing R] (x : Fin d → R) : R :=
  ∑ i, (H.normal i : R) * x i - (H.offset : R)

section Chambers

variable (R : Type) [CommRing R] [LinearOrder R]

/-- Two points off an arrangement are in the same chamber if they are on the same side of each
hyperplane. -/
def chamberSetoid {d : Nat} (A : Arrangement d) :
    Setoid {x : Fin d → R // ∀ H ∈ A, ¬ H.Contains x} where
  r := fun x y => ∀ H ∈ A, 0 < H.value x.1 ↔ 0 < H.value y.1
  iseqv :=
    { refl := fun _ _ _ => Iff.rfl
      symm := fun h H hH => (h H hH).symm
      trans := fun h k H hH => (h H hH).trans (k H hH) }

/-- The chambers of an arrangement over an ordered ring.  Over the real numbers these are the
connected components of the complement, which is not proved here. -/
def Chamber {d : Nat} (A : Arrangement d) : Type := Quotient (chamberSetoid R A)

end Chambers

/-- A point with different coordinates orders them: there is one permutation with the same
order. -/
theorem chamber_unique {n : Nat} {R : Type} [LinearOrder R] (x : Fin n → R)
    (hx : Function.Injective x) :
    ∃! σ : Equiv.Perm (Fin n), ∀ i j, x i < x j ↔ σ i < σ j := by
  let s : Finset R := Finset.univ.image x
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

section BraidChambers

variable {R : Type} [CommRing R] [LinearOrder R]

/-- The permutation of a point off the braid arrangement. -/
noncomputable def orderPerm {n : Nat} (x : {x : Fin n → R // ∀ H ∈ braid n, ¬ H.Contains x}) :
    Equiv.Perm (Fin n) :=
  (chamber_unique x.1 ((off_braid_iff x.1).1 x.2)).choose

/-- It has the order of the coordinates. -/
theorem orderPerm_spec {n : Nat} (x : {x : Fin n → R // ∀ H ∈ braid n, ¬ H.Contains x}) :
    ∀ i j, x.1 i < x.1 j ↔ orderPerm x i < orderPerm x j :=
  (chamber_unique x.1 ((off_braid_iff x.1).1 x.2)).choose_spec.1

/-- It is the only one. -/
theorem orderPerm_eq {n : Nat} (x : {x : Fin n → R // ∀ H ∈ braid n, ¬ H.Contains x})
    (σ : Equiv.Perm (Fin n)) (h : ∀ i j, x.1 i < x.1 j ↔ σ i < σ j) : orderPerm x = σ :=
  (chamber_unique x.1 ((off_braid_iff x.1).1 x.2)).unique (orderPerm_spec x) h

variable [IsStrictOrderedRing R]

/-- The side of the hyperplane `x i = x j` is the order of the two coordinates. -/
theorem diagonal_value_pos {n : Nat} (i j : Fin n) (x : Fin n → R) :
    0 < (diagonal i j).value x ↔ x j < x i := by
  have h : (diagonal i j).value x = x i - x j := by
    show ∑ k, ((diagonal i j).normal k : R) * x k - ((0 : Int) : R) = _
    rw [diagonal_sum, Int.cast_zero, sub_zero]
  rw [h]
  exact sub_pos

/-- Two points off the braid arrangement are in the same chamber exactly if their coordinates
have the same order. -/
theorem braid_same_chamber_iff {n : Nat}
    (x y : {x : Fin n → R // ∀ H ∈ braid n, ¬ H.Contains x}) :
    (chamberSetoid R (braid n)).r x y ↔ ∀ i j, x.1 i < x.1 j ↔ y.1 i < y.1 j := by
  have hx := (off_braid_iff x.1).1 x.2
  have hy := (off_braid_iff y.1).1 y.2
  constructor
  · intro h
    have key : ∀ i j : Fin n, i < j → (x.1 j < x.1 i ↔ y.1 j < y.1 i) := by
      intro i j hij
      have h1 := h (diagonal i j) (diagonal_mem_braid hij)
      rwa [diagonal_value_pos, diagonal_value_pos] at h1
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hxn : x.1 i ≠ x.1 j := fun e => ne_of_lt hij (hx e)
      have hyn : y.1 i ≠ y.1 j := fun e => ne_of_lt hij (hy e)
      rw [← not_iff_not, not_lt, not_lt, hxn.symm.le_iff_lt, hyn.symm.le_iff_lt]
      exact key i j hij
    · exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    · exact key j i hij
  · intro h H hH
    simp only [braid, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at hH
    obtain ⟨i, j, _, rfl⟩ := hH
    rw [diagonal_value_pos, diagonal_value_pos]
    exact h j i

variable (R)

/-- The chambers of the braid arrangement correspond to the permutations. -/
noncomputable def braidChamberEquiv (n : Nat) : Chamber R (braid n) ≃ Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (Quotient.lift (s := chamberSetoid R (braid n)) orderPerm (fun x y h =>
      orderPerm_eq x _ (fun i j =>
        ((braid_same_chamber_iff x y).1 h i j).trans (orderPerm_spec y i j))))
    (by
      constructor
      · intro a b
        refine Quotient.inductionOn₂ a b (fun x y h => ?_)
        have h1 : orderPerm x = orderPerm y := h
        refine Quotient.sound ((braid_same_chamber_iff x y).2 (fun i j => ?_))
        rw [orderPerm_spec x, orderPerm_spec y, h1]
      · intro σ
        have hlt : ∀ i j, ((σ i).val : R) < ((σ j).val : R) ↔ σ i < σ j := fun i j =>
          Nat.cast_lt.trans Iff.rfl
        have hinj : Function.Injective (fun i => ((σ i).val : R)) := fun i j h =>
          σ.injective (Fin.ext (Nat.cast_injective h))
        exact ⟨Quotient.mk (chamberSetoid R (braid n)) ⟨_, (off_braid_iff _).2 hinj⟩,
          orderPerm_eq _ σ hlt⟩)

/-- Zaslavsky's theorem for the braid arrangement: the absolute value of the characteristic
polynomial at -1 is the number of chambers, over any ordered ring. -/
noncomputable def zaslavsky_braid (n : Nat) :
    Path (braidPoly n (-1)).natAbs (Nat.card (Chamber R (braid n))) :=
  Path.stepChain (by
    rw [Nat.card_congr (braidChamberEquiv R n), Nat.card_eq_fintype_card, braidPoly_neg_one,
      Fintype.card_perm, Fintype.card_fin, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    simp)

end BraidChambers

/-- The arrangement of `x₀ = x₁`, `x₀ = x₂` and `x₁ = x₂` has 3 hyperplanes and the value 6,
which is the number of chambers by `zaslavsky_braid`.  Three lines in general position have
7. -/
theorem braid_three : (braidPoly 3 (-1)).natAbs = 6 ∧ (braid 3).length = 3 := by
  decide

end ArrangementsPaths
end Algebra
end Path
end ComputationalPaths
