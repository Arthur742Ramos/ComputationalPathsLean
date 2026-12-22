/-
# Spectral Sequence Convergence

This module has spectral pages with a differential, the passage from one page to
the next, and what the convergence of a spectral sequence says about its target:
a filtered group is determined by its graded pieces up to extension problems. The
laws are computational paths.

## Key Definitions
- `Filtration`: an increasing sequence of subgroups that starts with 0
- `SpectralPage`: a page with a differential of bidegree (r, r-1)
- `PageSuccessor`: the next page as the homology of the differential

## Main Results
- `doublingPage`, `doublingSuccessor`: a page over the integers whose homology has 2-torsion
- `doubling_everywhere_not_page`: the same differential in all degrees doesn't square to 0
- `Filtration.graded_card`: the order of the target is the product of those of the pieces
- `Filtration.comparison`: a map that is bijective on the graded pieces is bijective
- `extension_problem`: two groups with the same graded pieces that are not isomorphic

## References
- McCleary, "A User's Guide to Spectral Sequences"
- Weibel, "An Introduction to Homological Algebra"
-/

import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

namespace ComputationalPaths
namespace Path
namespace Algebra

universe u v

/-! ## Spectral pages -/

/-- An abstract E_r page with differential and Path-valued coherence. -/
structure SpectralPage (r : Nat) where
  /-- Bigraded terms. -/
  term : Nat → Nat → Type u
  /-- Zero element at each bidegree. -/
  zero : ∀ p q, term p q
  /-- Differential of bidegree (r, r-1). -/
  d : ∀ p q, term p q → term (p + r) (q + r - 1)
  /-- The differential squares to zero. -/
  d_squared_zero : ∀ p q (x : term p q),
    Path (d (p + r) (q + r - 1) (d p q x))
      (zero (p + r + r) (q + r - 1 + r - 1))

/-- The next page: its terms are the cycles modulo the boundaries. -/
structure PageSuccessor {r : Nat} (E : SpectralPage.{u} r) where
  /-- The next page. -/
  next : SpectralPage.{u} (r + 1)
  /-- The class of a cycle. -/
  proj : ∀ p q (x : E.term p q), E.d p q x = E.zero _ _ → next.term p q
  /-- Every element of the next page is such a class. -/
  proj_surj : ∀ p q (y : next.term p q), ∃ x h, proj p q x h = y
  /-- The class of a cycle is zero exactly if it is a boundary. -/
  proj_zero_iff : ∀ p q (x : E.term (p + r) (q + r - 1)) h,
    proj _ _ x h = next.zero _ _ ↔ ∃ y, E.d p q y = x
  /-- In the first columns there are no boundaries except zero. -/
  proj_zero_start : ∀ p q, p < r → ∀ (x : E.term p q) h,
    proj p q x h = next.zero _ _ ↔ x = E.zero p q

/-- The page with the integers in every place, whose differential is multiplication by 2 from
the even to the odd columns. -/
noncomputable def doublingPage : SpectralPage.{0} 1 where
  term := fun _ _ => Int
  zero := fun _ _ => 0
  d := fun p _ x => if p % 2 = 0 then 2 * x else 0
  d_squared_zero := fun p q x => Path.stepChain (by
    by_cases h : p % 2 = 0
    · have h1 : ¬ (p + 1) % 2 = 0 := by omega
      exact if_neg h1
    · have h1 : (p + 1) % 2 = 0 := by omega
      show (if (p + 1) % 2 = 0 then 2 * (if p % 2 = 0 then 2 * x else 0) else 0) = 0
      rw [if_pos h1, if_neg h, mul_zero])

/-- Its successor: zero in the even columns and the integers modulo 2 in the odd ones. -/
noncomputable def doublingSuccessor : PageSuccessor doublingPage where
  next :=
    { term := fun p _ => { x : ZMod 2 // p % 2 = 0 → x = 0 }
      zero := fun _ _ => ⟨0, fun _ => rfl⟩
      d := fun _ _ _ => ⟨0, fun _ => rfl⟩
      d_squared_zero := fun _ _ _ => Path.refl _ }
  proj := fun p q x h => ⟨Int.cast (R := ZMod 2) x, fun hp => by
    have key : ∀ x : Int, (if p % 2 = 0 then 2 * x else 0) = 0 → (x : ZMod 2) = 0 := by
      intro x h1
      rw [if_pos hp] at h1
      rw [show x = 0 by omega, Int.cast_zero]
    exact key x h⟩
  proj_surj := fun p q y => by
    by_cases hp : p % 2 = 0
    · refine ⟨(0 : Int), ?_, Subtype.ext ?_⟩
      · show (if p % 2 = 0 then 2 * (0 : Int) else 0) = 0
        rw [if_pos hp, mul_zero]
      · show ((0 : Int) : ZMod 2) = y.1
        rw [y.2 hp, Int.cast_zero]
    · obtain ⟨x, hx⟩ := ZMod.intCast_surjective (n := 2) y.1
      exact ⟨x, if_neg hp, Subtype.ext hx⟩
  proj_zero_iff := fun p q x h => by
    have key : ∀ x : Int, (if (p + 1) % 2 = 0 then 2 * x else 0) = 0 →
        ((x : ZMod 2) = 0 ↔ ∃ y : Int, (if p % 2 = 0 then 2 * y else 0) = x) := by
      intro x h
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      by_cases hp : p % 2 = 0
      · simp only [if_pos hp]
        exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
      · rw [if_pos (by omega)] at h
        rw [show x = 0 by omega]
        simp only [if_neg hp]
        exact ⟨fun _ => ⟨0, trivial⟩, fun _ => dvd_zero _⟩
    exact Subtype.ext_iff.trans (key x h)
  proj_zero_start := fun p q hp x h => by
    have key : ∀ x : Int, (if p % 2 = 0 then 2 * x else 0) = 0 →
        ((x : ZMod 2) = 0 ↔ x = 0) := by
      intro x h
      rw [if_pos (by omega)] at h
      rw [show x = 0 by omega, Int.cast_zero]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    exact Subtype.ext_iff.trans (key x h)

/-- Multiplication by 2 in every column is no differential. -/
theorem doubling_everywhere_not_page :
    ¬ ∃ E : SpectralPage.{0} 1, ∃ e : ∀ p q, E.term p q ≃ Int,
      (∀ p q, e p q (E.zero p q) = 0) ∧ ∀ p q x, e _ _ (E.d p q x) = 2 * e p q x := by
  rintro ⟨E, e, h0, hd⟩
  have h1 := _root_.congrArg (e _ _) (E.d_squared_zero 0 0 ((e 0 0).symm 1)).toEq
  rw [hd, hd, h0, Equiv.apply_symm_apply] at h1
  omega

/-! ## Filtrations -/

/-- A filtration of a group: the target of a spectral sequence. -/
structure Filtration (A : Type u) [AddCommGroup A] where
  /-- The subgroups. -/
  level : Nat → AddSubgroup A
  /-- The filtration is increasing. -/
  monotone : ∀ n, level n ≤ level (n + 1)
  /-- It starts with zero. -/
  start : level 0 = ⊥

namespace Filtration

variable {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]

/-- The associated graded piece at index `n`: the quotient of consecutive subgroups. -/
def AssociatedGraded (F : Filtration A) (n : Nat) : Type u :=
  F.level (n + 1) ⧸ (F.level n).addSubgroupOf (F.level (n + 1))

/-- The order of a level is the product of the orders of the graded pieces up to it. -/
noncomputable def graded_card (F : Filtration A) (n : Nat) :
    Path (Nat.card (F.level n)) (∏ i ∈ Finset.range n, Nat.card (F.AssociatedGraded i)) :=
  Path.stepChain (by
    induction n with
    | zero => rw [F.start, Finset.prod_range_zero, AddSubgroup.card_bot]
    | succ n ih =>
        rw [Finset.prod_range_succ, ← ih, ← AddSubgroup.relIndex_bot_left,
          ← AddSubgroup.relIndex_bot_left]
        exact (AddSubgroup.relIndex_mul_relIndex ⊥ (F.level n) (F.level (n + 1)) bot_le
          (F.monotone n)).symm)

/-- A map of filtered groups that is injective and surjective on the graded pieces. -/
structure GradedIso (F : Filtration A) (G : Filtration B) (f : A →+ B) : Prop where
  /-- The map respects the filtrations. -/
  maps : ∀ n, ∀ x ∈ F.level n, f x ∈ G.level n
  /-- It is injective on the graded pieces. -/
  injective : ∀ n, ∀ x ∈ F.level (n + 1), f x ∈ G.level n → x ∈ F.level n
  /-- It is surjective on the graded pieces. -/
  surjective : ∀ n, ∀ y ∈ G.level (n + 1), ∃ x ∈ F.level (n + 1), y - f x ∈ G.level n

/-- The comparison theorem: such a map is an isomorphism on every level. -/
theorem comparison {F : Filtration A} {G : Filtration B} {f : A →+ B} (h : GradedIso F G f)
    (n : Nat) :
    (∀ x ∈ F.level n, f x = 0 → x = 0) ∧ ∀ y ∈ G.level n, ∃ x ∈ F.level n, f x = y := by
  induction n with
  | zero =>
      refine ⟨fun x hx _ => ?_, fun y hy => ⟨0, (F.level 0).zero_mem, ?_⟩⟩
      · rw [F.start] at hx
        exact AddSubgroup.mem_bot.1 hx
      · rw [G.start] at hy
        rw [map_zero, AddSubgroup.mem_bot.1 hy]
  | succ n ih =>
      constructor
      · intro x hx h0
        exact ih.1 x (h.injective n x hx (by rw [h0]; exact (G.level n).zero_mem)) h0
      · intro y hy
        obtain ⟨x, hx, h1⟩ := h.surjective n y hy
        obtain ⟨x', hx', h2⟩ := ih.2 _ h1
        exact ⟨x' + x, (F.level (n + 1)).add_mem (F.monotone n hx') hx, by
          rw [map_add, h2, sub_add_cancel]⟩

end Filtration

/-- The graded pieces don't determine the group: `ℤ/4` with the subgroup generated by 2 and
`ℤ/2 × ℤ/2` with the first factor both have pieces of orders 2 and 2, and the groups are not
isomorphic. -/
theorem extension_problem :
    Nat.card (AddSubgroup.zmultiples (2 : ZMod 4)) = 2 ∧
      (AddSubgroup.zmultiples (2 : ZMod 4)).index = 2 ∧
      Nat.card (AddSubgroup.zmultiples ((1, 0) : ZMod 2 × ZMod 2)) = 2 ∧
      (AddSubgroup.zmultiples ((1, 0) : ZMod 2 × ZMod 2)).index = 2 ∧
      ¬ Nonempty (ZMod 4 ≃+ ZMod 2 × ZMod 2) := by
  have o1 : addOrderOf (2 : ZMod 4) = 2 := addOrderOf_eq_prime (by decide) (by decide)
  have o2 : addOrderOf ((1, 0) : ZMod 2 × ZMod 2) = 2 :=
    addOrderOf_eq_prime (by decide) (by decide)
  have c1 : Nat.card (AddSubgroup.zmultiples (2 : ZMod 4)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_zmultiples, o1]
  have c2 : Nat.card (AddSubgroup.zmultiples ((1, 0) : ZMod 2 × ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_zmultiples, o2]
  refine ⟨c1, ?_, c2, ?_, ?_⟩
  · have h := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (2 : ZMod 4))
    rw [c1, Nat.card_eq_fintype_card, ZMod.card] at h
    omega
  · have h := AddSubgroup.card_mul_index (AddSubgroup.zmultiples ((1, 0) : ZMod 2 × ZMod 2))
    rw [c2, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card] at h
    omega
  · rintro ⟨e⟩
    have h : (1 : ZMod 4) + 1 = 0 := e.injective (by
      rw [map_add, map_zero]
      exact (show ∀ x : ZMod 2 × ZMod 2, x + x = 0 by decide) _)
    exact absurd h (by decide)

/-! ## The trivial page -/

/-- The trivial spectral page with all terms PUnit. -/
noncomputable def trivialSpectralPage (r : Nat) : SpectralPage.{0} r where
  term := fun _ _ => PUnit
  zero := fun _ _ => PUnit.unit
  d := fun _ _ _ => PUnit.unit
  d_squared_zero := fun _ _ _ => Path.refl _

end Algebra
end Path
end ComputationalPaths
