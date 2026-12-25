/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.GroupoidConfluence

/-!
# Positive words in the free group, and why there is no Garside element

`PosExpr` is the syntax of positive words: atoms, `refl` and `trans`, without `symm`.  Two
positive expressions are compared by the rewrite equivalence of the completed groupoid rules
(`ExprRwEq`).  Their free-group word is the list of their atoms, all positive, so up to that
equivalence positive expressions form the free monoid on countably many generators.

## Main results

- `toRW_toExpr`: the free-group word of a positive expression is its list of atoms.
- `posRwEq_iff_toRW`, `posRwEq_iff_toWord`: equality is equality of those words.
- `leftDiv_iff_prefix`: left divisibility is the prefix order on words.
- `comp_left_cancel`: the monoid is left cancellative.
- `exists_atom_not_leftDiv`: no expression is left divisible by every atom.
- `atom_leftDiv_unique`, `no_common_multiple_atoms`: two different atoms never both divide
  one expression.  So there is no Garside element, already for two generators.
- `leftDiv_atom_atomProduct`: the product of the first `n` atoms contains each of them, and
  only atom `0` divides it on the left.

## References

- Garside, "The braid group and other groups" (1969)
- Dehornoy et al., "Foundations of Garside Theory" (2015)
-/

namespace ComputationalPaths.Path.Polygraph.GarsideTheory

open Rewrite.GroupoidTRS (Expr)
open Rewrite.GroupoidConfluence (CStep CRTC ExprRwEq canon toRW confluence
  cstep_termination toRW_invariant toRW_invariant_rtc exprRwEq_of_crtc
  rwAppend Gen toRW_reduced reach_canon prepend_no_cancel)

/-! ## Positive Expressions -/

/-- A **positive expression** is one built without `symm`. -/
inductive PosExpr where
  | atom (n : Nat) : PosExpr
  | refl : PosExpr
  | trans (e₁ e₂ : PosExpr) : PosExpr
  deriving DecidableEq, Repr

namespace PosExpr

/-- Embed a positive expression into `Expr`. -/
@[simp] noncomputable def toExpr : PosExpr → Expr
  | .atom n => .atom n
  | .refl => .refl
  | .trans e₁ e₂ => .trans e₁.toExpr e₂.toExpr

/-- Number of atoms. -/
@[simp] noncomputable def atomCount : PosExpr → Nat
  | .atom _ => 1
  | .refl => 0
  | .trans e₁ e₂ => e₁.atomCount + e₂.atomCount

/-- Collect atom indices left to right. -/
noncomputable def toWord : PosExpr → List Nat
  | .atom n => [n]
  | .refl => []
  | .trans e₁ e₂ => e₁.toWord ++ e₂.toWord

/-- Maximum atom index + 1. -/
noncomputable def maxAtomSucc : PosExpr → Nat
  | .atom n => n + 1
  | .refl => 0
  | .trans e₁ e₂ => max e₁.maxAtomSucc e₂.maxAtomSucc

/-! ## Monoid Structure -/

/-- The composite of two positive expressions. -/
@[simp] noncomputable def comp (e₁ e₂ : PosExpr) : PosExpr := .trans e₁ e₂
/-- The unit expression. -/
@[simp] noncomputable def one : PosExpr := .refl

/-- Rewrite equivalence inherited from Expr. -/
noncomputable def PosRwEq (e₁ e₂ : PosExpr) : Prop :=
  ExprRwEq e₁.toExpr e₂.toExpr

theorem posRwEq_refl (e : PosExpr) : PosRwEq e e := ExprRwEq.refl _
theorem posRwEq_symm {e₁ e₂ : PosExpr} (h : PosRwEq e₁ e₂) : PosRwEq e₂ e₁ := ExprRwEq.symm h

/-- Left identity. -/
theorem comp_one_left (e : PosExpr) : PosRwEq (comp one e) e :=
  ExprRwEq.step (.trans_refl_left _)

/-- Right identity. -/
theorem comp_one_right (e : PosExpr) : PosRwEq (comp e one) e :=
  ExprRwEq.step (.trans_refl_right _)

/-- Associativity. -/
theorem comp_assoc (e₁ e₂ e₃ : PosExpr) :
    PosRwEq (comp (comp e₁ e₂) e₃) (comp e₁ (comp e₂ e₃)) :=
  ExprRwEq.step (.trans_assoc _ _ _)

/-! ## Fresh atoms -/

/-- An atom index ≥ maxAtomSucc does not appear in the expression's word. -/
theorem atom_not_in_word (e : PosExpr) (n : Nat) (hn : e.maxAtomSucc ≤ n) :
    n ∉ e.toWord := by
  induction e with
  | atom m =>
    simp [toWord, maxAtomSucc] at *
    omega
  | refl => simp [toWord]
  | trans e₁ e₂ ih₁ ih₂ =>
    simp only [toWord, List.mem_append, not_or, maxAtomSucc] at *
    exact ⟨ih₁ (by omega), ih₂ (by omega)⟩

/-- For any positive expression Δ, there exists an atom that does NOT
    appear in Δ's word. This witnesses that no single expression is
    divisible by all atoms. -/
theorem no_universal_divisor_witness (Δ : PosExpr) :
    ∃ n : Nat, n ∉ Δ.toWord :=
  ⟨Δ.maxAtomSucc, atom_not_in_word Δ _ (Nat.le_refl _)⟩

/-- The toWord function correctly counts atoms. -/
theorem toWord_length (e : PosExpr) : e.toWord.length = e.atomCount := by
  induction e with
  | atom _ => rfl
  | refl => rfl
  | trans e₁ e₂ ih₁ ih₂ =>
    simp [toWord, atomCount, List.length_append, ih₁, ih₂]

/-! ## The product of the first atoms -/

/-- The product of the atoms `0, ..., n-1`. -/
noncomputable def atomProduct : Nat → PosExpr
  | 0 => .refl
  | 1 => .atom 0
  | n + 2 => .trans (atomProduct (n + 1)) (.atom (n + 1))

/-- The product of `n` atoms has atom count `n`. -/
theorem atomProduct_atomCount : ∀ n, (atomProduct n).atomCount = n := by
  intro n
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
    simp [atomProduct, atomCount, atomProduct_atomCount (n + 1)]

/-- The word of `atomProduct n` is `0, ..., n-1`. -/
theorem atomProduct_toWord : ∀ n, (atomProduct n).toWord = List.range n := by
  intro n
  match n with
  | 0 => simp [atomProduct, toWord]
  | 1 => simp [atomProduct, toWord, List.range_succ]
  | n + 2 =>
    rw [atomProduct, toWord, atomProduct_toWord (n + 1), List.range_succ (n := n + 1), toWord]

/-- Each atom `i < n` appears in the word of `atomProduct n`. -/
theorem atomProduct_contains (n i : Nat) (hi : i < n) : i ∈ (atomProduct n).toWord := by
  rw [atomProduct_toWord]
  exact List.mem_range.2 hi

/-! ## Embedding into the Free Group -/

/-- The embedding of positive expressions is faithful:
    two positive expressions are PosRwEq iff their toRW interpretations agree. -/
theorem posRwEq_iff_toRW (e₁ e₂ : PosExpr) :
    PosRwEq e₁ e₂ ↔ toRW e₁.toExpr = toRW e₂.toExpr := by
  constructor
  · exact fun h => Rewrite.GroupoidConfluence.toRW_eq_of_exprRwEq h
  · intro h
    have h₁ := exprRwEq_of_crtc (reach_canon e₁.toExpr)
    have h₂ := exprRwEq_of_crtc (reach_canon e₂.toExpr)
    have hc : canon e₁.toExpr = canon e₂.toExpr := by unfold canon; rw [h]
    exact ExprRwEq.trans h₁ (hc ▸ ExprRwEq.symm h₂)

/-! ## Left Divisibility -/

/-- `e₁` left-divides `e₂` if `e₂ ≡ trans e₁ r` for some `r`. -/
noncomputable def LeftDiv (e₁ e₂ : PosExpr) : Prop :=
  ∃ r : PosExpr, PosRwEq (comp e₁ r) e₂

/-- Left divisibility is reflexive. -/
theorem leftDiv_refl (e : PosExpr) : LeftDiv e e :=
  ⟨.refl, comp_one_right e⟩

/-- `refl` divides everything. -/
theorem refl_leftDiv (e : PosExpr) : LeftDiv .refl e :=
  ⟨e, comp_one_left e⟩

/-! ## The word of a positive expression -/

/-- Appending positive words cancels nothing. -/
theorem rwAppend_map_pos (u v : List Nat) :
    rwAppend (u.map Gen.pos) (v.map Gen.pos) = (u ++ v).map Gen.pos := by
  induction u with
  | nil => rfl
  | cons n rest ih =>
    simp only [List.map_cons, rwAppend, ih, List.cons_append]
    cases rest ++ v with
    | nil => rfl
    | cons m _ => exact prepend_no_cancel _ _ _ (by simp [Gen.inv])

/-- The free-group word of a positive expression is its list of atoms, all positive. -/
theorem toRW_toExpr (e : PosExpr) : toRW e.toExpr = e.toWord.map Gen.pos := by
  induction e with
  | atom n => simp [toExpr, toWord, toRW]
  | refl => simp [toExpr, toWord, toRW]
  | trans e₁ e₂ ih₁ ih₂ =>
    simp only [toExpr, toRW, toWord, ih₁, ih₂, rwAppend_map_pos]

/-- `toRW_toExpr` as a path between the two separately computed words. -/
noncomputable def toRWPath (e : PosExpr) :
    _root_.ComputationalPaths.Path (toRW e.toExpr) (e.toWord.map Gen.pos) :=
  _root_.ComputationalPaths.Path.stepChain (toRW_toExpr e)

/-- Positive expressions are equivalent exactly if they have the same list of atoms. -/
theorem posRwEq_iff_toWord (e₁ e₂ : PosExpr) : PosRwEq e₁ e₂ ↔ e₁.toWord = e₂.toWord := by
  rw [posRwEq_iff_toRW, toRW_toExpr, toRW_toExpr]
  exact (List.map_inj_right fun _ _ h => Gen.pos.inj h)

/-- The positive expression with a given list of atoms. -/
noncomputable def ofWord : List Nat → PosExpr
  | [] => .refl
  | n :: w => .trans (.atom n) (ofWord w)

theorem toWord_ofWord (w : List Nat) : (ofWord w).toWord = w := by
  induction w with
  | nil => simp [ofWord, toWord]
  | cons n w ih => simp [ofWord, toWord, ih]

/-- Left divisibility is the prefix order on words. -/
theorem leftDiv_iff_prefix (e₁ e₂ : PosExpr) : LeftDiv e₁ e₂ ↔ e₁.toWord <+: e₂.toWord := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r.toWord, (posRwEq_iff_toWord _ _).1 hr⟩
  · rintro ⟨t, ht⟩
    refine ⟨ofWord t, (posRwEq_iff_toWord _ _).2 ?_⟩
    simpa only [comp, toWord, toWord_ofWord] using ht

/-- Left cancellation. -/
theorem comp_left_cancel {a b c : PosExpr} (h : PosRwEq (comp a b) (comp a c)) :
    PosRwEq b c := by
  rw [posRwEq_iff_toWord] at h ⊢
  exact List.append_cancel_left (by simpa only [comp, toWord] using h)

/-! ## No Garside element -/

/-- No positive expression is left divisible by every atom. -/
theorem exists_atom_not_leftDiv (Δ : PosExpr) : ∃ n, ¬ LeftDiv (.atom n) Δ := by
  obtain ⟨n, hn⟩ := no_universal_divisor_witness Δ
  refine ⟨n, fun h => hn ?_⟩
  exact ((leftDiv_iff_prefix _ _).1 h).subset (by simp [toWord])

/-- Only one atom can divide an expression on the left. -/
theorem atom_leftDiv_unique {a b : Nat} {Δ : PosExpr}
    (ha : LeftDiv (.atom a) Δ) (hb : LeftDiv (.atom b) Δ) : a = b := by
  rw [leftDiv_iff_prefix] at ha hb
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  have h := hs.trans ht.symm
  simp only [toWord, List.cons_append, List.nil_append, List.cons.injEq] at h
  exact h.1

/-- The atoms `0` and `1` have no common right multiple, so already the free monoid on two
generators has no Garside element. -/
theorem no_common_multiple_atoms :
    ¬ ∃ Δ : PosExpr, LeftDiv (.atom 0) Δ ∧ LeftDiv (.atom 1) Δ :=
  fun ⟨_, h₀, h₁⟩ => Nat.zero_ne_one (atom_leftDiv_unique h₀ h₁)

/-- Atom `0` is the only atom that divides `atomProduct n` on the left, although every atom
below `n` occurs in it. -/
theorem leftDiv_atom_atomProduct (i n : Nat) :
    LeftDiv (.atom i) (atomProduct n) ↔ i = 0 ∧ 0 < n := by
  rw [leftDiv_iff_prefix, atomProduct_toWord]
  cases n with
  | zero => simp [toWord]
  | succ n => simp [toWord, List.range_succ_eq_map, List.cons_prefix_cons]

end PosExpr

end ComputationalPaths.Path.Polygraph.GarsideTheory
