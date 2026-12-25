/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.PathTactic

/-!
# Path Tactic Examples and Tests

This module provides examples and tests demonstrating the path tactics
from PathTactic.lean. It serves as both documentation and regression tests.

## Contents

1. Basic tactic examples (path_rfl, path_symm, path_simp)
2. Transitivity examples (path_trans, path_trans_via)
3. Congruence examples (path_congr_left, path_congr_right)
4. Structural examples (path_cancel_*)
5. Advanced automation (path_auto)
6. Normalization examples (path_normalize)
7. Calc notation examples

## Usage

Import this module and run `lake build` to verify all examples work.
-/

namespace ComputationalPaths
namespace Path
namespace TacticExamples

open Tactic

variable {A : Type} {a b c d : A}

/-! ## 1. Basic Tactic Examples -/

/-- `path_rfl` closes reflexive RwEq goals. -/
noncomputable example (p : Path a b) : RwEq p p := by path_rfl

/-- `path_symm` applies symmetry to RwEq goals. -/
noncomputable example (p q : Path a b) (h : RwEq p q) : RwEq q p := by
  path_symm
  exact h

/-- `path_simp` simplifies using groupoid laws. -/
noncomputable example (p : Path a b) : RwEq (trans (refl a) p) p := by path_simp

noncomputable example (p : Path a b) : RwEq (trans p (refl b)) p := by exact rweq_cmpA_refl_right p

noncomputable example (p : Path a b) : RwEq (symm (symm p)) p := by exact rweq_ss p

noncomputable example : RwEq (symm (refl a)) (refl a) := by exact rweq_sr a

/-! ## 2. Transitivity Examples -/

/-- `path_trans h` uses hypothesis h for transitivity. -/
noncomputable example (p q r : Path a b) (h1 : RwEq p q) (h2 : RwEq q r) : RwEq p r := by
  exact rweq_trans h1 h2

/-- `path_trans_via` specifies an explicit intermediate path. -/
noncomputable example (p : Path a b) : RwEq (trans (refl a) p) p := by
  path_trans_via (trans (refl a) p)
  · path_rfl
  · exact rweq_cmpA_refl_left p

/-! ## 3. Congruence Examples -/

/-- `path_congr_left` applies congruence on the left of trans. -/
noncomputable example (p p' : Path a b) (q : Path b c) (h : RwEq p p') :
    RwEq (trans p q) (trans p' q) := by
  path_congr_left h

/-- `path_congr_right` applies congruence on the right of trans. -/
noncomputable example (p : Path a b) (q q' : Path b c) (h : RwEq q q') :
    RwEq (trans p q) (trans p q') := by
  path_congr_right h

/-- Congruence on both sides via rweq_trans_congr. -/
noncomputable example (p p' : Path a b) (q q' : Path b c) (hp : RwEq p p') (hq : RwEq q q') :
    RwEq (trans p q) (trans p' q') := by
  exact rweq_trans_congr hp hq

/-! ## 4. Structural Examples -/

/-- Associativity via rweq_tt. -/
noncomputable example (p : Path a b) (q : Path b c) (r : Path c d) :
    RwEq (trans (trans p q) r) (trans p (trans q r)) := by
  exact rweq_tt p q r

/-- Left unit elimination. -/
noncomputable example (p : Path a b) : RwEq (trans (refl a) p) p := by
  exact rweq_cmpA_refl_left p

/-- Right unit elimination. -/
noncomputable example (p : Path a b) : RwEq (trans p (refl b)) p := by
  exact rweq_cmpA_refl_right p

/-- `path_cancel_left` cancels inverse on left. -/
noncomputable example (p : Path a b) : RwEq (trans (symm p) p) (refl b) := by
  path_cancel_left

/-- `path_cancel_right` cancels inverse on right. -/
noncomputable example (p : Path a b) : RwEq (trans p (symm p)) (refl a) := by
  path_cancel_right

/-! ## 5. Advanced Automation Examples -/

/-- `path_auto` handles simple cases. -/
noncomputable example (p : Path a b) : RwEq (trans (refl a) p) p := by
  path_auto

/-- Double symm simplification. -/
noncomputable example (p : Path a b) : RwEq (symm (symm p)) p := by
  exact rweq_ss p

/-- Associativity directly. -/
noncomputable example (p : Path a b) (q : Path b c) (r : Path c d) :
    RwEq (trans (trans p q) r) (trans p (trans q r)) := by
  exact rweq_tt p q r

/-! ## 6. Normalization Examples -/

/-- `path_normalize` rewrites to canonical form. -/
noncomputable example (p : Path a b) (q : Path b c) (r : Path c d) :
    RwEq (trans (trans p q) r) (trans p (trans q r)) := by
  path_normalize

noncomputable example (p : Path a b) :
    RwEq (trans p (refl b)) p := by
  path_normalize

noncomputable example (p : Path a b) :
    RwEq (symm (symm p)) p := by
  path_normalize

/-! ## 7. Beta/Eta Examples -/

/-- Product fst beta. -/
noncomputable example {α β : Type} {a₁ a₂ : α} {b₁ b₂ : β}
    (p : Path a₁ a₂) (q : Path b₁ b₂) :
    RwEq (Path.fst (Path.prodMk p q)) p := by
  exact rweq_fst_prodMk p q

/-- Product snd beta. -/
noncomputable example {α β : Type} {a₁ a₂ : α} {b₁ b₂ : β}
    (p : Path a₁ a₂) (q : Path b₁ b₂) :
    RwEq (Path.snd (Path.prodMk p q)) q := by
  exact rweq_snd_prodMk p q

/-- Product eta expansion. -/
noncomputable example {α β : Type} {a₁ a₂ : α} {b₁ b₂ : β}
    (p : Path (A := α × β) (a₁, b₁) (a₂, b₂)) :
    RwEq (Path.prodMk (Path.fst p) (Path.snd p)) p := by
  path_eta

/-! ## 8. Calc Notation Examples -/

/-- The ≈ notation and Trans instance enable calc chains for RwEq. -/
noncomputable example (p : Path a b) (q : Path b c) :
    trans (refl a) (trans p q) ≈ trans p q :=
  calc trans (refl a) (trans p q)
    _ ≈ trans p q := rweq_cmpA_refl_left _

noncomputable example (p : Path a b) :
    trans (refl a) (trans p (refl b)) ≈ p :=
  calc trans (refl a) (trans p (refl b))
    _ ≈ trans p (refl b) := rweq_cmpA_refl_left _
    _ ≈ p := rweq_cmpA_refl_right _

/-! ## 9. Complex Combined Examples -/

/-- Triangle identity: (p · p⁻¹) · p = p. -/
noncomputable example (p : Path a b) :
    trans (trans p (symm p)) p ≈ p := by
  apply rweq_trans (rweq_tt p (symm p) p)
  calc trans p (trans (symm p) p)
    _ ≈ trans p (refl b) := rweq_trans_congr_right p (rweq_cmpA_inv_left p)
    _ ≈ p := rweq_cmpA_refl_right p

/-- Symm distributes over trans (reversed). -/
noncomputable example (p : Path a b) (q : Path b c) :
    symm (trans p q) ≈ trans (symm q) (symm p) := by
  exact rweq_symm_trans_congr

/-- CongrArg preserves RwEq. -/
noncomputable example {B : Type} (f : A → B) (p q : Path a b) (h : RwEq p q) :
    congrArg f p ≈ congrArg f q := by
  exact rweq_congrArg_of_rweq f h

/-- CongrArg of refl is refl. -/
noncomputable example {B : Type} (f : A → B) (a : A) :
    congrArg f (refl a) ≈ refl (f a) := by
  path_rfl

/-! ## 10. New Structural Tactics -/

/-- `path_inv_inv` handles double inverse: σ(σ(p)) ≈ p. -/
noncomputable example (p : Path a b) : symm (symm p) ≈ p := by
  path_inv_inv

/-- `path_symm_refl` handles symm of refl: σ(ρ) ≈ ρ. -/
noncomputable example : symm (refl a) ≈ refl a := by
  path_symm_refl

/-- `path_inv_distr` distributes symm over trans: σ(p·q) ≈ σ(q)·σ(p). -/
noncomputable example (p : Path a b) (q : Path b c) :
    symm (trans p q) ≈ trans (symm q) (symm p) := by
  path_inv_distr

/-- `path_congr_symm` applies symm congruence. -/
noncomputable example (p q : Path a b) (h : RwEq p q) :
    symm p ≈ symm q := by
  path_congr_symm h

/-- `path_congrArg f, h` applies congrArg congruence (comma-separated syntax). -/
noncomputable example {B : Type} (f : A → B) (p q : Path a b) (h : RwEq p q) :
    congrArg f p ≈ congrArg f q := by
  path_congrArg f, h

/-- Combined: inverse distribution then apply congruence. -/
noncomputable example (p : Path a b) (q : Path b c) :
    symm (symm (trans p q)) ≈ trans p q := by
  path_inv_inv

/-- Inverse distribution is useful for deriving left inverse from right. -/
noncomputable example (p : Path a b) :
    symm (trans p (symm p)) ≈ trans (symm (symm p)) (symm p) := by
  path_inv_distr

/-! ## 11. Combined Transitivity-Congruence Examples (Using Macros)

These examples demonstrate the multi-argument macros for common proof patterns.
-/

/-- `path_congr h1, h2` applies congruence on both sides simultaneously. -/
noncomputable example (p p' : Path a b) (q q' : Path b c) (hp : RwEq p p') (hq : RwEq q q') :
    RwEq (trans p q) (trans p' q') := by
  path_congr hp, hq

/-- `path_trans_congr_left h` applies hypothesis in left context. -/
noncomputable example (p p' : Path a b) (q : Path b c) (h : RwEq p p') :
    RwEq (trans p q) (trans p' q) := by
  path_trans_congr_left h
  path_rfl

/-- `path_trans_congr_right h` applies hypothesis in right context. -/
noncomputable example (p : Path a b) (q q' : Path b c) (h : RwEq q q') :
    RwEq (trans p q) (trans p q') := by
  path_trans_congr_right h
  path_rfl

/-- `path_both_eq h1, h2` closes goal when both sides reduce to same path. -/
noncomputable example (p q r : Path a b) (hp : RwEq p r) (hq : RwEq q r) :
    RwEq p q := by
  path_both_eq hp, hq

/-- `path_chain h1, h2` chains two hypotheses via transitivity. -/
noncomputable example (p q r : Path a b) (h1 : RwEq p q) (h2 : RwEq q r) : RwEq p r := by
  path_chain h1, h2

/-- `path_chain3 h1, h2, h3` chains three hypotheses. -/
noncomputable example (p q r s : Path a b) (h1 : RwEq p q) (h2 : RwEq q r) (h3 : RwEq r s) :
    RwEq p s := by
  path_chain3 h1, h2, h3

/-- `path_chain4 h1, h2, h3, h4` chains four hypotheses. -/
noncomputable example (p q r s t : Path a b)
    (h1 : RwEq p q) (h2 : RwEq q r) (h3 : RwEq r s) (h4 : RwEq s t) :
    RwEq p t := by
  path_chain4 h1, h2, h3, h4

/-- `path_congrArg f, h` applies congrArg congruence. -/
noncomputable example {B : Type} (f : A → B) (p q : Path a b) (h : RwEq p q) :
    RwEq (congrArg f p) (congrArg f q) := by
  path_congrArg f, h

/-- Combined macro usage: congruence then simplification. -/
noncomputable example (p : Path a b) (q : Path b c) :
    RwEq (trans (trans (refl a) p) q) (trans p q) := by
  path_trans_congr_left (rweq_cmpA_refl_left p)
  path_rfl

/-- `path_then_cancel_right` cancels right inverse in context. -/
noncomputable example (p : Path a b) (q : Path b c) :
    RwEq (trans p (trans q (symm q))) p := by
  path_then_cancel_right

/-- `path_then_cancel_left` cancels left inverse in context. -/
noncomputable example (p : Path a b) (q : Path b a) :
    RwEq (trans (trans (symm q) q) p) p := by
  path_then_cancel_left

/-! ## 12. The Normalizer

These goals need the normalizer: none is closed by reflexivity alone. The
`fail_if_success` tests check that it proves only what its rules give. By
`rweqAny` those goals do have proofs, but not from these rules. -/

section Normalizer

variable {B : Type} (f : A → B)

noncomputable example (p : Path a b) (q : Path b c) :
    trans (trans p (refl b)) q ≈ trans p q := by path_simp

noncomputable example (p : Path a b) (q : Path b c) (r : Path c d) :
    trans p (trans q r) ≈ trans (trans p q) r := by path_simp

/-- Cancellation inside a chain. -/
noncomputable example (p : Path a b) (q : Path b c) (r : Path b d) :
    trans (trans p q) (trans (symm q) r) ≈ trans p r := by path_simp

noncomputable example (p : Path a b) (q : Path b c) :
    trans (symm (trans p q)) (trans p q) ≈ refl c := by path_simp

noncomputable example (p : Path a b) (q : Path b c) :
    congrArg f (trans p (trans q (symm q))) ≈ congrArg f p := by path_simp

/-- `path_simp` leaves the simplified goal when it cannot close it. -/
noncomputable example (p q : Path a b) (h : q ≈ p) : trans p (refl b) ≈ q := by
  path_simp
  guard_target =ₛ p ≈ q
  exact rweq_symm h

noncomputable example (p q : Path a b) (r : Path b c) (h : p ≈ q) :
    trans (trans p (refl b)) r ≈ trans q r := by path_simp_all

noncomputable example (p : Path a b) (q : Path b c) :
    symm (trans p (trans (refl b) q)) ≈ trans (symm q) (symm p) := by path_normalize

/-- `path_normalize` does not cancel inverses; `path_simp` does. -/
noncomputable example (p : Path a b) : trans (trans p (symm p)) p ≈ p := by
  path_normalize
  guard_target =ₛ trans p (trans (symm p) p) ≈ p
  path_simp

noncomputable example (p : Path a b) (q : Path b c) (r : Path c d) :
    trans (trans (trans p (refl b)) q) r ≈ trans (trans p q) r := by path_normalize_left

/-- `path_auto` uses hypotheses in either direction, under congruence. -/
noncomputable example (p q : Path a b) (r s : Path b c) (h : p ≈ q) (k : s ≈ r) :
    symm (trans p (trans r (refl c))) ≈ symm (trans q s) := by path_auto

/-- A hypothesis that matches only after both are normalized. -/
noncomputable example (p : Path a b) (q : Path b c) (r : Path c d) (s : Path a d)
    (h : trans (trans p q) r ≈ s) : trans p (trans q (trans (refl c) r)) ≈ s := by path_auto

/-- Beta inside a chain. -/
noncomputable example {a₁ a₂ : A} {b₁ b₂ : B} (p : Path a₁ a₂) (q : Path b₁ b₂) :
    trans (Path.fst (Path.prodMk p q)) (refl a₂) ≈ p := by path_auto

noncomputable example {a₁ a₂ : A} {b₁ b₂ : B} (p : Path a₁ a₂) (q : Path b₁ b₂) :
    Path.fst (Path.prodMk p q) ≈ p := by path_beta

noncomputable example {f g : A → B} (p : (x : A) → Path (f x) (g x)) (a : A) :
    congrArg (fun h => h a) (lamCongr p) ≈ p a := by path_beta

/-- `path_auto!` chains hypotheses by rewriting with them. -/
noncomputable example (p q r : Path a b) (s : Path b c) (h : p ≈ q) (k : q ≈ r) :
    trans p s ≈ trans r s := by
  fail_if_success path_auto
  path_auto!

noncomputable example (p : Path a b) (q : Path b c) (r : Path c d) (t : Path a d)
    (h : trans (trans p q) r ≈ t) : trans (trans p q) r ≈ t := by
  path_assoc
  path_assoc_left
  exact h

noncomputable example (p q : Path a b) (h : p ≈ q) : trans (trans (refl a) p) (refl b) ≈ q := by
  path_unit_right
  path_unit_left
  exact h

/-- Unrelated parallel paths are not identified. -/
noncomputable example (p q : Path a b) (h : Unit → p ≈ q) : p ≈ q := by
  fail_if_success path_simp
  fail_if_success path_normalize
  fail_if_success path_auto
  fail_if_success path_auto!
  fail_if_success path_decide
  exact h ()

/-- A looping pair of hypotheses is reported, not followed forever. -/
noncomputable example (p q r : Path a b) (h : p ≈ q) (_k : q ≈ p) (l : q ≈ r) : p ≈ r := by
  fail_if_success path_simp_all
  exact rweq_trans h l

/-- `path_auto` normalizes hypotheses even when the goal is already normal. -/
noncomputable example (p q : Path a b) (h : trans p (refl b) ≈ q) : p ≈ q := by path_auto

/-- A left-nested chain of `n + 1` loops, and the right-nested one. -/
local macro "left_chain" p:ident n:num : term => do
  let mut e ← `($p 0)
  for i in [0:n.getNat] do e ← `(Path.trans $e ($p $(Lean.quote (i + 1))))
  return e

local macro "right_chain" p:ident n:num : term => do
  let mut e ← `($p $n)
  for i in [0:n.getNat] do e ← `(Path.trans ($p $(Lean.quote (n.getNat - 1 - i))) $e)
  return e

/-- Long chains do not run out of steps. -/
noncomputable example (p : Nat → Path a a) :
    RwEq (left_chain p 60) (right_chain p 60) := by path_simp

/-- A hypothesis that grows its own left side fails in a way `first` can catch. -/
noncomputable example (p r : Path a b) (q : Path b b) (_h : p ≈ trans p q) (k : p ≈ r) :
    p ≈ r := by
  first
  | path_simp_all
  | exact k

/-! Hypotheses match a subpath before the groupoid rules break it up. -/

noncomputable example (p : Path a b) (q : Path b c) (r : Path a c) (_h : trans p q ≈ r) :
    symm (trans p q) ≈ symm r := by path_simp_all

noncomputable example (p : Path a b) (q : Path b c) (r : Path a c) (_h : trans p q ≈ r) :
    symm (symm (trans p q)) ≈ r := by path_simp_all

noncomputable example (p : Path a b) (q : Path b c) (r : Path a c) (s : Path c d)
    (_h : trans p q ≈ r) : trans (trans p q) s ≈ trans r s := by path_simp_all

noncomputable example (p : Path a b) (q : Path b c) (r : Path a c) (_h : trans p q ≈ r) :
    congrArg f (trans p q) ≈ congrArg f r := by path_simp_all

/-- Here the hypothesis applies on one side, and cancellation then finishes. -/
noncomputable example (p : Path a b) (q : Path b c) (r : Path a c) (_h : trans p q ≈ r) :
    trans (trans p q) (symm r) ≈ refl a := by path_simp_all

/-- A hypothesis between definitionally equal paths is ignored. -/
noncomputable example (p : Path a b) : trans p (symm p) ≈ refl a := by
  let q := p
  have _h : p ≈ q := RwEq.refl p
  path_simp_all

/-! Shorthands are seen through. -/

noncomputable example {f g : A → B} (p : (x : A) → Path (f x) (g x)) (x : A) :
    Path.app (Path.lamCongr p) x ≈ p x := by path_beta

noncomputable example {a₁ a₂ : A} {b₁ b₂ : B} (p : Path (a₁, b₁) (a₂, b₂)) :
    Path.map2 Prod.mk (Path.fst p) (Path.snd p) ≈ p := by path_eta

noncomputable example (p : Path a b) (q : Path a c) :
    Path.cmpA p (Path.cmpA (Path.invA p) q) ≈ q := by path_simp

noncomputable example {a₁ a₂ a₃ : A} {b₁ b₂ b₃ : B} (p : Path (a₁, b₁) (a₂, b₂))
    (q : Path (a₂, b₂) (a₃, b₃)) :
    Path.prodMk (Path.fst (trans p q)) (Path.snd (trans p q)) ≈ trans p q := by path_auto

noncomputable example (p q : Path a b) (h : Path.cmpA p (refl b) ≈ q) : p ≈ q := by path_auto

/-! A one-step trace of a reflexive equality. -/

noncomputable example : Path.stepChain (rfl : a = a) ≈ refl a := by path_beta

noncomputable example (p : Path a b) : trans (Path.stepChain (rfl : a = a)) p ≈ p := by path_auto

end Normalizer

/-! ## Summary

This module demonstrates:

1. **Basic tactics** work for simple groupoid laws
2. **Transitivity** via rweq_trans and path_trans_via
3. **Congruence tactics** handle structural reasoning
4. **Structural lemmas** (rweq_tt, rweq_cmpA_*, etc.)
5. **path_simp**, **path_normalize** and **path_auto** normalize both sides
6. **Beta/Eta** lemmas for products
7. **Calc notation** with ≈ enables clean equational proofs
8. **New structural tactics** (path_inv_inv, path_symm_refl, path_inv_distr)
9. **New congruence tactics** (path_congr_symm, path_congrArg)
10. **Combined tactics** (path_trans_congr_*, path_both_eq, path_chain, path_then_cancel_*)

All examples build without `sorry` as regression tests.
-/

end TacticExamples
end Path
end ComputationalPaths
