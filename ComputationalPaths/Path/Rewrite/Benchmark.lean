/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.GroupoidConfluence
import ComputationalPaths.Path.Rewrite.WordProblem
import ComputationalPaths.Path.Rewrite.Squier
import ComputationalPaths.Path.Polygraph.ThreeCells
import ComputationalPaths.Path.Rewrite.NormByEval
import ComputationalPaths.Path.Rewrite.CriticalPairEnum
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Benchmark and Metrics for the Computational Paths Formalization

This module collects numbers and examples about the groupoid rewrite system on
abstract expressions:

1. **Counts**: rules and congruences of the two rewrite relations, and families of
   critical pairs.  Each count is the length of a list that is proved to have no
   repetition and to contain every name that occurs.
2. **Expression sizes** of three families of expressions
3. **Examples**: specific expressions and their normal forms

The sizes of the modules and the number of definitions and theorems are not counted.

## References

- de Queiroz, de Oliveira & Ramos, "Propositional equality, identity types,
  and direct computational paths"
-/

namespace ComputationalPaths.Path.Rewrite.Benchmark

open GroupoidTRS (Expr)
open GroupoidConfluence (CStep CRTC CRTCN ExprRwEq canon toRW rwToExpr Gen
  Reduced rwAppend rwInv confluence cstep_termination reach_canon
  normalFormSteps normalFormSteps_spec
  toRW_invariant exprRwEq_of_crtc toRW_eq_iff_exprRwEq)

/-! ## TRS Statistics -/

/-- Names of the constructors of `CStep`: the ten rules and the three congruences. -/
inductive StepName where
  | rule (r : Polygraph.RuleName)
  | symm_congr | trans_congr_left | trans_congr_right
  deriving DecidableEq, Repr

/-- The constructor that a step of the completed system ends in. -/
def cstepName {p q : Expr} : CStep p q → StepName
  | .symm_refl => .rule .symm_refl
  | .symm_symm _ => .rule .symm_symm
  | .trans_refl_left _ => .rule .trans_refl_left
  | .trans_refl_right _ => .rule .trans_refl_right
  | .trans_symm _ => .rule .trans_symm
  | .symm_trans _ => .rule .symm_trans
  | .symm_trans_congr _ _ => .rule .symm_trans_congr
  | .trans_assoc _ _ _ => .rule .trans_assoc
  | .trans_cancel_left _ _ => .rule .trans_cancel_left
  | .trans_cancel_right _ _ => .rule .trans_cancel_right
  | .symm_congr _ => .symm_congr
  | .trans_congr_left _ _ => .trans_congr_left
  | .trans_congr_right _ _ => .trans_congr_right

/-- The constructor that a step of the base system ends in. -/
def baseStepName {p q : Expr} : GroupoidTRS.Expr.Step p q → StepName
  | .symm_refl => .rule .symm_refl
  | .symm_symm _ => .rule .symm_symm
  | .trans_refl_left _ => .rule .trans_refl_left
  | .trans_refl_right _ => .rule .trans_refl_right
  | .trans_symm _ => .rule .trans_symm
  | .symm_trans _ => .rule .symm_trans
  | .symm_trans_congr _ _ => .rule .symm_trans_congr
  | .trans_assoc _ _ _ => .rule .trans_assoc
  | .symm_congr _ => .symm_congr
  | .trans_congr_left _ _ => .trans_congr_left
  | .trans_congr_right _ _ => .trans_congr_right

/-- Every constructor name of `CStep` is the name of some step. -/
theorem cstepName_surjective (n : StepName) :
    ∃ (p q : Expr) (s : CStep p q), cstepName s = n := by
  cases n with
  | rule r =>
    cases r with
    | symm_refl => exact ⟨_, _, .symm_refl, rfl⟩
    | symm_symm => exact ⟨_, _, .symm_symm .refl, rfl⟩
    | trans_refl_left => exact ⟨_, _, .trans_refl_left .refl, rfl⟩
    | trans_refl_right => exact ⟨_, _, .trans_refl_right .refl, rfl⟩
    | trans_symm => exact ⟨_, _, .trans_symm .refl, rfl⟩
    | symm_trans => exact ⟨_, _, .symm_trans .refl, rfl⟩
    | symm_trans_congr => exact ⟨_, _, .symm_trans_congr .refl .refl, rfl⟩
    | trans_assoc => exact ⟨_, _, .trans_assoc .refl .refl .refl, rfl⟩
    | trans_cancel_left => exact ⟨_, _, .trans_cancel_left .refl .refl, rfl⟩
    | trans_cancel_right => exact ⟨_, _, .trans_cancel_right .refl .refl, rfl⟩
  | symm_congr => exact ⟨_, _, .symm_congr .symm_refl, rfl⟩
  | trans_congr_left => exact ⟨_, _, .trans_congr_left .refl .symm_refl, rfl⟩
  | trans_congr_right => exact ⟨_, _, .trans_congr_right .refl .symm_refl, rfl⟩

/-- The base groupoid TRS has 8 rules: the names of the rules that occur in its steps form a
list of length 8 without repetition. -/
theorem base_rule_count :
    ∃ l : List Polygraph.RuleName, l.length = 8 ∧ l.Nodup ∧
      ∀ r, r ∈ l ↔ ∃ (p q : Expr) (s : GroupoidTRS.Expr.Step p q),
        baseStepName s = .rule r := by
  refine ⟨[.symm_refl, .symm_symm, .trans_refl_left, .trans_refl_right, .trans_symm,
    .symm_trans, .symm_trans_congr, .trans_assoc], rfl, by decide, fun r => ⟨fun h => ?_, ?_⟩⟩
  · cases r with
    | symm_refl => exact ⟨_, _, .symm_refl, rfl⟩
    | symm_symm => exact ⟨_, _, .symm_symm .refl, rfl⟩
    | trans_refl_left => exact ⟨_, _, .trans_refl_left .refl, rfl⟩
    | trans_refl_right => exact ⟨_, _, .trans_refl_right .refl, rfl⟩
    | trans_symm => exact ⟨_, _, .trans_symm .refl, rfl⟩
    | symm_trans => exact ⟨_, _, .symm_trans .refl, rfl⟩
    | symm_trans_congr => exact ⟨_, _, .symm_trans_congr .refl .refl, rfl⟩
    | trans_assoc => exact ⟨_, _, .trans_assoc .refl .refl .refl, rfl⟩
    | trans_cancel_left => exact absurd h (by decide)
    | trans_cancel_right => exact absurd h (by decide)
  · rintro ⟨p, q, s, h⟩
    cases s <;> first | (cases h; done) | (cases h; decide)

/-- The completed TRS has 10 rules (8 base + 2 cancellation), and each occurs in a step. -/
theorem completed_rule_count :
    ∃ l : List Polygraph.RuleName, l.length = 10 ∧ l.Nodup ∧
      ∀ r, r ∈ l ∧ ∃ (p q : Expr) (s : CStep p q), cstepName s = .rule r :=
  ⟨[.symm_refl, .symm_symm, .trans_refl_left, .trans_refl_right, .trans_symm, .symm_trans,
      .symm_trans_congr, .trans_assoc, .trans_cancel_left, .trans_cancel_right], rfl,
    by decide, fun r => ⟨by cases r <;> decide, cstepName_surjective (.rule r)⟩⟩

/-- The completed TRS has 3 congruence constructors: the names of its steps that aren't
rules. -/
theorem congruence_count :
    ∃ l : List StepName, l.length = 3 ∧ l.Nodup ∧
      ∀ n, n ∈ l ↔ (∀ r, n ≠ .rule r) ∧ ∃ (p q : Expr) (s : CStep p q), cstepName s = n := by
  refine ⟨[.symm_congr, .trans_congr_left, .trans_congr_right], rfl, by decide, fun n => ?_⟩
  cases n with
  | rule r => exact ⟨fun h => by simp at h, fun h => absurd rfl (h.1 r)⟩
  | _ => exact ⟨fun _ => ⟨fun _ => StepName.noConfusion, cstepName_surjective _⟩,
      fun _ => by decide⟩

/-- `CStep` has 13 constructors (10 rules + 3 congruences), and each occurs. -/
theorem total_cstep_constructors :
    ∃ l : List StepName, l.length = 13 ∧ l.Nodup ∧
      ∀ n, n ∈ l ∧ ∃ (p q : Expr) (s : CStep p q), cstepName s = n :=
  ⟨[.rule .symm_refl, .rule .symm_symm, .rule .trans_refl_left, .rule .trans_refl_right,
      .rule .trans_symm, .rule .symm_trans, .rule .symm_trans_congr, .rule .trans_assoc,
      .rule .trans_cancel_left, .rule .trans_cancel_right, .symm_congr, .trans_congr_left,
      .trans_congr_right], rfl, by decide,
    fun n => ⟨by rcases n with r | _ | _ | _ <;> (try cases r) <;> decide,
      cstepName_surjective n⟩⟩

/-! ## Expression Complexity Examples -/

/-- Build a right-associated chain of atoms: `trans a₀ (trans a₁ (... aₙ))`. -/
noncomputable def atomChain : Nat → Expr
  | 0 => .atom 0
  | n + 1 => .trans (.atom n) (atomChain n)

/-- Build a deeply nested symm tower: `symm (symm (... (atom 0)))`. -/
noncomputable def symmTower : Nat → Expr
  | 0 => .atom 0
  | n + 1 => .symm (symmTower n)

/-- Build a left-associated chain: `trans (trans (... (trans a₀ a₁)) ...) aₙ`. -/
noncomputable def leftChain : Nat → Expr
  | 0 => .atom 0
  | n + 1 => .trans (leftChain n) (.atom (n + 1))

/-- Size of atom chain. -/
theorem atomChain_size (n : Nat) : (atomChain n).size = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [atomChain, Expr.size, ih]; omega

/-- Size of symm tower. -/
theorem symmTower_size (n : Nat) : (symmTower n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [symmTower, Expr.size, ih]

/-! ## Normalization Examples

Concrete expressions and their normal forms, verified by computation. -/

/-- `trans refl (atom 0)` normalizes to `atom 0`. -/
theorem norm_ex1 : canon (.trans .refl (.atom 0)) = .atom 0 := by rfl

/-- `symm (symm (atom 0))` normalizes to `atom 0`. -/
theorem norm_ex2 : canon (.symm (.symm (.atom 0))) = .atom 0 := by rfl

/-- Two independent benchmark reductions to `atom 0` compose to a path
between their canonical normal forms. -/
noncomputable def normalization_agreement_path :
    Path
      (canon (.trans .refl (.atom 0)))
      (canon (.symm (.symm (.atom 0)))) :=
  Path.trans
    (Path.stepChain norm_ex1)
    (Path.stepChain norm_ex2.symm)

/-- The benchmark normalization comparison and its inverse cancel
coherently. -/
noncomputable def normalization_agreement_coherence :
    RwEq
      (Path.trans normalization_agreement_path
        (Path.symm normalization_agreement_path))
      (Path.refl (canon (.trans .refl (.atom 0)))) :=
  rweq_cmpA_inv_right normalization_agreement_path

/-- `trans (atom 0) (symm (atom 0))` normalizes to `refl`. -/
theorem norm_ex3 : canon (.trans (.atom 0) (.symm (.atom 0))) = .refl := by rfl

/-- `trans (symm (atom 0)) (atom 0)` normalizes to `refl`. -/
theorem norm_ex4 : canon (.trans (.symm (.atom 0)) (.atom 0)) = .refl := by rfl

/-- `trans (trans (atom 0) (atom 1)) (atom 2)` normalizes to right-associated form. -/
theorem norm_ex5 : canon (.trans (.trans (.atom 0) (.atom 1)) (.atom 2)) =
    .trans (.atom 0) (.trans (.atom 1) (.atom 2)) := by rfl

/-- `symm (trans (atom 0) (atom 1))` normalizes to `trans (symm (atom 1)) (symm (atom 0))`. -/
theorem norm_ex6 : canon (.symm (.trans (.atom 0) (.atom 1))) =
    .trans (.symm (.atom 1)) (.symm (.atom 0)) := by rfl

/-- A complex expression with cancellation. -/
theorem norm_ex7 :
    canon (.trans (.atom 0) (.trans (.symm (.atom 0)) (.atom 1))) = .atom 1 := by rfl

/-- Double symm tower normalizes. -/
theorem norm_ex8 : canon (.symm (.symm (.symm (.symm (.atom 0))))) = .atom 0 := by rfl

/-! ## Free Group Interpretation Examples -/

/-- Interpretation of `atom 0`. -/
theorem toRW_atom0 : toRW (.atom 0) = [Gen.pos 0] := rfl

/-- Interpretation of `refl`. -/
theorem toRW_refl : toRW .refl = [] := rfl

/-- Interpretation of `symm (atom 0)`. -/
theorem toRW_symm_atom0 : toRW (.symm (.atom 0)) = [Gen.neg 0] := rfl

/-- Interpretation of `trans (atom 0) (atom 1)`. -/
theorem toRW_trans_01 :
    toRW (.trans (.atom 0) (.atom 1)) = [Gen.pos 0, Gen.pos 1] := by rfl

/-- Cancellation in the free group. -/
theorem toRW_cancel :
    toRW (.trans (.atom 0) (.symm (.atom 0))) = [] := by rfl

/-! ## Word Problem Examples -/

/-- Two equivalent expressions. -/
theorem wp_ex1 : ExprRwEq (.trans (.trans (.atom 0) (.atom 1)) (.atom 2))
    (.trans (.atom 0) (.trans (.atom 1) (.atom 2))) := by
  rw [← toRW_eq_iff_exprRwEq]
  decide

/-- Two non-equivalent expressions. -/
theorem wp_ex2 : ¬ ExprRwEq (.atom 0) (.atom 1) := by
  intro h
  have := GroupoidConfluence.toRW_eq_of_exprRwEq h
  simp [toRW] at this

/-- Reflexivity example. -/
theorem wp_ex3 : ExprRwEq (.trans (.atom 0) .refl) (.atom 0) := by
  rw [← toRW_eq_iff_exprRwEq]
  decide

/-! ## Polygraph Dimension Summary -/

/-- The completed groupoid rules in numbers: ten names of rules and 48 families of critical
pairs, each list complete and without repetition.  The rules are confluent and terminate, and
two expressions are equivalent if and only if they have the same reduced word.

The cells are those listed in `Polygraph/ThreeCells.lean`: expressions, derivations, and
relations between derivations, which the critical pairs generate
(`Polygraph.CriticalPairBasis.critical_cells_connect`). -/
theorem polygraph_summary :
    -- The names of the ten rules
    (∃ l : List Polygraph.RuleName, l.length = 10 ∧ l.Nodup ∧ ∀ r, r ∈ l) ∧
    -- The 48 families of critical pairs
    (CriticalPairEnum.CPFamily.all.length = 48 ∧ CriticalPairEnum.CPFamily.all.Nodup ∧
      ∀ f, f ∈ CriticalPairEnum.CPFamily.all) ∧
    -- Confluence
    (∀ a b c : Expr, CRTC a b → CRTC a c → ∃ d, CRTC b d ∧ CRTC c d) ∧
    -- Termination
    WellFounded (fun q p : Expr => GroupoidConfluence.CStepProp p q) ∧
    -- The word problem, solved by reduced words
    (∀ e₁ e₂ : Expr, ExprRwEq e₁ e₂ ↔ toRW e₁ = toRW e₂) :=
  ⟨⟨[.symm_refl, .symm_symm, .trans_refl_left, .trans_refl_right, .trans_symm, .symm_trans,
      .symm_trans_congr, .trans_assoc, .trans_cancel_left, .trans_cancel_right], rfl,
      by decide, fun r => by cases r <;> decide⟩,
    CriticalPairEnum.critical_pair_family_count, confluence, cstep_termination,
    fun e₁ e₂ => (toRW_eq_iff_exprRwEq e₁ e₂).symm⟩

/-! ## Summary of the counts -/

/-- The counts of rules and constructors with confluence and termination of the completed
system.  The modules that it draws on:

| Module | Key Results |
|--------|-------------|
| Rewrite/GroupoidTRS | Expr, Step, termination (8 rules) |
| Rewrite/GroupoidConfluence | CStep, reduced words, confluence |
| Polygraph/ThreeCells | Names of the ten rules |
-/
theorem formalization_scale :
    -- The base system has 8 rules.
    (∃ l : List Polygraph.RuleName, l.length = 8 ∧ l.Nodup ∧
      ∀ r, r ∈ l ↔ ∃ (p q : Expr) (s : GroupoidTRS.Expr.Step p q),
        baseStepName s = .rule r) ∧
    -- The completed system has 10 rules.
    (∃ l : List Polygraph.RuleName, l.length = 10 ∧ l.Nodup ∧
      ∀ r, r ∈ l ∧ ∃ (p q : Expr) (s : CStep p q), cstepName s = .rule r) ∧
    -- `CStep` has 13 constructors.
    (∃ l : List StepName, l.length = 13 ∧ l.Nodup ∧
      ∀ n, n ∈ l ∧ ∃ (p q : Expr) (s : CStep p q), cstepName s = n) ∧
    -- The groupoid fragment is confluent.
    (∀ a b c : Expr, CRTC a b → CRTC a c → ∃ d, CRTC b d ∧ CRTC c d) ∧
    -- The groupoid fragment terminates.
    WellFounded (fun q p : Expr => GroupoidConfluence.CStepProp p q) :=
  ⟨base_rule_count, completed_rule_count, total_cstep_constructors,
    confluence, cstep_termination⟩

/-! ## NbE Benchmarks -/

/-- NbE on a deeply nested expression. -/
theorem nbe_deep : NormByEval.nbe
    (.trans (.trans (.atom 0) (.symm (.atom 0))) (.atom 1)) = .atom 1 := by
  rfl

/-- NbE on a large cancellation chain. -/
theorem nbe_cancel_chain : NormByEval.nbe
    (.trans (.atom 0) (.trans (.symm (.atom 0))
      (.trans (.atom 1) (.trans (.symm (.atom 1)) (.atom 2))))) = .atom 2 := by
  rfl

/-- NbE agrees with canon on a complex expression. -/
theorem nbe_canon_agree :
    NormByEval.nbe (.trans (.symm (.trans (.atom 0) (.atom 1))) (.atom 0)) =
    canon (.trans (.symm (.trans (.atom 0) (.atom 1))) (.atom 0)) := by
  rfl

/-! ## Critical Pair Count Verification -/

/-- Cross-reference: all critical pairs of the 48 families are joinable. -/
theorem cp_all_joinable_cross_check {f : CriticalPairEnum.CPFamily} {a b c : Expr}
    {s : CStep a b} {t : CStep a c} (k : CriticalPairEnum.CriticalPeak f s t) :
    ∃ d, CRTC b d ∧ CRTC c d :=
  CriticalPairEnum.all_critical_pairs_joinable k

end ComputationalPaths.Path.Rewrite.Benchmark
