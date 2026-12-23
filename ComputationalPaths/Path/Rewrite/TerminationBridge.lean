import ComputationalPaths.Path.Basic.Core
/-
# Path length and rule counts

This module collects facts about three things that surround the rewriting system on raw
paths: the number of steps in the trace of a path (`complexity`), the numbers that
`Termination` attaches to rule names, and the finite lists of rules and critical pairs.

**`Step` on raw paths is not well-founded.**  Every path has a step to itself
(`QuotientPathInduction.step_not_wellFounded`), and `complexity` need not decrease along a
step.  Nothing in this file proves termination of anything.  The statements that do are
about expressions:

- termination and confluence of the completed groupoid rules:
  `GroupoidConfluence.cstep_termination` and `GroupoidConfluence.confluence`;
- Newman's lemma: `GroupoidTRS.newman_lemma`;
- a recursive path ordering: `Termination.RecursivePathOrdering.PathOrder`.

## Main Results

- `complexity`: the length of a trace, and its value on each path operation
- `NewmanData.false_of_path`: the hypotheses of Newman's lemma can't hold for raw paths
- `rw_toEq_agree`: reducts of one path have the same equality proof (proof irrelevance)
- `TermConfData`, `standardTermConfData`: the lists of rules and of critical pairs, with a
  join for each pair; `standardTermConfData_counts` counts them

## References

- Newman, "On Theories with a Combinatorial Definition of Equivalence" (1942)
- Huet, "Confluent Reductions" (1980)
- de Queiroz et al., "Propositional equality, identity types, and direct
  computational paths" (2016)
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.Rw
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.Confluence
import ComputationalPaths.Path.Rewrite.Termination
import ComputationalPaths.Path.Rewrite.Normalization
import ComputationalPaths.Path.Rewrite.CriticalPairs
import Batteries.Tactic.Alias

namespace ComputationalPaths
namespace Path
namespace Rewrite
namespace TerminationBridge

open LNDEQ Termination Confluence

universe u v

variable {A : Type u} {a b c : A}

/-! ## The length of a trace

The rules of `Step` keep the endpoints of a path, but they can keep or raise the length of
its trace, so this length is not a termination measure. -/

/-- The number of steps in the trace of a path. -/
noncomputable def complexity (p : Path a b) : Nat := p.steps.length

/-- Refl has complexity 0. -/
@[simp] theorem complexity_refl (x : A) : complexity (Path.refl x) = 0 := by
  simp [complexity]

/-- ofEq has complexity 1. -/
@[simp] theorem complexity_ofEq (h : a = b) : complexity (Path.stepChain h) = 1 := by
  simp [complexity, Path.stepChain]

/-- Normalize always has complexity 1. -/
@[simp] theorem complexity_normalize (p : Path a b) :
    complexity (Path.normalize p) = 1 := by
  simp [complexity, Path.normalize]

/-- Trans has additive complexity. -/
@[simp] theorem complexity_trans (p : Path a b) (q : Path b c) :
    complexity (Path.trans p q) = complexity p + complexity q := by
  simp [complexity, Path.trans]

/-- Symm preserves complexity. -/
@[simp] theorem complexity_symm (p : Path a b) :
    complexity (Path.symm p) = complexity p := by
  simp [complexity, Path.symm, List.length_map, List.length_reverse]

/-- CongrArg preserves complexity. -/
@[simp] theorem complexity_congrArg {B : Type u} (f : A → B) (p : Path a b) :
    complexity (Path.congrArg f p) = complexity p := by
  simp [complexity, Path.congrArg, List.length_map]

/-! ## The hypotheses of Newman's lemma

Newman's lemma says that a terminating, locally confluent relation is confluent.  Its
hypotheses fail for raw paths. -/

/-- The hypotheses of Newman's lemma for `Step` between two points: local confluence and
termination.

The `termination` field cannot hold when a path from `a` to `b` exists, because
every raw path has a `Step` to itself (`NewmanData.false_of_path`).  Newman's lemma
applies to abstract expressions instead: see `GroupoidConfluence`. -/
structure NewmanData (A : Type u) (a b : A) where
  /-- Local confluence: single-step peaks close. -/
  local_conf : ∀ {p q r : Path a b},
    Step (A := A) p q → Step (A := A) p r →
    ∃ s, Rw q s ∧ Rw r s
  /-- Termination: the step relation is well-founded (no infinite chains). -/
  termination : ∀ (p : Path a b),
    ¬ ∃ (f : Nat → Path a b), f 0 = p ∧ ∀ n, Nonempty (Step (f n) (f (n + 1)))

/-- There is no Newman data between two points joined by a path. -/
theorem NewmanData.false_of_path (nd : NewmanData A a b) (p : Path a b) : False :=
  nd.termination p ⟨fun _ => p, rfl, fun _ => ⟨QuotientPathInduction.stepSelf p⟩⟩

/-- Two `Rw` chains from a common source yield paths with the same `toEq`.

⚠ This is **not** genuine confluence of the step-rewriting system: it holds for
*any* two paths `p q : Path a b` because `toEq` lands in `Eq` (a subsingleton),
so it follows immediately from `rw_toEq` (that `Rw` preserves the underlying
equality) and is independent of the `NewmanData` argument, which is unused.
For genuine (step-level) confluence of the groupoid TRS see
`GroupoidConfluence.confluence` on `Expr`. -/
theorem rw_toEq_agree' (_nd : NewmanData A a b) :
    ∀ {p q r : Path a b}, Rw p q → Rw p r →
      q.toEq = r.toEq := by
  intro p q r hpq hpr
  exact (rw_toEq hpq).symm.trans (rw_toEq hpr)

/-- Two `Rw` chains from a common source agree on `toEq`.

⚠ Proof-irrelevance fact, **not** Newman's Lemma / step confluence: `toEq`
values live in `Eq`, so any two paths with the same endpoints already agree
here.  See `rw_toEq_agree'` for the caveat and `GroupoidConfluence.confluence`
for the genuine result. -/
theorem rw_toEq_agree {p q r : Path a b}
    (hpq : Rw p q) (hpr : Rw p r) :
    q.toEq = r.toEq :=
  (rw_toEq hpq).symm.trans (rw_toEq hpr)

/-! ## The lists of rules and critical pairs -/

/-- Finite lists of all rules of `Step` and of all schemas in the catalogue of critical
pairs, a join for each schema, and the greatest rank of a rule name.

This is not termination data, in spite of the name: the ranks order the names of the rules
and say nothing about paths.  The catalogue covers overlaps of the groupoid and congruence
rules only. -/
structure TermConfData.{w} where
  /-- The rules. -/
  rules : List Rewriting.StepRule
  /-- Every rule is listed. -/
  rules_complete : ∀ r, r ∈ rules
  /-- No rule is listed twice. -/
  rules_nodup : rules.Nodup
  /-- The greatest rank of a rule name. -/
  maxRank : Nat
  /-- It is attained and not exceeded. -/
  maxRank_spec : (∃ r : Rule, Termination.Rule.rank r = maxRank) ∧
    ∀ r : Rule, Termination.Rule.rank r ≤ maxRank
  /-- The critical pairs. -/
  criticalPairs : List Rewriting.CriticalPairCase
  /-- Every schema of the catalogue is listed. -/
  criticalPairs_complete : ∀ c, c ∈ criticalPairs
  /-- No schema is listed twice. -/
  criticalPairs_nodup : criticalPairs.Nodup
  /-- The two sides of each critical pair have a common reduct. -/
  allPairsClose : ∀ c ∈ criticalPairs, Rewriting.CriticalPairCase.Statement.{w} c

/-- Number of rewrite rules. -/
def TermConfData.ruleCount (D : TermConfData.{u}) : Nat := D.rules.length

/-- Number of critical pairs. -/
def TermConfData.criticalPairCount (D : TermConfData.{u}) : Nat := D.criticalPairs.length

/-- The 77 rules of `Step` and the 33 schemas of the catalogue. -/
noncomputable def standardTermConfData : TermConfData.{u} where
  rules := Rewriting.allStepRules
  rules_complete := Rewriting.allStepRules_complete
  rules_nodup := by decide
  maxRank := 49
  maxRank_spec := ⟨⟨.xxp, rfl⟩, fun r => by cases r <;> decide⟩
  criticalPairs := Rewriting.allCriticalPairs
  criticalPairs_complete := Rewriting.allCriticalPairs_complete
  criticalPairs_nodup := by decide
  allPairsClose := fun c hc => Rewriting.all_critical_pairs_joinable c hc

/-- Each of the 33 critical pairs closes. -/
theorem standardTermConfData_close :
    ∀ c ∈ standardTermConfData.{u}.criticalPairs, Rewriting.CriticalPairCase.Statement.{u} c :=
  standardTermConfData.allPairsClose

/-- There are 77 rules and 33 critical pairs in the catalogue. -/
theorem standardTermConfData_counts :
    standardTermConfData.{u}.ruleCount = 77 ∧ standardTermConfData.{u}.criticalPairCount = 33 :=
  ⟨Rewriting.allStepRules_count, Rewriting.allCriticalPairs_count⟩

/-! ## Complexity Invariants -/

/-- The complexity measure is invariant under the toEq extraction. -/
theorem complexity_determines_trace (p q : Path a b) :
    complexity p = complexity q → p.steps.length = q.steps.length := by
  intro h; exact h

/-- A path with complexity 0 has no steps (must be refl). -/
theorem complexity_zero_iff_refl {p : Path a a} :
    complexity p = 0 ↔ p.steps = [] := by
  simp [complexity]

/-- A path with complexity 1 has exactly one step (consistent with ofEq). -/
theorem complexity_one_steps {p : Path a b} (h : complexity p = 1) :
    p.steps.length = 1 := h

/-! ## Trace length along concrete rules

These five rules keep the length of the trace. -/

/-- `symm_refl` keeps the length: both sides have length 0. -/
theorem symm_refl_complexity (x : A) :
    complexity (Path.symm (Path.refl x)) = complexity (Path.refl x) := by
  simp [complexity]

/-- `trans_refl_left` keeps the length. -/
theorem trans_refl_left_complexity (p : Path a b) :
    complexity (Path.trans (Path.refl a) p) = complexity p := by
  simp [complexity]

/-- `trans_refl_right` keeps the length. -/
theorem trans_refl_right_complexity (p : Path a b) :
    complexity (Path.trans p (Path.refl b)) = complexity p := by
  simp [complexity]

/-- `symm_symm` keeps the length. -/
theorem symm_symm_complexity (p : Path a b) :
    complexity (Path.symm (Path.symm p)) = complexity p := by
  simp [complexity]

/-- `trans_assoc` keeps the length. -/
theorem trans_assoc_complexity (p : Path a b) (q : Path b c) (r : Path c d) :
    complexity (Path.trans (Path.trans p q) r) =
    complexity (Path.trans p (Path.trans q r)) := by
  simp [complexity]

/-! ## The rank measure and path length -/

/-- `pathTerm p` holds the step length of `p` as its symbol. -/
theorem rank_pathTerm_eq (p : Path a b) :
    RecursivePathOrdering.LNDEQ.pathTerm p =
      { symbol := RecursivePathOrdering.Symbol.pathLen (Path.stepsLength p)
      , pathLenSum := 0 } := rfl

/-- The canonical term has measure 0. -/
theorem rank_canonical_measure :
    RecursivePathOrdering.canonicalTerm.measure = 0 := by
  simp [RecursivePathOrdering.canonicalTerm, RecursivePathOrdering.Term.measure]

/-- Every instantiation has positive measure. -/
theorem rank_inst_pos (i : Instantiation) :
    0 < (RecursivePathOrdering.LNDEQ.instRankTerm i).measure :=
  instMeasure_pos i

@[deprecated rank_pathTerm_eq (since := "2026-12-23")]
alias rpo_pathTerm_measure := rank_pathTerm_eq
@[deprecated rank_canonical_measure (since := "2026-12-23")]
alias rpo_canonical_measure := rank_canonical_measure
@[deprecated rank_inst_pos (since := "2026-12-23")]
alias rpo_inst_pos := rank_inst_pos

/-! ## Trace length and the path operations -/

/-- `congrArg` keeps the length of the trace. -/
theorem congrArg_preserves_complexity {B : Type u}
    (f : A → B) (p : Path a b) :
    complexity (Path.congrArg f p) = complexity p :=
  complexity_congrArg f p

/-- `symm` keeps the length of the trace. -/
theorem symm_preserves_complexity (p : Path a b) :
    complexity (Path.symm p) = complexity p :=
  complexity_symm p

/-- The length of a composition is the sum of the lengths. -/
theorem trans_complexity_additive (p : Path a b) (q : Path b c) :
    complexity (Path.trans p q) = complexity p + complexity q :=
  complexity_trans p q

/-! ## Derivation Length Bounds -/

/-- `derivationMeasure` of a list is at least its length. -/
theorem derivation_length_bound (xs : List Instantiation) :
    xs.length ≤ derivationMeasure xs := by
  induction xs with
  | nil => simp [derivationMeasure]
  | cons i xs ih =>
    rw [derivationMeasure_cons]
    simp [List.length_cons]
    have hpos := instMeasure_pos i
    omega

/-- Empty derivations have zero measure. -/
theorem empty_derivation_measure : derivationMeasure [] = 0 :=
  derivationMeasure_nil

/-- Non-empty derivations have positive measure. -/
theorem nonempty_derivation_pos (i : Instantiation) (xs : List Instantiation) :
    0 < derivationMeasure (i :: xs) :=
  derivationMeasure_pos_of_cons i xs

/-- Appending derivations adds their measures. -/
theorem derivation_measure_append (xs ys : List Instantiation) :
    derivationMeasure (xs ++ ys) = derivationMeasure xs + derivationMeasure ys :=
  derivationMeasure_append xs ys

end TerminationBridge
end Rewrite
end Path
end ComputationalPaths
