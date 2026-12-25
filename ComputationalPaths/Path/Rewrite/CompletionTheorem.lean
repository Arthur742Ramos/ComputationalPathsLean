/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.AbstractConfluence
import ComputationalPaths.Path.Rewrite.CriticalPairs
import ComputationalPaths.Path.Rewrite.KnuthBendix
import ComputationalPaths.Path.Rewrite.HomotopyBases
import ComputationalPaths.Path.Rewrite.TraceCollapse

/-!
# Consequences of an assumed complete rewrite system

`CompleteStepSystem a b` asks for normal forms and termination of `Path.Step`
on the paths from `a` to `b`.  It has no instances when such a path exists
(`CompleteStepSystem.false_of_path`), so results about such a system say nothing
there.  No completion theorem is proved here.

Independent of it: `hasFiniteCriticalPairs`,
`knuthBendix_stepShapeRel_wellFounded` and `completion_critical_pairs_joinable`,
which restate results from the imported files.
-/

namespace ComputationalPaths.Path.Rewriting

open ComputationalPaths.Confluence
open ComputationalPaths.Rewriting (StepShapeRel stepShapeRel_wellFounded)

universe u

/-- A complete Step-rewriting package for fixed endpoints.

The `termination` field cannot be satisfied when a path from `a` to `b` exists,
because every raw path has a `Step` to itself; see
`CompleteStepSystem.false_of_path`.  The complete system that does exist is the
completed groupoid fragment on abstract expressions, in
`GroupoidConfluence.lean`. -/
structure CompleteStepSystem {A : Type u} (a b : A) where
  NF : Type u
  nf : Path a b → NF
  nf_decEq : DecidableEq NF
  termination : WellFounded (fun y x : Path a b => Nonempty (Path.Step x y))
  localConfluence : StepLocallyConfluent (A := A) (a := a) (b := b)
  sound : ∀ {p q : Path a b}, RwEq p q → nf p = nf q
  complete : ∀ {p q : Path a b}, nf p = nf q → RwEq p q

attribute [instance] CompleteStepSystem.nf_decEq

/-- There is no complete Step system between two points joined by a path. -/
theorem CompleteStepSystem.false_of_path {A : Type u} {a b : A}
    (S : CompleteStepSystem (A := A) a b) (p : Path a b) : False :=
  QuotientPathInduction.step_not_wellFounded p S.termination

/-- Normal-form representative of an `RwEq` class. -/
abbrev RwEqClass {A : Type u} {a b : A}
    (S : CompleteStepSystem (A := A) a b) : Type u :=
  S.NF

noncomputable instance {A : Type u} {a b : A}
    (S : CompleteStepSystem (A := A) a b) :
    DecidableEq (RwEqClass S) :=
  S.nf_decEq

/-- Class map sending each path to its unique normal-form representative. -/
noncomputable def CompleteStepSystem.classOf {A : Type u} {a b : A}
    (S : CompleteStepSystem (A := A) a b) (p : Path a b) :
    RwEqClass S :=
  S.nf p

/-- Completeness as the normal-form characterization of rewrite equivalence. -/
theorem CompleteStepSystem.class_eq_iff_rweq {A : Type u} {a b : A}
    (S : CompleteStepSystem (A := A) a b) {p q : Path a b} :
    S.classOf p = S.classOf q ↔ RwEqProp p q := by
  constructor
  · intro h
    exact ⟨S.complete h⟩
  · intro h
    exact S.sound (rweq_of_rweqProp h)

/-- Newman's lemma specialization from `AbstractConfluence`. -/
theorem CompleteStepSystem.stepConfluent {A : Type u} {a b : A}
    (S : CompleteStepSystem (A := A) a b) :
    StepConfluent (A := A) (a := a) (b := b) :=
  step_newman_lemma (A := A) (a := a) (b := b)
    S.termination S.localConfluence

/-- Every `RwEq`-class has a unique normal-form representative. -/
theorem CompleteStepSystem.unique_normal_form_class {A : Type u} {a b : A}
    (S : CompleteStepSystem (A := A) a b) (p : Path a b) :
    ∃ nf : RwEqClass S, ∃ q : Path a b, RwEqProp p q ∧ S.classOf q = nf := by
  refine ⟨S.classOf p, ?_⟩
  exact ⟨p, ⟨RwEq.refl p⟩, rfl⟩

/-- Given an explicit `CompleteStepSystem`, deciding `RwEq` reduces to
comparing that system's normal forms.  This is not a claim about the bare
proof-erasing `Path.normalize` function. -/
noncomputable def CompleteStepSystem.decideRwEq {A : Type u} {a b : A}
    (S : CompleteStepSystem (A := A) a b)
    (p q : Path a b) : Decidable (RwEqProp p q) := by
  by_cases hnf : S.classOf p = S.classOf q
  · exact isTrue (S.complete hnf)
  · exact isFalse (fun hrweq => hnf (S.sound hrweq))

/-- Boolean word-problem solver from normal-form comparison. -/
noncomputable def CompleteStepSystem.decideRwEqBool {A : Type u} {a b : A}
    (S : CompleteStepSystem (A := A) a b)
    (p q : Path a b) : Bool :=
  decide (S.classOf p = S.classOf q)

/-- Correctness of the normal-form word-problem decision. -/
theorem CompleteStepSystem.decideRwEqBool_spec {A : Type u} {a b : A}
    (S : CompleteStepSystem (A := A) a b) (p q : Path a b) :
    S.decideRwEqBool p q = true ↔ RwEqProp p q := by
  simp [CompleteStepSystem.decideRwEqBool, S.class_eq_iff_rweq]

/-- A fork diagram of Step-rewrite chains from a common source. -/
structure RewriteFork {A : Type u} {a b : A} where
  source : Path a b
  left : Path a b
  right : Path a b
  left_rw : Rw source left
  right_rw : Rw source right

/-- Completeness implies coherence: every rewrite fork commutes via normal forms. -/
theorem CompleteStepSystem.fork_commutes {A : Type u} {a b : A}
    (S : CompleteStepSystem (A := A) a b)
    (D : RewriteFork (A := A) (a := a) (b := b)) :
    S.classOf D.left = S.classOf D.right := by
  have hLeft : RwEq D.source D.left := rweq_of_rw D.left_rw
  have hRight : RwEq D.source D.right := rweq_of_rw D.right_rw
  have hFork : RwEq D.left D.right :=
    rweq_trans (rweq_symm hLeft) hRight
  exact S.sound hFork

/-- The catalogued critical-pair schemas form a finite list. -/
noncomputable def HasFiniteCriticalPairs : Prop :=
  ∃ criticals : List CriticalPairCase, ∀ c : CriticalPairCase, c ∈ criticals

theorem hasFiniteCriticalPairs : HasFiniteCriticalPairs :=
  ⟨allCriticalPairs, allCriticalPairs_complete⟩

/-- Knuth-Bendix bridge: the rule-shape instances form a well-founded relation.
This is not termination of the 77 rules; see `StepShapeRel`. -/
theorem knuthBendix_stepShapeRel_wellFounded : WellFounded StepShapeRel :=
  stepShapeRel_wellFounded

/-- Completion payload from critical-pair analysis. -/
theorem completion_critical_pairs_joinable :
    ∀ c ∈ allCriticalPairs, c.Statement :=
  all_critical_pairs_joinable

end ComputationalPaths.Path.Rewriting
