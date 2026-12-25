/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic

/-!
# A small CCS: bisimilarity, the expansion law and Hennessy-Milner logic

`CProc` is a syntax for CCS processes with nil, prefix, choice, parallel composition and
restriction, but no relabeling and no recursion, with its transition system `LTS`.

## Key Results

- `par_tau_tau_not_nil`: two τ steps don't synchronize.  Only a send and a receive on the
  same channel do.
- `expansion_law`, `expansion_law_sync`: the expansion law for two prefixed processes, up
  to strong bisimilarity.
- `strongBisim_satisfies`: bisimilar processes satisfy the same Hennessy-Milner formulas.
  The converse is not proved.
- `strongBisim_traceEquiv`: bisimilar processes have the same traces.
- `emptyTracePath`: the path from a process to the end of a run with the empty trace.

Weak and branching bisimilarity are defined.  Weak bisimilarity is proved reflexive and
symmetric, and branching bisimilarity reflexive.
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace ProcessAlgebraDeep

open ComputationalPaths.Path

/-! ## Actions and Process Syntax -/

/-- Actions: τ (internal), channel send/receive, or named -/
inductive Action where
  | tau : Action
  | send : Nat → Action
  | recv : Nat → Action
  | name : String → Action
  deriving DecidableEq

/-- The complement of an action: send and receive on the same channel are complementary.
`tau` and named actions have no complement; they are sent to themselves, and `LTS.par_sync`
leaves them out by asking for `IsChannel`. -/
def Action.complement : Action → Action
  | Action.send n => Action.recv n
  | Action.recv n => Action.send n
  | a => a

/-- Sends and receives: the actions that can synchronize. -/
def Action.IsChannel : Action → Prop
  | Action.send _ => True
  | Action.recv _ => True
  | _ => False

/-! ## Transitions -/

/-- CCS processes without relabeling and recursion. -/
inductive CProc where
  | nil : CProc
  | act : Action → CProc → CProc
  | choice : CProc → CProc → CProc
  | par : CProc → CProc → CProc
  | restrict : Nat → CProc → CProc

namespace CProc

/-- LTS transitions for CCS processes -/
inductive LTS : CProc → Action → CProc → Prop where
  | prefix : LTS (CProc.act a P) a P
  | choice_left : LTS P a P' → LTS (CProc.choice P Q) a P'
  | choice_right : LTS Q a Q' → LTS (CProc.choice P Q) a Q'
  | par_left : LTS P a P' → LTS (CProc.par P Q) a (CProc.par P' Q)
  | par_right : LTS Q a Q' → LTS (CProc.par P Q) a (CProc.par P Q')
  | par_sync : a.IsChannel → LTS P a P' → LTS Q (Action.complement a) Q' →
      LTS (CProc.par P Q) Action.tau (CProc.par P' Q')
  | restrict : LTS P a P' → a ≠ Action.send n → a ≠ Action.recv n →
      LTS (CProc.restrict n P) a (CProc.restrict n P')

notation P " —[" a "]→ " Q => LTS P a Q

/-- Multi-step transition (trace execution) -/
inductive MultiStep : CProc → List Action → CProc → Prop where
  | empty : MultiStep P [] P
  | step : LTS P a Q → MultiStep Q t R → MultiStep P (a :: t) R

/-- The set of traces a process can perform -/
noncomputable def hasTrace (P : CProc) (t : List Action) : Prop :=
  ∃ Q, MultiStep P t Q

/-- Trace equivalence -/
noncomputable def TraceEquiv (P Q : CProc) : Prop :=
  ∀ t, hasTrace P t ↔ hasTrace Q t

/-- A relation is a strong bisimulation -/
noncomputable def IsStrongBisim (R : CProc → CProc → Prop) : Prop :=
  ∀ P Q, R P Q →
    (∀ a P', (P —[a]→ P') → ∃ Q', (Q —[a]→ Q') ∧ R P' Q') ∧
    (∀ a Q', (Q —[a]→ Q') → ∃ P', (P —[a]→ P') ∧ R P' Q')

/-- Strong bisimilarity -/
noncomputable def StrongBisim (P Q : CProc) : Prop :=
  ∃ R, IsStrongBisim R ∧ R P Q

/-- Weak (tau-star) transition -/
inductive TauStar : CProc → CProc → Prop where
  | refl : TauStar P P
  | step : LTS P Action.tau Q → TauStar Q R → TauStar P R

/-- Weak transition -/
noncomputable def WeakTrans (P : CProc) (a : Action) (Q : CProc) : Prop :=
  match a with
  | Action.tau => TauStar P Q
  | _ => ∃ P' Q', TauStar P P' ∧ (P' —[a]→ Q') ∧ TauStar Q' Q

/-- A relation is a weak bisimulation -/
noncomputable def IsWeakBisim (R : CProc → CProc → Prop) : Prop :=
  ∀ P Q, R P Q →
    (∀ a P', (P —[a]→ P') → ∃ Q', WeakTrans Q a Q' ∧ R P' Q') ∧
    (∀ a Q', (Q —[a]→ Q') → ∃ P', WeakTrans P a P' ∧ R P' Q')

/-- Weak bisimilarity -/
noncomputable def WeakBisim (P Q : CProc) : Prop :=
  ∃ R, IsWeakBisim R ∧ R P Q

/-- A relation is a branching bisimulation -/
noncomputable def IsBranchingBisim (R : CProc → CProc → Prop) : Prop :=
  ∀ P Q, R P Q →
    (∀ a P', (P —[a]→ P') →
      (a = Action.tau ∧ R P' Q) ∨
      (∃ Q₁ Q', TauStar Q Q₁ ∧ (Q₁ —[a]→ Q') ∧ R P Q₁ ∧ R P' Q')) ∧
    (∀ a Q', (Q —[a]→ Q') →
      (a = Action.tau ∧ R P Q') ∨
      (∃ P₁ P', TauStar P P₁ ∧ (P₁ —[a]→ P') ∧ R P₁ Q ∧ R P' Q'))

/-- Branching bisimilarity -/
noncomputable def BranchingBisim (P Q : CProc) : Prop :=
  ∃ R, IsBranchingBisim R ∧ R P Q

/-! ## Hennessy-Milner Logic -/

/-- Hennessy-Milner logic formulas -/
inductive HML where
  | tt : HML
  | ff : HML
  | conj : HML → HML → HML
  | disj : HML → HML → HML
  | diamond : Action → HML → HML
  | box : Action → HML → HML
  | neg : HML → HML

/-- Satisfaction relation -/
noncomputable def satisfies : CProc → HML → Prop
  | _, HML.tt => True
  | _, HML.ff => False
  | P, HML.conj φ ψ => satisfies P φ ∧ satisfies P ψ
  | P, HML.disj φ ψ => satisfies P φ ∨ satisfies P ψ
  | P, HML.diamond a φ => ∃ P', (P —[a]→ P') ∧ satisfies P' φ
  | P, HML.box a φ => ∀ P', (P —[a]→ P') → satisfies P' φ
  | P, HML.neg φ => ¬ satisfies P φ

/-- Strong bisimulation is reflexive. -/
theorem strongBisim_refl (P : CProc) : StrongBisim P P := by
  exists (fun A B => A = B)
  constructor
  · intro A B hAB
    subst hAB
    exact ⟨fun a P' h => ⟨P', h, rfl⟩, fun a Q' h => ⟨Q', h, rfl⟩⟩
  · rfl

/-- Strong bisimulation is symmetric. -/
theorem strongBisim_symm {P Q : CProc} (h : StrongBisim P Q) :
    StrongBisim Q P := by
  obtain ⟨R, hR, hPQ⟩ := h
  exists (fun A B => R B A)
  constructor
  · intro A B hBA
    obtain ⟨hfwd, hbwd⟩ := hR B A hBA
    exact ⟨fun a A' hA => hbwd a A' hA, fun a B' hB => hfwd a B' hB⟩
  · exact hPQ

/-- TauStar is reflexive. -/
theorem tauStar_refl' (P : CProc) : TauStar P P :=
  TauStar.refl

/-- TauStar is transitive. -/
theorem tauStar_trans {P Q R : CProc} (h1 : TauStar P Q) (h2 : TauStar Q R) :
    TauStar P R := by
  induction h1 with
  | refl => exact h2
  | step hstep _ ih => exact TauStar.step hstep (ih h2)

/-- Weak bisimulation is reflexive. -/
theorem weakBisim_refl (P : CProc) : WeakBisim P P := by
  exists (fun A B => A = B)
  constructor
  · intro A B hAB
    subst hAB
    constructor
    · intro a P' h
      exists P'
      refine ⟨?_, rfl⟩
      cases a with
      | tau => exact TauStar.step h TauStar.refl
      | send n => exact ⟨A, P', TauStar.refl, h, TauStar.refl⟩
      | recv n => exact ⟨A, P', TauStar.refl, h, TauStar.refl⟩
      | name s => exact ⟨A, P', TauStar.refl, h, TauStar.refl⟩
    · intro a Q' h
      exists Q'
      refine ⟨?_, rfl⟩
      cases a with
      | tau => exact TauStar.step h TauStar.refl
      | send n => exact ⟨A, Q', TauStar.refl, h, TauStar.refl⟩
      | recv n => exact ⟨A, Q', TauStar.refl, h, TauStar.refl⟩
      | name s => exact ⟨A, Q', TauStar.refl, h, TauStar.refl⟩
  · rfl

/-- Weak bisimulation is symmetric. -/
theorem weakBisim_symm {P Q : CProc} (h : WeakBisim P Q) :
    WeakBisim Q P := by
  obtain ⟨R, hR, hPQ⟩ := h
  exists (fun A B => R B A)
  constructor
  · intro A B hBA
    obtain ⟨hfwd, hbwd⟩ := hR B A hBA
    exact ⟨fun a A' hA => hbwd a A' hA, fun a B' hB => hfwd a B' hB⟩
  · exact hPQ

/-- Branching bisim is reflexive. -/
theorem branchingBisim_refl (P : CProc) : BranchingBisim P P := by
  exists (fun A B => A = B)
  constructor
  · intro A B hAB
    subst hAB
    constructor
    · intro a P' h
      right
      exact ⟨A, P', TauStar.refl, h, rfl, rfl⟩
    · intro a Q' h
      right
      exact ⟨A, Q', TauStar.refl, h, rfl, rfl⟩
  · rfl

/-- Prefix always has a transition. -/
theorem prefix_has_transition (a : Action) (P : CProc) :
    ∃ Q, (CProc.act a P) —[a]→ Q :=
  ⟨P, LTS.prefix⟩

/-- Nil has no transitions. -/
theorem nil_no_transition : ¬ ∃ a Q, (CProc.nil) —[a]→ Q := by
  intro ⟨a, Q, h⟩
  cases h

/-- Prefix determines successor. -/
theorem prefix_deterministic {a b : Action} {P Q : CProc}
    (h : (CProc.act a P) —[b]→ Q) : a = b ∧ P = Q := by
  cases h
  exact ⟨rfl, rfl⟩

/-- Choice left transition preservation. -/
theorem choice_left_trans {P Q : CProc} {a : Action} {P' : CProc}
    (h : P —[a]→ P') :
    (CProc.choice P Q) —[a]→ P' :=
  LTS.choice_left h

/-- Choice right transition preservation. -/
theorem choice_right_trans {P Q : CProc} {a : Action} {Q' : CProc}
    (h : Q —[a]→ Q') :
    (CProc.choice P Q) —[a]→ Q' :=
  LTS.choice_right h

/-- Parallel left transition. -/
theorem par_left_trans {P Q : CProc} {a : Action} {P' : CProc}
    (h : P —[a]→ P') :
    (CProc.par P Q) —[a]→ (CProc.par P' Q) :=
  LTS.par_left h

/-- Parallel right transition. -/
theorem par_right_trans {P Q : CProc} {a : Action} {Q' : CProc}
    (h : Q —[a]→ Q') :
    (CProc.par P Q) —[a]→ (CProc.par P Q') :=
  LTS.par_right h

/-- Synchronization transition. -/
theorem sync_trans {P Q P' Q' : CProc} {a : Action} (ha : a.IsChannel)
    (hP : P —[a]→ P') (hQ : Q —[Action.complement a]→ Q') :
    (CProc.par P Q) —[Action.tau]→ (CProc.par P' Q') :=
  LTS.par_sync ha hP hQ

/-- Two processes that can only do `τ` don't synchronize: one step of `τ | τ` can't
finish both. -/
theorem par_tau_tau_not_nil :
    ¬ ((CProc.par (CProc.act Action.tau CProc.nil) (CProc.act Action.tau CProc.nil))
      —[Action.tau]→ (CProc.par CProc.nil CProc.nil)) := by
  intro h
  cases h with
  | par_sync ha hP hQ =>
    cases hP
    exact ha

/-- Empty trace means identity. -/
theorem empty_trace_refl {P Q : CProc} (h : MultiStep P [] Q) : P = Q := by
  cases h; rfl

/-- A run with the empty trace, as a path from the process to its end. -/
noncomputable def emptyTracePath {P Q : CProc} (h : MultiStep P [] Q) : Path P Q :=
  Path.stepChain (empty_trace_refl h)

/-- Single step trace. -/
theorem single_step_trace {P Q : CProc} {a : Action}
    (h : P —[a]→ Q) : MultiStep P [a] Q :=
  MultiStep.step h MultiStep.empty

/-- Trace concatenation. -/
theorem trace_concat {P Q R : CProc} {t1 t2 : List Action}
    (h1 : MultiStep P t1 Q) (h2 : MultiStep Q t2 R) :
    MultiStep P (t1 ++ t2) R := by
  induction h1 with
  | empty => exact h2
  | step hstep _ ih => exact MultiStep.step hstep (ih h2)

/-- TraceEquiv is reflexive. -/
theorem traceEquiv_refl (P : CProc) : TraceEquiv P P :=
  fun _ => Iff.rfl

/-- TraceEquiv is symmetric. -/
theorem traceEquiv_symm {P Q : CProc} (h : TraceEquiv P Q) :
    TraceEquiv Q P :=
  fun t => (h t).symm

/-- TraceEquiv is transitive. -/
theorem traceEquiv_trans {P Q R : CProc} (h1 : TraceEquiv P Q)
    (h2 : TraceEquiv Q R) : TraceEquiv P R :=
  fun t => (h1 t).trans (h2 t)

/-- Prefix has the singleton trace. -/
theorem prefix_trace (a : Action) (P : CProc) :
    hasTrace (CProc.act a P) [a] :=
  ⟨P, single_step_trace LTS.prefix⟩

/-- Nil has empty trace. -/
theorem nil_has_empty_trace : hasTrace CProc.nil [] :=
  ⟨CProc.nil, MultiStep.empty⟩

/-- Nil only has empty trace. -/
theorem nil_only_empty_trace {a : Action} {t : List Action} :
    ¬ hasTrace CProc.nil (a :: t) := by
  intro ⟨Q, h⟩
  cases h with
  | step hstep _ => cases hstep

/-- HML tt is universally satisfied. -/
theorem hml_tt_universal (P : CProc) : satisfies P HML.tt :=
  True.intro

/-- HML ff is never satisfied. -/
theorem hml_ff_unsatisfied (P : CProc) : ¬ satisfies P HML.ff :=
  id

/-- HML conjunction introduction. -/
theorem hml_conj_intro {P : CProc} {φ ψ : HML}
    (h1 : satisfies P φ) (h2 : satisfies P ψ) :
    satisfies P (HML.conj φ ψ) :=
  ⟨h1, h2⟩

/-- HML disjunction left. -/
theorem hml_disj_left {P : CProc} {φ ψ : HML}
    (h : satisfies P φ) :
    satisfies P (HML.disj φ ψ) :=
  Or.inl h

/-- HML disjunction right. -/
theorem hml_disj_right {P : CProc} {φ ψ : HML}
    (h : satisfies P ψ) :
    satisfies P (HML.disj φ ψ) :=
  Or.inr h

/-- HML diamond from transition. -/
theorem hml_diamond_intro {P P' : CProc} {a : Action} {φ : HML}
    (htrans : P —[a]→ P') (hsat : satisfies P' φ) :
    satisfies P (HML.diamond a φ) :=
  ⟨P', htrans, hsat⟩

/-- Prefix satisfies diamond. -/
theorem prefix_satisfies_diamond {P : CProc} {a : Action} {φ : HML}
    (h : satisfies P φ) :
    satisfies (CProc.act a P) (HML.diamond a φ) :=
  ⟨P, LTS.prefix, h⟩

/-- Nil satisfies all box formulas. -/
theorem nil_satisfies_box (a : Action) (φ : HML) :
    satisfies CProc.nil (HML.box a φ) := by
  intro P' h; cases h

/-- Nil satisfies every box formula and no diamond formula. -/
theorem nil_box_diamond_dual (a : Action) (φ : HML) :
    satisfies CProc.nil (HML.box a φ) ∧ ¬ satisfies CProc.nil (HML.diamond a φ) := by
  constructor
  · exact nil_satisfies_box a φ
  · intro ⟨P', h, _⟩; cases h

/-- HML neg ff. -/
theorem hml_neg_ff (P : CProc) : satisfies P (HML.neg HML.ff) :=
  id

/-- Strong bisim diamond transfer. -/
theorem strongBisim_diamond_tt {R : CProc → CProc → Prop}
    {P Q : CProc} {a : Action}
    (hBisim : IsStrongBisim R) (hRPQ : R P Q)
    (hP : ∃ P', (P —[a]→ P')) :
    ∃ Q', (Q —[a]→ Q') := by
  obtain ⟨P', hP'⟩ := hP
  obtain ⟨hfwd, _⟩ := hBisim P Q hRPQ
  obtain ⟨Q', hQ', _⟩ := hfwd a P' hP'
  exact ⟨Q', hQ'⟩

/-- Prefix step on the left of a parallel composition. -/
theorem expansion_left_trans (a : Action) (P Q : CProc) :
    (CProc.par (CProc.act a P) Q) —[a]→ (CProc.par P Q) :=
  LTS.par_left LTS.prefix

/-- Prefix step on the right of a parallel composition. -/
theorem expansion_right_trans (a : Action) (P Q : CProc) :
    (CProc.par P (CProc.act a Q)) —[a]→ (CProc.par P Q) :=
  LTS.par_right LTS.prefix

/-- Synchronization of two complementary prefixes. -/
theorem expansion_sync (a : Action) (ha : a.IsChannel) (P Q : CProc) :
    (CProc.par (CProc.act a P) (CProc.act (Action.complement a) Q))
      —[Action.tau]→ (CProc.par P Q) :=
  LTS.par_sync ha LTS.prefix LTS.prefix

/-- Two processes with exactly the same transitions are strongly bisimilar. -/
theorem strongBisim_of_same_transitions {P Q : CProc}
    (h : ∀ a R, (P —[a]→ R) ↔ (Q —[a]→ R)) : StrongBisim P Q := by
  refine ⟨fun A B => A = B ∨ (A = P ∧ B = Q), ?_, Or.inr ⟨rfl, rfl⟩⟩
  intro A B hAB
  rcases hAB with rfl | ⟨rfl, rfl⟩
  · exact ⟨fun a P' hP => ⟨P', hP, Or.inl rfl⟩, fun a Q' hQ => ⟨Q', hQ, Or.inl rfl⟩⟩
  · exact ⟨fun a P' hP => ⟨P', (h a P').1 hP, Or.inl rfl⟩,
      fun a Q' hQ => ⟨Q', (h a Q').2 hQ, Or.inl rfl⟩⟩

/-- Expansion law for two prefixes that can't synchronize:
`a.P | b.Q ~ a.(P | b.Q) + b.(a.P | Q)`. -/
theorem expansion_law (a b : Action) (P Q : CProc)
    (hab : ¬ (a.IsChannel ∧ b = a.complement)) :
    StrongBisim (CProc.par (CProc.act a P) (CProc.act b Q))
      (CProc.choice (CProc.act a (CProc.par P (CProc.act b Q)))
        (CProc.act b (CProc.par (CProc.act a P) Q))) := by
  apply strongBisim_of_same_transitions
  intro c R
  constructor
  · intro h
    cases h with
    | par_left h => cases h; exact LTS.choice_left LTS.prefix
    | par_right h => cases h; exact LTS.choice_right LTS.prefix
    | par_sync ha hP hQ =>
      obtain ⟨rfl, rfl⟩ := prefix_deterministic hP
      obtain ⟨hb, rfl⟩ := prefix_deterministic hQ
      exact absurd ⟨ha, hb⟩ hab
  · intro h
    cases h with
    | choice_left h => cases h; exact LTS.par_left LTS.prefix
    | choice_right h => cases h; exact LTS.par_right LTS.prefix

/-- Expansion law for two complementary prefixes, with the synchronization as a third
summand: `a.P | ā.Q ~ (a.(P | ā.Q) + ā.(a.P | Q)) + τ.(P | Q)`. -/
theorem expansion_law_sync (a : Action) (ha : a.IsChannel) (P Q : CProc) :
    StrongBisim (CProc.par (CProc.act a P) (CProc.act a.complement Q))
      (CProc.choice
        (CProc.choice (CProc.act a (CProc.par P (CProc.act a.complement Q)))
          (CProc.act a.complement (CProc.par (CProc.act a P) Q)))
        (CProc.act Action.tau (CProc.par P Q))) := by
  apply strongBisim_of_same_transitions
  intro c R
  constructor
  · intro h
    cases h with
    | par_left h =>
      obtain ⟨rfl, rfl⟩ := prefix_deterministic h
      exact LTS.choice_left (LTS.choice_left LTS.prefix)
    | par_right h =>
      obtain ⟨rfl, rfl⟩ := prefix_deterministic h
      exact LTS.choice_left (LTS.choice_right LTS.prefix)
    | par_sync _ hP hQ =>
      obtain ⟨rfl, rfl⟩ := prefix_deterministic hP
      obtain ⟨_, rfl⟩ := prefix_deterministic hQ
      exact LTS.choice_right LTS.prefix
  · intro h
    cases h with
    | choice_left h =>
      cases h with
      | choice_left h =>
        obtain ⟨rfl, rfl⟩ := prefix_deterministic h
        exact LTS.par_left LTS.prefix
      | choice_right h =>
        obtain ⟨rfl, rfl⟩ := prefix_deterministic h
        exact LTS.par_right LTS.prefix
    | choice_right h =>
      obtain ⟨rfl, rfl⟩ := prefix_deterministic h
      exact LTS.par_sync ha LTS.prefix LTS.prefix

/-- Bisimilar processes satisfy the same Hennessy-Milner formulas. -/
theorem strongBisim_satisfies {P Q : CProc} (h : StrongBisim P Q) (φ : HML) :
    satisfies P φ ↔ satisfies Q φ := by
  obtain ⟨R, hR, hPQ⟩ := h
  induction φ generalizing P Q with
  | tt => exact Iff.rfl
  | ff => exact Iff.rfl
  | conj φ ψ ih₁ ih₂ => exact and_congr (ih₁ hPQ) (ih₂ hPQ)
  | disj φ ψ ih₁ ih₂ => exact or_congr (ih₁ hPQ) (ih₂ hPQ)
  | neg φ ih => exact not_congr (ih hPQ)
  | diamond a φ ih =>
    constructor
    · rintro ⟨P', hP, hs⟩
      obtain ⟨Q', hQ, hr⟩ := (hR P Q hPQ).1 a P' hP
      exact ⟨Q', hQ, (ih hr).1 hs⟩
    · rintro ⟨Q', hQ, hs⟩
      obtain ⟨P', hP, hr⟩ := (hR P Q hPQ).2 a Q' hQ
      exact ⟨P', hP, (ih hr).2 hs⟩
  | box a φ ih =>
    constructor
    · intro hs Q' hQ
      obtain ⟨P', hP, hr⟩ := (hR P Q hPQ).2 a Q' hQ
      exact (ih hr).1 (hs P' hP)
    · intro hs P' hP
      obtain ⟨Q', hQ, hr⟩ := (hR P Q hPQ).1 a P' hP
      exact (ih hr).2 (hs Q' hQ)

/-- Bisimilar processes have the same traces. -/
theorem strongBisim_traceEquiv {P Q : CProc} (h : StrongBisim P Q) : TraceEquiv P Q := by
  have key : ∀ (t : List Action) (P Q : CProc), StrongBisim P Q → hasTrace P t →
      hasTrace Q t := by
    intro t
    induction t with
    | nil => exact fun _ Q _ _ => ⟨Q, MultiStep.empty⟩
    | cons a t ih =>
      rintro P Q ⟨R, hR, hPQ⟩ ⟨S, hS⟩
      cases hS with
      | step hP hS =>
        obtain ⟨Q', hQ, hr⟩ := (hR P Q hPQ).1 a _ hP
        obtain ⟨S', hS'⟩ := ih _ Q' ⟨R, hR, hr⟩ ⟨S, hS⟩
        exact ⟨S', MultiStep.step hQ hS'⟩
  exact fun t => ⟨key t P Q h, key t Q P (strongBisim_symm h)⟩

/-- Choice preserves left traces. -/
theorem choice_preserves_left_trace {P Q : CProc} {t : List Action} {R : CProc}
    (h : MultiStep P t R) : hasTrace (CProc.choice P Q) t := by
  cases h with
  | empty => exact ⟨CProc.choice P Q, MultiStep.empty⟩
  | step hstep htail => exact ⟨_, MultiStep.step (LTS.choice_left hstep) htail⟩

/-- Choice preserves right traces. -/
theorem choice_preserves_right_trace {P Q : CProc} {t : List Action} {R : CProc}
    (h : MultiStep Q t R) : hasTrace (CProc.choice P Q) t := by
  cases h with
  | empty => exact ⟨CProc.choice P Q, MultiStep.empty⟩
  | step hstep htail => exact ⟨_, MultiStep.step (LTS.choice_right hstep) htail⟩

end CProc

end ProcessAlgebraDeep
end Algebra
end Path
end ComputationalPaths
