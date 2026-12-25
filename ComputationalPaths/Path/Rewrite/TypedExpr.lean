/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.GroupoidConfluence
import ComputationalPaths.Path.TypeTheory.TypedPath.Syntax

/-!
# Typed groupoid expressions over a graph

The untyped `Expr` of `GroupoidTRS.lean` composes any two expressions.  Here a graph with
vertices `Obj` is fixed by `src tgt : Nat → Obj`, the atom `n` is an edge from `src n` to
`tgt n`, and `TExpr src tgt a b` is the type of composable expressions from `a` to `b`.
The typed steps `TCStep` are the rules of `CStep`.

## Main results

- `erase_tcstep`, `erase_tcrtc`, `erase_texprRwEq`: erasing types preserves rewriting.
- `lift_cstep`: a step from an erased expression lifts to a typed step.
- `typed_confluence`: `TCStep` is confluent.
- `typed_word_problem`: two typed expressions are equivalent exactly if their erasures have
  the same free-group word, so typed equivalence is decidable.
- `texprRwEq_iff_baseEq`: `TExpr` and `TExprRwEq` are `BasePath` and `BaseEq` of the typed
  path calculus for this graph, so `BaseEq` is decided by reduced words
  (`baseEq_iff_toRW`).

## References

- de Queiroz et al., "Propositional equality, identity types, and direct
  computational paths"
-/

namespace ComputationalPaths.Path.Rewrite.TypedExpr

open GroupoidTRS (Expr)
open GroupoidConfluence (CStep CRTC ExprRwEq canon toRW reach_canon)
open _root_.ComputationalPaths.TypedPath (Graph BasePath BaseEq)

/-- An object (0-cell).  Objects are identified by natural numbers. -/
abbrev Obj := Nat

variable {src tgt : Nat → Obj}

/-! ## Typed expressions -/

/-- Expressions from object `a` to object `b` in the graph with edges `n : src n → tgt n`. -/
inductive TExpr (src tgt : Nat → Obj) : Obj → Obj → Type where
  | atom (n : Nat) : TExpr src tgt (src n) (tgt n)
  | refl (a : Obj) : TExpr src tgt a a
  | symm {a b : Obj} : TExpr src tgt a b → TExpr src tgt b a
  | trans {a b c : Obj} : TExpr src tgt a b → TExpr src tgt b c → TExpr src tgt a c

namespace TExpr

/-! ## Erasure -/

/-- Erase type information, producing an untyped `Expr`. -/
@[simp] def erase {a b : Obj} : TExpr src tgt a b → Expr
  | .atom n => .atom n
  | .refl _ => .refl
  | .symm e => .symm (erase e)
  | .trans e₁ e₂ => .trans (erase e₁) (erase e₂)

/-- Size of a typed expression. -/
@[simp] noncomputable def size {a b : Obj} : TExpr src tgt a b → Nat
  | .atom _ => 1
  | .refl _ => 1
  | .symm e => e.size + 1
  | .trans e₁ e₂ => e₁.size + e₂.size + 1

theorem size_eq_erase_size {a b : Obj} (e : TExpr src tgt a b) : e.size = e.erase.size := by
  induction e with
  | atom _ => rfl
  | refl _ => rfl
  | symm _ ih => simp [Expr.size, ih]
  | trans _ _ ih₁ ih₂ => simp [Expr.size, ih₁, ih₂]

/-! ## Typed steps -/

/-- Typed rewrite step, mirroring `CStep`. -/
inductive TCStep : {a b : Obj} → TExpr src tgt a b → TExpr src tgt a b → Type where
  | symm_refl (x : Obj) : TCStep (.symm (.refl x)) (.refl x)
  | symm_symm {a b : Obj} (p : TExpr src tgt a b) : TCStep (.symm (.symm p)) p
  | trans_refl_left {a b : Obj} (p : TExpr src tgt a b) :
      TCStep (.trans (.refl a) p) p
  | trans_refl_right {a b : Obj} (p : TExpr src tgt a b) :
      TCStep (.trans p (.refl b)) p
  | trans_symm {a b : Obj} (p : TExpr src tgt a b) :
      TCStep (.trans p (.symm p)) (.refl a)
  | symm_trans {a b : Obj} (p : TExpr src tgt a b) :
      TCStep (.trans (.symm p) p) (.refl b)
  | symm_trans_congr {a b c : Obj} (p : TExpr src tgt a b) (q : TExpr src tgt b c) :
      TCStep (.symm (.trans p q)) (.trans (.symm q) (.symm p))
  | trans_assoc {a b c d : Obj} (p : TExpr src tgt a b) (q : TExpr src tgt b c)
      (r : TExpr src tgt c d) :
      TCStep (.trans (.trans p q) r) (.trans p (.trans q r))
  | trans_cancel_left {a b c : Obj} (p : TExpr src tgt a b) (q : TExpr src tgt a c) :
      TCStep (.trans p (.trans (.symm p) q)) q
  | trans_cancel_right {a b c : Obj} (p : TExpr src tgt a b) (q : TExpr src tgt b c) :
      TCStep (.trans (.symm p) (.trans p q)) q
  | symm_congr {a b : Obj} {p q : TExpr src tgt a b} :
      TCStep p q → TCStep (.symm p) (.symm q)
  | trans_congr_left {a b c : Obj} {p q : TExpr src tgt a b} (r : TExpr src tgt b c) :
      TCStep p q → TCStep (.trans p r) (.trans q r)
  | trans_congr_right {a b c : Obj} (p : TExpr src tgt a b) {q r : TExpr src tgt b c} :
      TCStep q r → TCStep (.trans p q) (.trans p r)

/-- Erasing a typed step gives an untyped step. -/
noncomputable def erase_tcstep {a b : Obj} {e₁ e₂ : TExpr src tgt a b} (h : TCStep e₁ e₂) :
    CStep e₁.erase e₂.erase := by
  induction h with
  | symm_refl _ => exact .symm_refl
  | symm_symm _ => exact .symm_symm _
  | trans_refl_left _ => exact .trans_refl_left _
  | trans_refl_right _ => exact .trans_refl_right _
  | trans_symm _ => exact .trans_symm _
  | symm_trans _ => exact .symm_trans _
  | symm_trans_congr _ _ => exact .symm_trans_congr _ _
  | trans_assoc _ _ _ => exact .trans_assoc _ _ _
  | trans_cancel_left _ _ => exact .trans_cancel_left _ _
  | trans_cancel_right _ _ => exact .trans_cancel_right _ _
  | symm_congr _ ih => exact .symm_congr ih
  | trans_congr_left _ _ ih => exact .trans_congr_left _ ih
  | trans_congr_right _ _ ih => exact .trans_congr_right _ ih

/-! ## Reflexive-transitive closure -/

/-- Reflexive-transitive closure of `TCStep`. -/
inductive TCRTC {a b : Obj} : TExpr src tgt a b → TExpr src tgt a b → Prop where
  | refl (e : TExpr src tgt a b) : TCRTC e e
  | head {e₁ e₂ e₃ : TExpr src tgt a b} : TCStep e₁ e₂ → TCRTC e₂ e₃ → TCRTC e₁ e₃

namespace TCRTC

theorem single {a b : Obj} {e₁ e₂ : TExpr src tgt a b} (h : TCStep e₁ e₂) : TCRTC e₁ e₂ :=
  .head h (.refl _)

theorem trans {a b : Obj} {e₁ e₂ e₃ : TExpr src tgt a b} (h₁ : TCRTC e₁ e₂)
    (h₂ : TCRTC e₂ e₃) : TCRTC e₁ e₃ := by
  induction h₁ with
  | refl => exact h₂
  | head s _ ih => exact .head s (ih h₂)

end TCRTC

/-- Erasing a typed reduction sequence gives an untyped reduction sequence. -/
theorem erase_tcrtc {a b : Obj} {e₁ e₂ : TExpr src tgt a b} (h : TCRTC e₁ e₂) :
    CRTC e₁.erase e₂.erase := by
  induction h with
  | refl _ => exact .refl _
  | head s _ ih =>
      -- `CRTC` is the RTC of the Prop-wrapper `CStepProp := Nonempty (CStep ..)`
      exact .head ⟨erase_tcstep s⟩ ih

/-! ## Erasure determines the expression

An expression is determined by its erasure and one of its endpoints.  This is what makes
untyped steps from erased expressions liftable. -/

private theorem eq_atom_of_erase {a b : Obj} {n : Nat} (e : TExpr src tgt a b)
    (h : e.erase = .atom n) : src n = a ∧ tgt n = b ∧ e ≍ (atom n : TExpr src tgt _ _) := by
  cases e <;> simp only [erase, reduceCtorEq, Expr.atom.injEq] at h
  subst h
  exact ⟨rfl, rfl, HEq.rfl⟩

private theorem erase_inj_aux {a b : Obj} (e : TExpr src tgt a b) :
    (∀ {b' : Obj} (e' : TExpr src tgt a b'), e.erase = e'.erase → b = b' ∧ e ≍ e') ∧
      (∀ {a' : Obj} (e' : TExpr src tgt a' b), e.erase = e'.erase → a = a' ∧ e ≍ e') := by
  induction e with
  | atom n =>
    constructor
    · intro b' e' h
      obtain ⟨_, hb, he⟩ := eq_atom_of_erase e' h.symm
      exact ⟨hb, he.symm⟩
    · intro a' e' h
      obtain ⟨ha, _, he⟩ := eq_atom_of_erase e' h.symm
      exact ⟨ha, he.symm⟩
  | refl x =>
    constructor
    · intro b' e' h
      cases e' <;> simp only [erase, reduceCtorEq] at h
      exact ⟨rfl, HEq.rfl⟩
    · intro a' e' h
      cases e' <;> simp only [erase, reduceCtorEq] at h
      exact ⟨rfl, HEq.rfl⟩
  | symm p ih =>
    constructor
    · intro b' e' h
      cases e' <;> simp only [erase, reduceCtorEq, Expr.symm.injEq] at h
      rename_i q
      obtain ⟨rfl, hq⟩ := ih.2 q h
      cases hq
      exact ⟨rfl, HEq.rfl⟩
    · intro a' e' h
      cases e' <;> simp only [erase, reduceCtorEq, Expr.symm.injEq] at h
      rename_i q
      obtain ⟨rfl, hq⟩ := ih.1 q h
      cases hq
      exact ⟨rfl, HEq.rfl⟩
  | trans p q ihp ihq =>
    constructor
    · intro b' e' h
      cases e' <;> simp only [erase, reduceCtorEq, Expr.trans.injEq] at h
      rename_i p' q'
      obtain ⟨rfl, hp⟩ := ihp.1 p' h.1
      cases hp
      obtain ⟨rfl, hq⟩ := ihq.1 q' h.2
      cases hq
      exact ⟨rfl, HEq.rfl⟩
    · intro a' e' h
      cases e' <;> simp only [erase, reduceCtorEq, Expr.trans.injEq] at h
      rename_i p' q'
      obtain ⟨rfl, hq⟩ := ihq.2 q' h.2
      cases hq
      obtain ⟨rfl, hp⟩ := ihp.2 p' h.1
      cases hp
      exact ⟨rfl, HEq.rfl⟩

/-- Erasure is injective on expressions with given endpoints. -/
theorem erase_injective {a b : Obj} {e e' : TExpr src tgt a b} (h : e.erase = e'.erase) :
    e = e' :=
  eq_of_heq ((erase_inj_aux e).1 e' h).2

/-! ## Lifting untyped steps -/

/-- A step from the erasure of a typed expression is the erasure of a typed step. -/
theorem lift_cstep {f g : Expr} (h : CStep f g) :
    ∀ {a b : Obj} (e : TExpr src tgt a b), e.erase = f →
      ∃ e' : TExpr src tgt a b, Nonempty (TCStep e e') ∧ e'.erase = g := by
  induction h with
  | symm_refl =>
    intro a b e he
    cases e <;> simp only [erase, reduceCtorEq, Expr.symm.injEq] at he
    rename_i p
    cases p <;> simp only [erase, reduceCtorEq] at he
    exact ⟨_, ⟨.symm_refl _⟩, rfl⟩
  | symm_symm s =>
    intro a b e he
    cases e <;> simp only [erase, reduceCtorEq, Expr.symm.injEq] at he
    rename_i p
    cases p <;> simp only [erase, reduceCtorEq, Expr.symm.injEq] at he
    exact ⟨_, ⟨.symm_symm _⟩, he⟩
  | trans_refl_left s =>
    intro a b e he
    cases e <;> simp only [erase, reduceCtorEq, Expr.trans.injEq] at he
    rename_i p q
    obtain ⟨hp, hq⟩ := he
    cases p <;> simp only [erase, reduceCtorEq] at hp
    exact ⟨_, ⟨.trans_refl_left _⟩, hq⟩
  | trans_refl_right s =>
    intro a b e he
    cases e <;> simp only [erase, reduceCtorEq, Expr.trans.injEq] at he
    rename_i p q
    obtain ⟨hp, hq⟩ := he
    cases q <;> simp only [erase, reduceCtorEq] at hq
    exact ⟨_, ⟨.trans_refl_right _⟩, hp⟩
  | trans_symm s =>
    intro a b e he
    cases e <;> simp only [erase, reduceCtorEq, Expr.trans.injEq] at he
    rename_i p q
    obtain ⟨hp, hq⟩ := he
    cases q <;> simp only [erase, reduceCtorEq, Expr.symm.injEq] at hq
    rename_i q
    obtain ⟨rfl, k⟩ := (erase_inj_aux p).2 q (hp.trans hq.symm)
    cases k
    exact ⟨_, ⟨.trans_symm p⟩, rfl⟩
  | symm_trans s =>
    intro a b e he
    cases e <;> simp only [erase, reduceCtorEq, Expr.trans.injEq] at he
    rename_i p q
    obtain ⟨hp, hq⟩ := he
    cases p <;> simp only [erase, reduceCtorEq, Expr.symm.injEq] at hp
    rename_i p
    obtain ⟨rfl, k⟩ := (erase_inj_aux p).1 q (hp.trans hq.symm)
    cases k
    exact ⟨_, ⟨.symm_trans p⟩, rfl⟩
  | symm_trans_congr s t =>
    intro a b e he
    cases e <;> simp only [erase, reduceCtorEq, Expr.symm.injEq] at he
    rename_i p
    cases p <;> simp only [erase, reduceCtorEq, Expr.trans.injEq] at he
    exact ⟨_, ⟨.symm_trans_congr _ _⟩, by simp only [erase, he.1, he.2]⟩
  | trans_assoc s t u =>
    intro a b e he
    cases e <;> simp only [erase, reduceCtorEq, Expr.trans.injEq] at he
    rename_i p r
    obtain ⟨hp, hr⟩ := he
    cases p <;> simp only [erase, reduceCtorEq, Expr.trans.injEq] at hp
    exact ⟨_, ⟨.trans_assoc _ _ _⟩, by simp only [erase, hp.1, hp.2, hr]⟩
  | trans_cancel_left s t =>
    intro a b e he
    cases e <;> simp only [erase, reduceCtorEq, Expr.trans.injEq] at he
    rename_i p r
    obtain ⟨hp, hr⟩ := he
    cases r <;> simp only [erase, reduceCtorEq, Expr.trans.injEq] at hr
    rename_i p' q
    obtain ⟨hp', hq⟩ := hr
    cases p' <;> simp only [erase, reduceCtorEq, Expr.symm.injEq] at hp'
    rename_i p'
    obtain ⟨rfl, k⟩ := (erase_inj_aux p).2 p' (hp.trans hp'.symm)
    cases k
    exact ⟨_, ⟨.trans_cancel_left p q⟩, hq⟩
  | trans_cancel_right s t =>
    intro a b e he
    cases e <;> simp only [erase, reduceCtorEq, Expr.trans.injEq] at he
    rename_i p r
    obtain ⟨hp, hr⟩ := he
    cases p <;> simp only [erase, reduceCtorEq, Expr.symm.injEq] at hp
    rename_i p
    cases r <;> simp only [erase, reduceCtorEq, Expr.trans.injEq] at hr
    rename_i p' q
    obtain ⟨hp', hq⟩ := hr
    obtain ⟨rfl, k⟩ := (erase_inj_aux p).1 p' (hp.trans hp'.symm)
    cases k
    exact ⟨_, ⟨.trans_cancel_right p q⟩, hq⟩
  | symm_congr _ ih =>
    intro a b e he
    cases e <;> simp only [erase, reduceCtorEq, Expr.symm.injEq] at he
    rename_i p
    obtain ⟨p', ⟨s⟩, hp'⟩ := ih p he
    exact ⟨_, ⟨.symm_congr s⟩, by simp only [erase, hp']⟩
  | trans_congr_left r _ ih =>
    intro a b e he
    cases e <;> simp only [erase, reduceCtorEq, Expr.trans.injEq] at he
    rename_i p q
    obtain ⟨p', ⟨s⟩, hp'⟩ := ih p he.1
    exact ⟨_, ⟨.trans_congr_left q s⟩, by simp only [erase, hp', he.2]⟩
  | trans_congr_right p _ ih =>
    intro a b e he
    cases e <;> simp only [erase, reduceCtorEq, Expr.trans.injEq] at he
    rename_i p' q
    obtain ⟨q', ⟨s⟩, hq'⟩ := ih q he.2
    exact ⟨_, ⟨.trans_congr_right p' s⟩, by simp only [erase, hq', he.1]⟩

/-- A reduction from the erasure of a typed expression is the erasure of a typed
reduction. -/
theorem lift_crtc {a b : Obj} (e : TExpr src tgt a b) {g : Expr} (h : CRTC e.erase g) :
    ∃ e' : TExpr src tgt a b, TCRTC e e' ∧ e'.erase = g := by
  generalize hf : e.erase = f at h
  induction h generalizing e with
  | refl => exact ⟨e, .refl e, hf⟩
  | head s _ ih =>
    obtain ⟨s⟩ := s
    obtain ⟨e₁, ⟨t⟩, h₁⟩ := lift_cstep s e hf
    obtain ⟨e₂, t', h₂⟩ := ih e₁ h₁
    exact ⟨e₂, .head t t', h₂⟩

/-! ## Equivalence, confluence and the word problem -/

/-- Typed rewrite equivalence. -/
inductive TExprRwEq {a b : Obj} : TExpr src tgt a b → TExpr src tgt a b → Prop where
  | refl (e : TExpr src tgt a b) : TExprRwEq e e
  | step {e₁ e₂ : TExpr src tgt a b} : TCStep e₁ e₂ → TExprRwEq e₁ e₂
  | symm {e₁ e₂ : TExpr src tgt a b} : TExprRwEq e₁ e₂ → TExprRwEq e₂ e₁
  | trans {e₁ e₂ e₃ : TExpr src tgt a b} :
      TExprRwEq e₁ e₂ → TExprRwEq e₂ e₃ → TExprRwEq e₁ e₃

/-- Typed equivalence implies untyped equivalence (via erasure). -/
theorem erase_texprRwEq {a b : Obj} {e₁ e₂ : TExpr src tgt a b} (h : TExprRwEq e₁ e₂) :
    ExprRwEq e₁.erase e₂.erase := by
  induction h with
  | refl _ => exact .refl _
  | step hs => exact .step (erase_tcstep hs)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem texprRwEq_of_tcrtc {a b : Obj} {e₁ e₂ : TExpr src tgt a b} (h : TCRTC e₁ e₂) :
    TExprRwEq e₁ e₂ := by
  induction h with
  | refl _ => exact .refl _
  | head s _ ih => exact .trans (.step s) ih

/-- Typed expressions with the same word have a common reduct. -/
theorem typed_joinable {a b : Obj} {e₁ e₂ : TExpr src tgt a b}
    (h : toRW e₁.erase = toRW e₂.erase) : ∃ d, TCRTC e₁ d ∧ TCRTC e₂ d := by
  obtain ⟨d₁, h₁, k₁⟩ := lift_crtc e₁ (reach_canon e₁.erase)
  obtain ⟨d₂, h₂, k₂⟩ := lift_crtc e₂ (reach_canon e₂.erase)
  have : d₁ = d₂ := erase_injective (by rw [k₁, k₂]; unfold canon; rw [h])
  exact ⟨d₁, h₁, this ▸ h₂⟩

/-- **The typed word problem**: equivalence is equality of the free-group words. -/
theorem typed_word_problem {a b : Obj} (e₁ e₂ : TExpr src tgt a b) :
    TExprRwEq e₁ e₂ ↔ toRW e₁.erase = toRW e₂.erase := by
  constructor
  · exact fun h => GroupoidConfluence.toRW_eq_of_exprRwEq (erase_texprRwEq h)
  · intro h
    obtain ⟨d, h₁, h₂⟩ := typed_joinable h
    exact .trans (texprRwEq_of_tcrtc h₁) (.symm (texprRwEq_of_tcrtc h₂))

/-- Typed equivalence is decidable. -/
instance typedRwEq_decidable {a b : Obj} (e₁ e₂ : TExpr src tgt a b) :
    Decidable (TExprRwEq e₁ e₂) :=
  decidable_of_iff _ (typed_word_problem e₁ e₂).symm

/-- **Confluence of the typed rules.** -/
theorem typed_confluence {a b : Obj} {e e₁ e₂ : TExpr src tgt a b}
    (h₁ : TCRTC e e₁) (h₂ : TCRTC e e₂) : ∃ d, TCRTC e₁ d ∧ TCRTC e₂ d :=
  typed_joinable <| (GroupoidConfluence.toRW_invariant_rtc (erase_tcrtc h₁)).symm.trans
    (GroupoidConfluence.toRW_invariant_rtc (erase_tcrtc h₂))

/-- Equivalent expressions give a path between their separately computed words. -/
noncomputable def wordPath {a b : Obj} {e₁ e₂ : TExpr src tgt a b} (h : TExprRwEq e₁ e₂) :
    _root_.ComputationalPaths.Path (toRW e₁.erase) (toRW e₂.erase) :=
  _root_.ComputationalPaths.Path.stepChain ((typed_word_problem e₁ e₂).1 h)

/-! ## Normal forms -/

/-- Typed normal form: the expression has no typed rewrite steps. -/
noncomputable def IsTypedNF {a b : Obj} (e : TExpr src tgt a b) : Prop :=
  ∀ e' : TExpr src tgt a b, ¬ Nonempty (TCStep e e')

/-- If the erasure of a typed expression is in untyped normal form,
    then the typed expression is in typed normal form. -/
theorem typed_nf_of_erased_nf {a b : Obj} (e : TExpr src tgt a b)
    (h : ∀ e' : Expr, ¬ Nonempty (CStep e.erase e')) : IsTypedNF e := by
  intro e' hs
  rcases hs with ⟨hs⟩
  exact h e'.erase ⟨erase_tcstep hs⟩

/-! ## The base paths of the typed path calculus -/

/-- The graph with vertices `Obj` whose edges `a → b` are the `n` with `src n = a` and
`tgt n = b`. -/
abbrev graphOf (src tgt : Nat → Obj) : Graph.{0} :=
  ⟨Obj, fun a b => { n : Nat // src n = a ∧ tgt n = b }⟩

/-- A typed expression as a base path. -/
noncomputable def toBase {a b : Obj} : TExpr src tgt a b → BasePath (graphOf src tgt) a b
  | .atom n => .edge (G := graphOf src tgt) ⟨n, rfl, rfl⟩
  | .refl x => .refl (G := graphOf src tgt) x
  | .symm e => .symm (toBase e)
  | .trans e₁ e₂ => .trans (toBase e₁) (toBase e₂)

/-- A base path as a typed expression. -/
noncomputable def ofBase : {a b : (graphOf src tgt).Vertex} →
    BasePath (graphOf src tgt) a b → TExpr src tgt a b
  | _, _, .edge ⟨n, h₁, h₂⟩ => h₁ ▸ h₂ ▸ .atom n
  | _, _, .refl x => .refl x
  | _, _, .symm p => .symm (ofBase p)
  | _, _, .trans p q => .trans (ofBase p) (ofBase q)

theorem ofBase_toBase {a b : Obj} (e : TExpr src tgt a b) : ofBase (toBase e) = e := by
  induction e with
  | atom n => simp only [toBase, ofBase]
  | refl x => simp only [toBase, ofBase]
  | symm e ih => simp only [toBase, ofBase, ih]
  | trans e₁ e₂ ih₁ ih₂ => simp only [toBase, ofBase, ih₁, ih₂]

theorem toBase_ofBase {a b : (graphOf src tgt).Vertex} (p : BasePath (graphOf src tgt) a b) :
    toBase (ofBase p) = p := by
  induction p with
  | edge e =>
    obtain ⟨n, h₁, h₂⟩ := e
    subst h₁ h₂
    simp only [ofBase, toBase]
  | refl x => simp only [ofBase, toBase]
  | symm p ih => simp only [ofBase, toBase, ih]
  | trans p q ih₁ ih₂ => simp only [ofBase, toBase, ih₁, ih₂]

section Inverses

variable {G : Graph.{0}}

/-- In a groupoid a right inverse of `p` is the inverse of `p`. -/
private theorem baseEq_inv {v w : G.Vertex} {p : BasePath G v w} {q : BasePath G w v}
    (h : BaseEq (p.trans q) (.refl v)) : BaseEq q p.symm :=
  .tr (.sym (.refl_trans q)) <|
    .tr (.trans_congr (.sym (.symm_trans p)) (.rfl q)) <|
      .tr (.assoc _ _ _) <| .tr (.trans_congr (.rfl _) h) (.trans_refl _)

end Inverses

/-- Every typed step is an instance of the groupoid laws of base paths. -/
theorem baseEq_of_tcstep {a b : Obj} {e₁ e₂ : TExpr src tgt a b} (h : TCStep e₁ e₂) :
    BaseEq (toBase e₁) (toBase e₂) := by
  induction h with
  | symm_refl x =>
    exact .sym (baseEq_inv (.refl_trans _))
  | symm_symm p =>
    exact .sym (baseEq_inv (.symm_trans _))
  | trans_refl_left p => exact .refl_trans _
  | trans_refl_right p => exact .trans_refl _
  | trans_symm p => exact .trans_symm _
  | symm_trans p => exact .symm_trans _
  | symm_trans_congr p q =>
    refine .sym (baseEq_inv ?_)
    refine .tr (.assoc _ _ _) (.tr (.trans_congr (.rfl _) ?_) (.trans_symm (toBase p)))
    exact .tr (.sym (.assoc _ _ _))
      (.tr (.trans_congr (.trans_symm _) (.rfl _)) (.refl_trans _))
  | trans_assoc p q r => exact .assoc _ _ _
  | trans_cancel_left p q =>
    exact .tr (.sym (.assoc _ _ _))
      (.tr (.trans_congr (.trans_symm _) (.rfl _)) (.refl_trans _))
  | trans_cancel_right p q =>
    exact .tr (.sym (.assoc _ _ _))
      (.tr (.trans_congr (.symm_trans _) (.rfl _)) (.refl_trans _))
  | symm_congr _ ih => exact .symm_congr ih
  | trans_congr_left _ _ ih => exact .trans_congr ih (.rfl _)
  | trans_congr_right _ _ ih => exact .trans_congr (.rfl _) ih

/-- Equal base paths have the same reduced word. -/
theorem toRW_of_baseEq {a b : (graphOf src tgt).Vertex}
    {p q : BasePath (graphOf src tgt) a b} (h : BaseEq p q) :
    toRW (ofBase p).erase = toRW (ofBase q).erase := by
  induction h with
  | rfl p => rfl
  | sym _ ih => exact ih.symm
  | tr _ _ ih ih' => exact ih.trans ih'
  | symm_congr _ ih => simp only [ofBase, erase, toRW, ih]
  | trans_congr _ _ ih ih' => simp only [ofBase, erase, toRW, ih, ih']
  | assoc p q r =>
    simp only [ofBase, erase]
    exact GroupoidConfluence.toRW_invariant (.trans_assoc _ _ _)
  | refl_trans p =>
    simp only [ofBase, erase]
    exact GroupoidConfluence.toRW_invariant (.trans_refl_left _)
  | trans_refl p =>
    simp only [ofBase, erase]
    exact GroupoidConfluence.toRW_invariant (.trans_refl_right _)
  | trans_symm p =>
    simp only [ofBase, erase]
    exact GroupoidConfluence.toRW_invariant (.trans_symm _)
  | symm_trans p =>
    simp only [ofBase, erase]
    exact GroupoidConfluence.toRW_invariant (.symm_trans _)

/-- `TExprRwEq` is `BaseEq` for the graph of `src` and `tgt`. -/
theorem texprRwEq_iff_baseEq {a b : Obj} (e₁ e₂ : TExpr src tgt a b) :
    TExprRwEq e₁ e₂ ↔ BaseEq (toBase e₁) (toBase e₂) := by
  constructor
  · intro h
    induction h with
    | refl _ => exact .rfl _
    | step s => exact baseEq_of_tcstep s
    | symm _ ih => exact .sym ih
    | trans _ _ ih₁ ih₂ => exact .tr ih₁ ih₂
  · intro h
    have k := toRW_of_baseEq h
    rw [ofBase_toBase, ofBase_toBase] at k
    exact (typed_word_problem e₁ e₂).2 k

/-- On these graphs the groupoid laws of base paths are decided by reduced words. -/
theorem baseEq_iff_toRW {a b : (graphOf src tgt).Vertex}
    (p q : BasePath (graphOf src tgt) a b) :
    BaseEq p q ↔ toRW (ofBase p).erase = toRW (ofBase q).erase := by
  rw [← typed_word_problem, texprRwEq_iff_baseEq, toBase_ofBase, toBase_ofBase]

/-! ## Examples

Two loops at one vertex. -/

/-- Cancelling an inverse. -/
example : TCStep (TExpr.trans (.atom (src := fun _ => 0) (tgt := fun _ => 0) 0)
    (.symm (.atom 0))) (.refl 0) :=
  .trans_symm _

/-- The two loops do not commute. -/
example : ¬ TExprRwEq
    (TExpr.trans (.atom (src := fun _ => 0) (tgt := fun _ => 0) 0) (.atom 1))
    (.trans (.atom 1) (.atom 0)) := by
  rw [typed_word_problem]
  simp only [erase, toRW]
  decide

end TExpr

end ComputationalPaths.Path.Rewrite.TypedExpr
