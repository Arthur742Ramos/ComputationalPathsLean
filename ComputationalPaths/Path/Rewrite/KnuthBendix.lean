/-
# Knuth-Bendix completion for first-order terms

A completion procedure for equations between first-order terms, with the groupoid rules as
the example.

## Main results

- `KBTerm.greater`: a decidable recursive path ordering.  `KBRule.oriented` rules decrease
  in it, and rewriting with oriented rules, at any position and with any substitution,
  terminates (`oriented_terminates`).
- `superposeTwo`: the overlaps of two rules at all positions that are not variables, by
  unification.  Each pair comes from a peak of two steps (`superposeTwo_peak`), and its
  two sides are equal in the theory of the rules (`superposeTwo_sound`).
- `rewriteOnce?_eq_none`: the rewriting function stops exactly at the normal forms.
- `completionStep`, `completionLoop`: orient, inter-reduce, superpose.  Overlaps that are
  solved or already pending are not added (`completionStep_pending`).
- `completion_preserves_equational_theory`: at every stage, the pending equations and the
  rules together have the same equational theory as the equations at the start.
- `complete_oriented`: every rule that completion produces is oriented.  So the rules
  terminate at every stage (`complete_terminates`).
- `complete_groupoidEquations`: completion of the eight groupoid equations finds the two
  cancellation rules, and then nothing is pending (`complete_groupoidEquations_stable`).
  `groupoidRules_overlaps_join`: all overlaps of the ten rules join.
- `StepToKBRule`: maps each of the 77 Step constructors to a concrete KBRule.
  Rules outside the groupoid fragment all go to one placeholder shape.
- `stepShapeRel_wellFounded`: the shape instances decrease a measure.  This is
  not termination of the 77 rules; see `StepShapeRel`.

**Not shown**: that the unifier is most general, so that the list of overlaps is complete,
and that the rules are confluent when the procedure stops.  The substitutions found by
unification and matching are checked before use, so soundness doesn't depend on them.  For
the groupoid rules the critical pairs are complete and join: see `CriticalPairEnum`.

`rulesWithOverlaps` is a finite list of rules with its overlaps.  Squier's finite derivation
type is `Polygraph.CriticalPairBasis.HasFiniteDerivationType`.

## References

- Knuth & Bendix, "Simple Word Problems in Universal Algebras" (1970)
- Huet, "Confluent Reductions" (1980)
- Baader & Nipkow, "Term Rewriting and All That" (1998), Chapters 5 to 7
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.CriticalPairs
import ComputationalPaths.Path.Rewrite.GroupoidTRS
import ComputationalPaths.Path.Rewrite.GroupoidConfluence
import ComputationalPaths.Path.Rewrite.Termination
import Batteries.Tactic.Alias
namespace ComputationalPaths
namespace Rewriting

open ComputationalPaths
open ComputationalPaths.Path
open ComputationalPaths.Path.Rewrite.GroupoidTRS (Expr)
open ComputationalPaths.Path.Rewrite.GroupoidConfluence (CStep CRTC)
open ComputationalPaths.Path.Rewriting (StepRule allStepRules CriticalPairCase)
open ComputationalPaths.Path.Rewrite.Termination.RecursivePathOrdering (FOTerm PathOrder)

/-! ## Term Syntax -/

/-- KB terms: variables or applications of function symbols to argument lists. -/
inductive KBTerm : Type where
  | var : Nat → KBTerm
  | app : Nat → List KBTerm → KBTerm
  deriving Repr

namespace KBTerm

mutual
/-- Number of variables and function symbols in a term. -/
def size : KBTerm → Nat
  | .var _ => 1
  | .app _ args => sizeList args + 1

/-- Sum of the sizes. -/
def sizeList : List KBTerm → Nat
  | [] => 0
  | t :: ts => t.size + sizeList ts
end

mutual
/-- Apply a substitution. -/
def subst (σ : Nat → KBTerm) : KBTerm → KBTerm
  | .var n => σ n
  | .app f args => .app f (substList σ args)

/-- Apply a substitution to each term of a list. -/
def substList (σ : Nat → KBTerm) : List KBTerm → List KBTerm
  | [] => []
  | t :: ts => subst σ t :: substList σ ts
end

theorem substList_eq (σ : Nat → KBTerm) (ts : List KBTerm) :
    substList σ ts = ts.map (subst σ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [substList, ih, List.map_cons]

theorem subst_app (σ : Nat → KBTerm) (f : Nat) (args : List KBTerm) :
    subst σ (.app f args) = .app f (args.map (subst σ)) := by
  rw [subst, substList_eq]

mutual
/-- Equality of terms is decidable. -/
def decEq : (s t : KBTerm) → Decidable (s = t)
  | .var n, .var m => if h : n = m then isTrue (h ▸ rfl) else isFalse fun e => h (KBTerm.var.inj e)
  | .var _, .app _ _ => isFalse nofun
  | .app _ _, .var _ => isFalse nofun
  | .app f ss, .app g ts =>
      if h : f = g then
        match decEqList ss ts with
        | isTrue e => isTrue (h ▸ e ▸ rfl)
        | isFalse e => isFalse fun k => e (KBTerm.app.inj k).2
      else isFalse fun e => h (KBTerm.app.inj e).1

/-- Equality of lists of terms is decidable. -/
def decEqList : (ss ts : List KBTerm) → Decidable (ss = ts)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | s :: ss, t :: ts =>
      match decEq s t, decEqList ss ts with
      | isTrue h, isTrue k => isTrue (h ▸ k ▸ rfl)
      | isFalse h, _ => isFalse fun e => h (List.cons.inj e).1
      | _, isFalse k => isFalse fun e => k (List.cons.inj e).2
end

instance : DecidableEq KBTerm := decEq

/-- Numeric code for the root of a term. -/
noncomputable def code : KBTerm → Nat
  | .var n => 2 * n
  | .app f _ => 2 * f + 1

end KBTerm

/-- Boolean equality of terms: they are the same term. -/
instance instBEqKBTerm : BEq KBTerm := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq KBTerm where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

/-! ## The reduction order

The ordering is the lexicographic path ordering (Baader and Nipkow, Section 5.4) for the
precedence `refl < trans < symm` on the function symbols 0, 2 and 1; all other symbols are
ordered by their number, above these.  With variables read as constants that are not
comparable to anything, it is an instance of `PathOrder`. -/

namespace KBTerm

/-- The level of a function symbol in the precedence. -/
def level : Nat → Nat
  | 1 => 2
  | 2 => 1
  | n => n

/-- The first place where the lists differ is greater on the left. -/
def lexGreater (gt : KBTerm → KBTerm → Bool) : List KBTerm → List KBTerm → Bool
  | s :: ss, t :: ts =>
      if s = t then lexGreater gt ss ts else gt s t && decide (ss.length = ts.length)
  | _, _ => false

/-- The path ordering, with a bound for the depth of the search. -/
def greaterAux : Nat → KBTerm → KBTerm → Bool
  | 0, _, _ => false
  | _ + 1, .var _, _ => false
  | n + 1, .app f ss, t =>
      ss.any (fun s => decide (s = t) || greaterAux n s t) ||
        match t with
        | .var _ => false
        | .app g ts =>
            ts.all (greaterAux n (.app f ss)) &&
              (decide (level g < level f) ||
                (decide (f = g) && lexGreater (greaterAux n) ss ts))

/-- The reduction order on terms. -/
def greater (lhs rhs : KBTerm) : Bool :=
  greaterAux (lhs.size + rhs.size) lhs rhs

end KBTerm

/-- Function symbols, and variables read as constants. -/
inductive KBSym where
  | var : Nat → KBSym
  | fn : Nat → KBSym

/-- The precedence on symbols. -/
def KBSym.Below : KBSym → KBSym → Prop
  | .fn g, .fn f => KBTerm.level g < KBTerm.level f
  | _, _ => False

theorem KBSym.below_wellFounded : WellFounded KBSym.Below := by
  have hvar : ∀ n, Acc KBSym.Below (.var n) := fun n => ⟨_, fun g h => by cases g <;> exact h.elim⟩
  have hfn : ∀ k f, KBTerm.level f = k → Acc KBSym.Below (.fn f) := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
        intro f hf
        refine ⟨_, fun g h => ?_⟩
        cases g with
        | var n => exact h.elim
        | fn g => exact ih _ (hf ▸ h) g rfl
  exact ⟨fun s => match s with | .var n => hvar n | .fn f => hfn _ f rfl⟩

namespace KBTerm

mutual
/-- A term as a ground term over `KBSym`. -/
def embed : KBTerm → FOTerm KBSym
  | .var n => .app (.var n) []
  | .app f args => .app (.fn f) (embedList args)

/-- A list of terms as ground terms. -/
def embedList : List KBTerm → List (FOTerm KBSym)
  | [] => []
  | t :: ts => embed t :: embedList ts
end

theorem embedList_eq (ts : List KBTerm) : embedList ts = ts.map embed := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [embedList, ih, List.map_cons]

/-- `s` is greater than `t` in the path ordering. -/
def Greater (s t : KBTerm) : Prop := PathOrder KBSym.Below s.embed t.embed

theorem lexGreater_spec {gt : KBTerm → KBTerm → Bool} :
    ∀ {ss ts : List KBTerm}, lexGreater gt ss ts = true →
      ∃ pre s ss' t ts', ss = pre ++ s :: ss' ∧ ts = pre ++ t :: ts' ∧
        ss'.length = ts'.length ∧ gt s t = true
  | [], _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | s :: ss, t :: ts, h => by
      rw [lexGreater] at h
      split at h
      · next e =>
          obtain ⟨pre, a, ss', b, ts', rfl, rfl, hl, hg⟩ := lexGreater_spec h
          exact ⟨s :: pre, a, ss', b, ts', rfl, e ▸ rfl, hl, hg⟩
      · rw [Bool.and_eq_true] at h
        exact ⟨[], s, ss, t, ts, rfl, rfl, of_decide_eq_true h.2, h.1⟩

theorem greaterAux_sound : ∀ (n : Nat) (s t : KBTerm), greaterAux n s t = true → Greater s t
  | 0, _, _, h => nomatch h
  | _ + 1, .var _, _, h => nomatch h
  | n + 1, .app f ss, t, h => by
      unfold greaterAux at h
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨s, hs, h⟩ := List.any_eq_true.1 h
        have hm : embed s ∈ embedList ss := embedList_eq ss ▸ List.mem_map_of_mem hs
        rw [Bool.or_eq_true] at h
        rcases h with h | h
        · obtain rfl := of_decide_eq_true h
          exact .sub_eq hm
        · exact .sub hm (greaterAux_sound n s t h)
      · cases t with
        | var m => cases h
        | app g ts =>
            simp only [Bool.and_eq_true, Bool.or_eq_true] at h
            obtain ⟨hall, h⟩ := h
            have hall' : ∀ u ∈ embedList ts, PathOrder KBSym.Below (embed (.app f ss)) u := by
              intro u hu
              rw [embedList_eq] at hu
              obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
              exact greaterAux_sound n _ _ (List.all_eq_true.1 hall t ht)
            rcases h with h | ⟨e, h⟩
            · have k : level g < level f := of_decide_eq_true h
              exact .prec (show KBSym.Below (.fn g) (.fn f) from k) hall'
            · obtain rfl := of_decide_eq_true e
              obtain ⟨pre, s, ss', t, ts', rfl, rfl, hl, hg⟩ := lexGreater_spec h
              unfold Greater
              simp only [embed, embedList_eq, List.map_append, List.map_cons] at hall' ⊢
              exact .lex (greaterAux_sound n s t hg) (by simpa using hl) hall'

/-- The decision procedure is sound for the path ordering. -/
theorem greater_sound {s t : KBTerm} (h : greater s t = true) : Greater s t :=
  greaterAux_sound _ s t h

theorem greater_wellFounded : WellFounded fun t s : KBTerm => Greater s t :=
  InvImage.wf embed (PathOrder.wellFounded KBSym.below_wellFounded)

/-- No term is greater than itself. -/
theorem greater_irrefl (s : KBTerm) : ¬ Greater s s :=
  PathOrder.irrefl KBSym.below_wellFounded _

theorem greater_arg {s t : KBTerm} (f : Nat) (pre post : List KBTerm) (h : Greater s t) :
    Greater (.app f (pre ++ s :: post)) (.app f (pre ++ t :: post)) := by
  unfold Greater
  simp only [embed, embedList_eq, List.map_append, List.map_cons]
  exact .arg_congr _ _ _ h

mutual
/-- Substitution on ground terms: replace the constants that stand for variables. -/
def substGround (τ : Nat → FOTerm KBSym) : FOTerm KBSym → FOTerm KBSym
  | .app (.var n) [] => τ n
  | .app (.var n) (t :: ts) => .app (.var n) (substGroundList τ (t :: ts))
  | .app (.fn f) ts => .app (.fn f) (substGroundList τ ts)

/-- Substitution on lists of ground terms. -/
def substGroundList (τ : Nat → FOTerm KBSym) : List (FOTerm KBSym) → List (FOTerm KBSym)
  | [] => []
  | t :: ts => substGround τ t :: substGroundList τ ts
end

theorem substGroundList_eq (τ : Nat → FOTerm KBSym) (ts : List (FOTerm KBSym)) :
    substGroundList τ ts = ts.map (substGround τ) := by
  induction ts with
  | nil => simp only [substGroundList, List.map_nil]
  | cons t ts ih => simp only [substGroundList, ih, List.map_cons]

theorem substGround_app (τ : Nat → FOTerm KBSym) (f : KBSym) {ts : List (FOTerm KBSym)}
    (h : ts ≠ []) : substGround τ (.app f ts) = .app f (ts.map (substGround τ)) := by
  cases f with
  | fn f => rw [substGround, substGroundList_eq]
  | var n => cases ts with
    | nil => exact absurd rfl h
    | cons t ts => rw [substGround, substGroundList_eq]

theorem substGround_fn (τ : Nat → FOTerm KBSym) (f : Nat) (ts : List (FOTerm KBSym)) :
    substGround τ (.app (.fn f) ts) = .app (.fn f) (ts.map (substGround τ)) := by
  rw [substGround, substGroundList_eq]

mutual
theorem embed_subst (σ : Nat → KBTerm) :
    ∀ t : KBTerm, (t.subst σ).embed = substGround (fun n => (σ n).embed) t.embed
  | .var n => by simp only [subst, embed, substGround]
  | .app f args => by
      rw [subst, embed, embed, substGround, embedList_subst σ args]

theorem embedList_subst (σ : Nat → KBTerm) :
    ∀ ts : List KBTerm,
      embedList (substList σ ts) = substGroundList (fun n => (σ n).embed) (embedList ts)
  | [] => by simp only [substList, embedList, substGroundList]
  | t :: ts => by
      simp only [substList, embedList, substGroundList, embed_subst σ t, embedList_subst σ ts]
end

theorem pathOrder_subst (τ : Nat → FOTerm KBSym) {s t : FOTerm KBSym}
    (h : PathOrder KBSym.Below s t) :
    PathOrder KBSym.Below (substGround τ s) (substGround τ t) := by
  induction h with
  | sub_eq hm =>
      rw [substGround_app _ _ (List.ne_nil_of_mem hm)]
      exact .sub_eq (List.mem_map_of_mem hm)
  | sub hm _ ih =>
      rw [substGround_app _ _ (List.ne_nil_of_mem hm)]
      exact .sub (List.mem_map_of_mem hm) ih
  | @prec f g ss ts hg _ ih =>
      cases f with
      | var n => cases g <;> exact hg.elim
      | fn f => cases g with
        | var n => exact hg.elim
        | fn g =>
            rw [substGround_fn, substGround_fn] at *
            refine .prec hg fun u hu => ?_
            obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
            exact substGround_fn τ f ss ▸ ih t ht
  | @lex f pre ss ts s t _ hl _ ih₁ ih₂ =>
      have e : ∀ (u : FOTerm KBSym) (us : List (FOTerm KBSym)),
          substGround τ (.app f (pre ++ u :: us)) =
            .app f (pre.map (substGround τ) ++ substGround τ u :: us.map (substGround τ)) := by
        intro u us
        rw [substGround_app _ _ (by simp), List.map_append, List.map_cons]
      rw [e] at ih₂ ⊢
      rw [e]
      refine .lex ih₁ (by simpa using hl) fun u hu => ?_
      rw [← List.map_cons (f := substGround τ), ← List.map_append] at hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
      exact ih₂ v hv

/-- The order is closed under substitution. -/
theorem greater_subst {s t : KBTerm} (σ : Nat → KBTerm) (h : Greater s t) :
    Greater (s.subst σ) (t.subst σ) := by
  unfold Greater
  rw [embed_subst, embed_subst]
  exact pathOrder_subst _ h

end KBTerm

/-! ## KB Encoding for path operations -/

namespace KBEncoding

/-- Function symbol indices for path constructors. -/
def op_refl : Nat := 0
def op_symm : Nat := 1
def op_trans : Nat := 2

@[simp] def encode_refl : KBTerm := .app op_refl []
@[simp] def encode_symm (p : KBTerm) : KBTerm := .app op_symm [p]
@[simp] def encode_trans (p q : KBTerm) : KBTerm := .app op_trans [p, q]

/-- Encode a GroupoidTRS expression as a KBTerm. -/
@[simp] def encodeExpr : Expr → KBTerm
  | .atom n => .var n
  | .refl => encode_refl
  | .symm e => encode_symm (encodeExpr e)
  | .trans e₁ e₂ => encode_trans (encodeExpr e₁) (encodeExpr e₂)

/-- Decode a KBTerm back to a GroupoidTRS expression. -/
@[simp] def decodeExpr : KBTerm → Expr
  | .var n => .atom n
  | .app 0 [] => .refl
  | .app 1 [p] => .symm (decodeExpr p)
  | .app 2 [p, q] => .trans (decodeExpr p) (decodeExpr q)
  | .app _ _ => .atom 0

@[simp] theorem decode_encodeExpr (e : Expr) :
    decodeExpr (encodeExpr e) = e := by
  induction e with
  | atom n => rfl
  | refl => rfl
  | symm e ih => simp [encodeExpr, decodeExpr, op_symm, ih]
  | trans e₁ e₂ ih₁ ih₂ => simp [encodeExpr, decodeExpr, op_trans, ih₁, ih₂]

/-- Encode a GroupoidTRS expression as an Expr (identity on Expr). -/
@[simp] noncomputable def exprToExpr (e : Expr) : Expr := e

end KBEncoding

/-! ## Equations and Rules -/

structure KBEquation where
  lhs : KBTerm
  rhs : KBTerm
  deriving Repr, DecidableEq

/-- Boolean equality of equations: both sides are the same terms. -/
instance : BEq KBEquation := ⟨fun a b => a.lhs == b.lhs && a.rhs == b.rhs⟩

structure KBRule where
  lhs : KBTerm
  rhs : KBTerm
  deriving Repr, DecidableEq

/-- Boolean equality of rules: both sides are the same terms. -/
instance : BEq KBRule := ⟨fun a b => a.lhs == b.lhs && a.rhs == b.rhs⟩

/-- The left side is greater than the right side in the reduction order. -/
def KBRule.oriented (r : KBRule) : Prop :=
  KBTerm.greater r.lhs r.rhs = true

instance (r : KBRule) : Decidable r.oriented :=
  inferInstanceAs (Decidable (_ = true))

/-- A rule as an equation. -/
def KBRule.toEquation (r : KBRule) : KBEquation :=
  { lhs := r.lhs, rhs := r.rhs }

/-! ## Rewriting and termination -/

/-- One rewrite step: an instance of a rule, at any position. -/
inductive KBStep (rules : List KBRule) : KBTerm → KBTerm → Prop where
  | root {r : KBRule} (σ : Nat → KBTerm) : r ∈ rules →
      KBStep rules (r.lhs.subst σ) (r.rhs.subst σ)
  | arg {s t : KBTerm} (f : Nat) (pre post : List KBTerm) : KBStep rules s t →
      KBStep rules (.app f (pre ++ s :: post)) (.app f (pre ++ t :: post))

/-- **Oriented rules terminate**, for all substitutions and at all positions. -/
theorem oriented_terminates {rules : List KBRule} (h : ∀ r ∈ rules, r.oriented) :
    WellFounded fun t s => KBStep rules s t := by
  refine Subrelation.wf (fun {t s} hs => ?_) KBTerm.greater_wellFounded
  induction hs with
  | root σ hr => exact KBTerm.greater_subst σ (KBTerm.greater_sound (h _ hr))
  | arg f pre post _ ih => exact KBTerm.greater_arg f pre post ih

/-! ## Equational theory -/

/-- The equational theory of a list of equations: the least congruence that contains them
and is closed under substitution. -/
inductive KBTheory (axioms : List KBEquation) : KBTerm → KBTerm → Prop where
  | refl (t : KBTerm) : KBTheory axioms t t
  | axiom_ {e : KBEquation} : e ∈ axioms → KBTheory axioms e.lhs e.rhs
  | symm {s t : KBTerm} : KBTheory axioms s t → KBTheory axioms t s
  | trans {s t u : KBTerm} : KBTheory axioms s t → KBTheory axioms t u →
      KBTheory axioms s u
  | subst {s t : KBTerm} (σ : Nat → KBTerm) : KBTheory axioms s t →
      KBTheory axioms (s.subst σ) (t.subst σ)
  | arg {s t : KBTerm} (f : Nat) (pre post : List KBTerm) : KBTheory axioms s t →
      KBTheory axioms (.app f (pre ++ s :: post)) (.app f (pre ++ t :: post))

/-- Equations that hold in a theory add nothing to it. -/
theorem KBTheory.of_axioms {xs ys : List KBEquation}
    (h : ∀ e ∈ xs, KBTheory ys e.lhs e.rhs) {s t : KBTerm} (hs : KBTheory xs s t) :
    KBTheory ys s t := by
  induction hs with
  | refl t => exact .refl t
  | axiom_ hm => exact h _ hm
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | subst σ _ ih => exact .subst σ ih
  | arg f pre post _ ih => exact .arg f pre post ih

theorem KBTheory.monotone {xs ys : List KBEquation}
    (hsub : ∀ e, e ∈ xs → e ∈ ys)
    {s t : KBTerm} (h : KBTheory xs s t) : KBTheory ys s t :=
  h.of_axioms fun _ hm => .axiom_ (hsub _ hm)

/-- Closure under function symbols: `symm s = symm t` follows from `s = t`. -/
theorem KBTheory.encode_symm {axioms : List KBEquation} {s t : KBTerm}
    (h : KBTheory axioms s t) :
    KBTheory axioms (KBEncoding.encode_symm s) (KBEncoding.encode_symm t) :=
  .arg _ [] [] h

/-- A rewrite step is an equation of the theory of the rules. -/
theorem KBStep.theory {rules : List KBRule} {s t : KBTerm} (h : KBStep rules s t) :
    KBTheory (rules.map KBRule.toEquation) s t := by
  induction h with
  | root σ hr => exact .subst σ (.axiom_ (e := KBRule.toEquation _) (List.mem_map_of_mem hr))
  | arg f pre post _ ih => exact .arg f pre post ih

/-! ## Orientation -/

/-- Turn an equation into a rule, if one side is greater than the other. -/
def orientEquation (e : KBEquation) : Option KBRule :=
  if KBTerm.greater e.lhs e.rhs then
    some ⟨e.lhs, e.rhs⟩
  else if KBTerm.greater e.rhs e.lhs then
    some ⟨e.rhs, e.lhs⟩
  else
    none

/-- Orient the equations where possible.  Equations with equal sides are dropped, and the ones
that can't be oriented are returned. -/
def orientEquations : List KBEquation → List KBRule × List KBEquation
  | [] => ([], [])
  | e :: es =>
    let tail := orientEquations es
    if e.lhs = e.rhs then tail else
    match orientEquation e with
    | some r => (r :: tail.1, tail.2)
    | none => (tail.1, e :: tail.2)

theorem orientEquation_oriented {e : KBEquation} {r : KBRule} (h : orientEquation e = some r) :
    r.oriented := by
  rw [orientEquation] at h
  split at h
  · next k => cases h; exact k
  · split at h
    · next k => cases h; exact k
    · cases h

theorem orientEquation_theory {e : KBEquation} {r : KBRule} (h : orientEquation e = some r)
    (axioms : List KBEquation) :
    KBTheory axioms r.lhs r.rhs ↔ KBTheory axioms e.lhs e.rhs := by
  rw [orientEquation] at h
  split at h
  · cases h; exact Iff.rfl
  · split at h
    · cases h; exact ⟨.symm, .symm⟩
    · cases h

theorem orientEquations_oriented : ∀ (es : List KBEquation), ∀ r ∈ (orientEquations es).1,
    r.oriented
  | [], r, h => nomatch h
  | e :: es, r, h => by
      rw [orientEquations] at h
      split at h
      · exact orientEquations_oriented es r h
      · split at h
        · next r' hr' =>
            rcases List.mem_cons.1 h with rfl | h
            · exact orientEquation_oriented hr'
            · exact orientEquations_oriented es r h
        · exact orientEquations_oriented es r h

/-- Orientation keeps the theory. -/
theorem orientEquations_theory (axioms : List KBEquation) : ∀ es : List KBEquation,
    ((∀ r ∈ (orientEquations es).1, KBTheory axioms r.lhs r.rhs) ∧
      ∀ e ∈ (orientEquations es).2, KBTheory axioms e.lhs e.rhs) ↔
        ∀ e ∈ es, KBTheory axioms e.lhs e.rhs
  | [] => by simp [orientEquations]
  | e :: es => by
      have ih := orientEquations_theory axioms es
      rw [orientEquations]
      split
      · next k =>
          rw [ih, List.forall_mem_cons]
          exact ⟨fun h => ⟨k ▸ .refl _, h⟩, fun h => h.2⟩
      · split
        · next r hr =>
            rw [List.forall_mem_cons, List.forall_mem_cons, and_assoc, ih,
              orientEquation_theory hr]
        · rw [List.forall_mem_cons, List.forall_mem_cons, ← ih]
          exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

/-! ## Positions, matching and unification -/

namespace KBTerm

mutual
/-- The subterms of a term that are not variables, each with the context around it. -/
def holes : KBTerm → List (KBTerm × (KBTerm → KBTerm))
  | .var _ => []
  | .app f args =>
      (.app f args, id) :: (holesList args).map fun h => (h.1, fun x => .app f (h.2 x))

/-- The same for a list of terms. -/
def holesList : List KBTerm → List (KBTerm × (KBTerm → List KBTerm))
  | [] => []
  | t :: ts =>
      ((holes t).map fun h => (h.1, fun x => h.2 x :: ts)) ++
        (holesList ts).map fun h => (h.1, fun x => t :: h.2 x)
end

/-- A context is the identity, or a context inside an argument. -/
inductive IsContext : (KBTerm → KBTerm) → Prop where
  | id : IsContext id
  | arg {c : KBTerm → KBTerm} (f : Nat) (pre post : List KBTerm) :
      IsContext c → IsContext fun x => .app f (pre ++ c x :: post)

mutual
theorem holes_spec : ∀ (t : KBTerm), ∀ h ∈ t.holes, IsContext h.2 ∧ h.2 h.1 = t
  | .var _, h, hm => nomatch hm
  | .app f args, h, hm => by
      rw [holes] at hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨.id, rfl⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm
        obtain ⟨pre, post, c, hc, e, k'⟩ := holesList_spec args k hk
        refine ⟨?_, _root_.congrArg (KBTerm.app f) k'⟩
        have : (fun x => KBTerm.app f (k.2 x)) = fun x => .app f (pre ++ c x :: post) :=
          funext fun x => _root_.congrArg _ (e x)
        exact this ▸ .arg f pre post hc

theorem holesList_spec : ∀ (ts : List KBTerm), ∀ h ∈ holesList ts,
    ∃ pre post c, IsContext c ∧ (∀ x, h.2 x = pre ++ c x :: post) ∧ h.2 h.1 = ts
  | [], h, hm => nomatch hm
  | t :: ts, h, hm => by
      rw [holesList] at hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm
        obtain ⟨hc, e⟩ := holes_spec t k hk
        exact ⟨[], ts, k.2, hc, fun _ => rfl, _root_.congrArg (· :: ts) e⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm
        obtain ⟨pre, post, c, hc, e, k'⟩ := holesList_spec ts k hk
        exact ⟨t :: pre, post, c, hc, fun x => _root_.congrArg (t :: ·) (e x),
          _root_.congrArg (t :: ·) k'⟩
end

theorem IsContext.step {rules : List KBRule} {c : KBTerm → KBTerm} (hc : IsContext c)
    {s t : KBTerm} (h : KBStep rules s t) : KBStep rules (c s) (c t) := by
  induction hc with
  | id => exact h
  | arg f pre post _ ih => exact .arg f pre post ih

/-- Substitution goes into a context. -/
theorem IsContext.subst {c : KBTerm → KBTerm} (hc : IsContext c) (σ : Nat → KBTerm) :
    ∃ d, IsContext d ∧ ∀ x, (c x).subst σ = d (x.subst σ) := by
  induction hc with
  | id => exact ⟨_, .id, fun _ => rfl⟩
  | arg f pre post _ ih =>
      obtain ⟨d, hd, e⟩ := ih
      refine ⟨_, .arg f (pre.map (KBTerm.subst σ)) (post.map (KBTerm.subst σ)) hd, fun x => ?_⟩
      rw [subst_app, List.map_append, List.map_cons, e]

mutual
/-- Find values for the variables of a pattern that turn it into the given term.  `b` holds
the values found so far. -/
def matchTerm : KBTerm → KBTerm → List (Nat × KBTerm) → Option (List (Nat × KBTerm))
  | .var n, t, b =>
      match b.lookup n with
      | some u => if u = t then some b else none
      | none => some ((n, t) :: b)
  | .app _ _, .var _, _ => none
  | .app f ps, .app g ts, b => if f = g then matchList ps ts b else none

/-- Matching for lists. -/
def matchList : List KBTerm → List KBTerm → List (Nat × KBTerm) → Option (List (Nat × KBTerm))
  | [], [], b => some b
  | p :: ps, t :: ts, b => (matchTerm p t b).bind (matchList ps ts)
  | _, _, _ => none
end

/-- The substitution given by a list of values. -/
def ofBindings (b : List (Nat × KBTerm)) (n : Nat) : KBTerm := (b.lookup n).getD (.var n)

theorem ofBindings_eq {b : List (Nat × KBTerm)} {n : Nat} {t : KBTerm}
    (h : b.lookup n = some t) : ofBindings b n = t := by
  rw [ofBindings, h]; rfl

mutual
/-- **Matching is complete.**  If `t` is the instance of the pattern `p` by `σ`, and `σ` agrees
with the values found so far, then matching succeeds.  The values that it returns extend the
old ones and agree with `σ`, and all their extensions turn `p` into `t`. -/
theorem matchTerm_complete (σ : Nat → KBTerm) : ∀ (p : KBTerm) (b : List (Nat × KBTerm)),
    (∀ n u, b.lookup n = some u → u = σ n) →
      ∃ b', matchTerm p (p.subst σ) b = some b' ∧ (∀ n u, b'.lookup n = some u → u = σ n) ∧
        (∀ n u, b.lookup n = some u → b'.lookup n = some u) ∧
          ∀ c : List (Nat × KBTerm), (∀ n u, b'.lookup n = some u → c.lookup n = some u) →
            p.subst (ofBindings c) = p.subst σ
  | .var n, b, hb => by
      cases h : b.lookup n with
      | some u =>
          have e := hb n u h
          refine ⟨b, by simp [matchTerm, subst, h, e], hb, fun _ _ k => k, fun c hc => ?_⟩
          exact (ofBindings_eq (hc n u h)).trans e
      | none =>
          have look : ∀ m, List.lookup m ((n, σ n) :: b) =
              if m = n then some (σ n) else b.lookup m := by
            intro m
            rw [List.lookup_cons]
            by_cases k : m = n
            · simp [k]
            · rw [if_neg k, beq_eq_false_iff_ne.2 k]
          refine ⟨(n, σ n) :: b, by simp [matchTerm, subst, h], fun m u k => ?_, fun m u k => ?_,
            fun c hc => ?_⟩
          · rw [look] at k
            split at k
            · next e => cases k; rw [e]
            · exact hb m u k
          · rw [look, if_neg, k]
            rintro rfl
            cases h.symm.trans k
          · exact ofBindings_eq (hc n (σ n) (by rw [look, if_pos rfl]))
  | .app f ps, b, hb => by
      obtain ⟨b', h, h₁, h₂, h₃⟩ := matchList_complete σ ps b hb
      refine ⟨b', by rw [subst, matchTerm, if_pos rfl, h], h₁, h₂, fun c hc => ?_⟩
      rw [subst, subst, h₃ c hc]

/-- The same for lists. -/
theorem matchList_complete (σ : Nat → KBTerm) : ∀ (ps : List KBTerm) (b : List (Nat × KBTerm)),
    (∀ n u, b.lookup n = some u → u = σ n) →
      ∃ b', matchList ps (substList σ ps) b = some b' ∧
        (∀ n u, b'.lookup n = some u → u = σ n) ∧
        (∀ n u, b.lookup n = some u → b'.lookup n = some u) ∧
          ∀ c : List (Nat × KBTerm), (∀ n u, b'.lookup n = some u → c.lookup n = some u) →
            substList (ofBindings c) ps = substList σ ps
  | [], b, hb => ⟨b, by rw [substList, matchList], hb, fun _ _ k => k, fun _ _ => rfl⟩
  | p :: ps, b, hb => by
      obtain ⟨b₁, h, h₁, h₂, h₃⟩ := matchTerm_complete σ p b hb
      obtain ⟨b₂, k, k₁, k₂, k₃⟩ := matchList_complete σ ps b₁ h₁
      refine ⟨b₂, by rw [substList, matchList, h, Option.bind_some, k], k₁,
        fun n u e => k₂ n u (h₂ n u e), fun c hc => ?_⟩
      rw [substList, substList, h₃ c fun n u e => hc n u (k₂ n u e), k₃ c hc]
end

mutual
/-- `n` occurs in the term. -/
def occurs (n : Nat) : KBTerm → Bool
  | .var m => n == m
  | .app _ args => occursList n args

/-- `n` occurs in one of the terms. -/
def occursList (n : Nat) : List KBTerm → Bool
  | [] => false
  | t :: ts => occurs n t || occursList n ts
end

/-- Unification (Robinson), with a bound for the number of steps.  `σ` is the substitution
built so far. -/
def unifyAux : Nat → List (KBTerm × KBTerm) → (Nat → KBTerm) → Option (Nat → KBTerm)
  | 0, _, _ => none
  | _ + 1, [], σ => some σ
  | n + 1, (s, t) :: es, σ =>
      if s = t then unifyAux n es σ else
      match s, t with
      | .app f ss, .app g ts =>
          if f = g ∧ ss.length = ts.length then unifyAux n (ss.zip ts ++ es) σ else none
      | .var x, t | t, .var x =>
          if occurs x t then none else
          let δ : Nat → KBTerm := fun y => if y = x then t else .var y
          unifyAux n (es.map fun e => (e.1.subst δ, e.2.subst δ)) fun y => (σ y).subst δ

/-- A substitution that makes the two terms equal, if the search finds one.  The answer is
checked. -/
def unify (s t : KBTerm) : Option (Nat → KBTerm) :=
  (unifyAux (4 * (s.size + t.size)) [(s, t)] .var).filter fun σ =>
    decide (s.subst σ = t.subst σ)

theorem unify_sound {s t : KBTerm} {σ : Nat → KBTerm} (h : unify s t = some σ) :
    s.subst σ = t.subst σ :=
  of_decide_eq_true (Option.filter_eq_some_iff.1 h).2

end KBTerm

/-! ## Rewriting with a list of rules -/

/-- Apply a rule at the root, if its left side matches the term.  The match is checked. -/
def rewriteRootWithRule? (r : KBRule) (t : KBTerm) : Option KBTerm :=
  match KBTerm.matchTerm r.lhs t [] with
  | none => none
  | some b =>
      if r.lhs.subst (KBTerm.ofBindings b) = t then some (r.rhs.subst (KBTerm.ofBindings b))
      else none

/-- A rule applies at the root of every instance of its left side. -/
theorem rewriteRootWithRule?_ne_none (r : KBRule) (σ : Nat → KBTerm) :
    rewriteRootWithRule? r (r.lhs.subst σ) ≠ none := by
  obtain ⟨b, h, _, _, k⟩ := KBTerm.matchTerm_complete σ r.lhs [] fun _ _ h => nomatch h
  simp [rewriteRootWithRule?, h, k b fun _ _ h => h]

/-- Apply the first rule that matches at the root. -/
def rewriteRoot? (rules : List KBRule) (t : KBTerm) : Option KBTerm :=
  rules.findSome? fun r => rewriteRootWithRule? r t

mutual
/-- Rewrite at the first position where a rule applies: the root, if possible, and otherwise in
the arguments from left to right.  A variable has a root position too. -/
def rewriteOnce? (rules : List KBRule) : KBTerm → Option KBTerm
  | .var n => rewriteRoot? rules (.var n)
  | .app f args =>
      match rewriteRoot? rules (.app f args) with
      | some u => some u
      | none => (rewriteOnceList? rules args).map (.app f)

/-- Rewrite the first term of a list that can be rewritten. -/
def rewriteOnceList? (rules : List KBRule) : List KBTerm → Option (List KBTerm)
  | [] => none
  | t :: ts =>
      match rewriteOnce? rules t with
      | some u => some (u :: ts)
      | none => (rewriteOnceList? rules ts).map (t :: ·)
end

theorem rewriteRootWithRule?_sound {rules : List KBRule} {r : KBRule} (hr : r ∈ rules)
    {t u : KBTerm} (h : rewriteRootWithRule? r t = some u) : KBStep rules t u := by
  rw [rewriteRootWithRule?] at h
  split at h
  · cases h
  · split at h
    · next e => cases h; exact e ▸ .root _ hr
    · cases h

theorem rewriteRoot?_sound {rules : List KBRule} {t u : KBTerm}
    (h : rewriteRoot? rules t = some u) : KBStep rules t u := by
  obtain ⟨r, hr, h⟩ := List.exists_of_findSome?_eq_some h
  exact rewriteRootWithRule?_sound hr h

mutual
/-- What `rewriteOnce?` returns is a rewrite step. -/
theorem rewriteOnce?_sound {rules : List KBRule} : ∀ {t u : KBTerm},
    rewriteOnce? rules t = some u → KBStep rules t u
  | .var _, _, h => rewriteRoot?_sound (by rwa [rewriteOnce?] at h)
  | .app f args, u, h => by
      rw [rewriteOnce?] at h
      split at h
      · next k => cases h; exact rewriteRoot?_sound k
      · obtain ⟨us, hus, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨pre, s, v, post, rfl, rfl, hs⟩ := rewriteOnceList?_sound hus
        exact .arg f pre post hs

/-- What `rewriteOnceList?` returns is a rewrite step in one term of the list. -/
theorem rewriteOnceList?_sound {rules : List KBRule} : ∀ {ts us : List KBTerm},
    rewriteOnceList? rules ts = some us →
      ∃ pre s u post, ts = pre ++ s :: post ∧ us = pre ++ u :: post ∧ KBStep rules s u
  | [], _, h => by rw [rewriteOnceList?] at h; cases h
  | t :: ts, us, h => by
      rw [rewriteOnceList?] at h
      split at h
      · next u k => cases h; exact ⟨[], t, u, ts, rfl, rfl, rewriteOnce?_sound k⟩
      · obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨pre, s, u, post, rfl, rfl, hs⟩ := rewriteOnceList?_sound hvs
        exact ⟨t :: pre, s, u, post, rfl, rfl, hs⟩
end

theorem rewriteOnceList?_ne_none {rules : List KBRule} {s : KBTerm} (post : List KBTerm)
    (h : rewriteOnce? rules s ≠ none) :
    ∀ pre : List KBTerm, rewriteOnceList? rules (pre ++ s :: post) ≠ none
  | [] => by
      rw [List.nil_append, rewriteOnceList?]
      split
      · nofun
      · next k => exact absurd k h
  | t :: pre => by
      rw [List.cons_append, rewriteOnceList?]
      split
      · nofun
      · exact fun k => rewriteOnceList?_ne_none post h pre (Option.map_eq_none_iff.1 k)

/-- **`rewriteOnce?` stops exactly at the normal forms**: it returns nothing if and only if no
rule applies at any position, for any substitution. -/
theorem rewriteOnce?_eq_none {rules : List KBRule} {t : KBTerm} :
    rewriteOnce? rules t = none ↔ ∀ u, ¬ KBStep rules t u := by
  constructor
  · intro h u hs
    induction hs with
    | @root r σ hr =>
        have k : rewriteRoot? rules (r.lhs.subst σ) ≠ none := fun k =>
          rewriteRootWithRule?_ne_none r σ (List.findSome?_eq_none_iff.1 k r hr)
        generalize r.lhs.subst σ = t at h k
        cases t with
        | var n => exact k (by rwa [rewriteOnce?] at h)
        | app f args =>
            rw [rewriteOnce?] at h
            split at h
            · cases h
            · next e => exact k e
    | arg f pre post _ ih =>
        rw [rewriteOnce?] at h
        split at h
        · cases h
        · exact rewriteOnceList?_ne_none post ih pre (Option.map_eq_none_iff.1 h)
  · intro h
    cases k : rewriteOnce? rules t with
    | none => rfl
    | some u => exact absurd (rewriteOnce?_sound k) (h u)

/-- A rule whose left side is a variable applies to every term, a variable included.  Such a
rule is never oriented, so completion doesn't produce it. -/
theorem rewriteOnce?_var_lhs :
    rewriteOnce? [⟨.var 0, .app 0 []⟩] (.var 0) = some (.app 0 []) := by decide

/-- Rewrite until no rule applies, at most `fuel` times. -/
def normalizeWithFuel : Nat → List KBRule → KBTerm → KBTerm
  | 0, _, t => t
  | fuel + 1, rules, t =>
    match rewriteOnce? rules t with
    | none => t
    | some u => normalizeWithFuel fuel rules u

theorem normalizeWithFuel_stable {rules : List KBRule} {t : KBTerm}
    (h : rewriteOnce? rules t = none) :
    ∀ fuel, normalizeWithFuel fuel rules t = t := by
  intro fuel
  cases fuel with
  | zero => rfl
  | succ fuel => simp [normalizeWithFuel, h]

/-- A term and its normalization are equal in the theory of the rules. -/
theorem normalizeWithFuel_theory (rules : List KBRule) : ∀ (fuel : Nat) (t : KBTerm),
    KBTheory (rules.map KBRule.toEquation) t (normalizeWithFuel fuel rules t)
  | 0, t => .refl t
  | fuel + 1, t => by
      rw [normalizeWithFuel]
      split
      · exact .refl t
      · next u h => exact .trans (rewriteOnce?_sound h).theory (normalizeWithFuel_theory rules fuel u)

/-- Normalize a term.  The number of steps is bounded by the square of its size, so the result
need not be a normal form. -/
def normalizeTerm (rules : List KBRule) (t : KBTerm) : KBTerm :=
  normalizeWithFuel (t.size * t.size) rules t

theorem normalizeTerm_theory (rules : List KBRule) (t : KBTerm) :
    KBTheory (rules.map KBRule.toEquation) t (normalizeTerm rules t) :=
  normalizeWithFuel_theory rules _ t

/-- Normalize both sides of a rule. -/
def simplifyRule (rules : List KBRule) (r : KBRule) : KBRule :=
  { lhs := normalizeTerm rules r.lhs
    rhs := normalizeTerm rules r.rhs }

/-- Normalize both sides of an equation. -/
def simplifyEquation (rules : List KBRule) (e : KBEquation) : KBEquation :=
  { lhs := normalizeTerm rules e.lhs
    rhs := normalizeTerm rules e.rhs }

/-! ## Inter-reduction -/

/-- The two sides are the same term. -/
def ruleIsTrivial (r : KBRule) : Bool := r.lhs == r.rhs

/-- Remove the rules with equal sides. -/
def deleteTrivialRules (rules : List KBRule) : List KBRule :=
  rules.filter (fun r => !ruleIsTrivial r)

/-- Normalize the right side of a rule with the other rules, if the result is still
oriented. -/
def composeRule (rules : List KBRule) (r : KBRule) : KBRule :=
  let r' : KBRule := { lhs := r.lhs, rhs := normalizeTerm rules r.rhs }
  if KBTerm.greater r'.lhs r'.rhs then r' else r

/-- Compose the rules one after the other, each with all the others. -/
def composeRules : List KBRule → List KBRule → List KBRule
  | done, [] => done
  | done, r :: rs => composeRules (done ++ [composeRule (done ++ rs) r]) rs

/-- Compose all rules and remove the trivial ones. -/
def interReduceStep (rules : List KBRule) : List KBRule :=
  deleteTrivialRules (composeRules [] rules)

/-- Take out the rules whose left side can be rewritten with the other rules.  They come back
as equations. -/
def collapseRules : List KBRule → List KBRule → List KBRule × List KBEquation
  | done, [] => (done, [])
  | done, r :: rs =>
      match rewriteOnce? (done ++ rs) r.lhs with
      | none => collapseRules (done ++ [r]) rs
      | some l =>
          let tail := collapseRules done rs
          (tail.1, ⟨l, r.rhs⟩ :: tail.2)

/-- All members of the list are equations of the theory. -/
def KBTheory.Holds (axioms : List KBEquation) (rules : List KBRule) : Prop :=
  ∀ r ∈ rules, KBTheory axioms r.lhs r.rhs

theorem KBTheory.Holds.theory {axioms : List KBEquation} {rules : List KBRule}
    (h : KBTheory.Holds axioms rules) {s t : KBTerm}
    (hs : KBTheory (rules.map KBRule.toEquation) s t) : KBTheory axioms s t :=
  hs.of_axioms fun e he => by obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he; exact h r hr

theorem composeRule_oriented {rules : List KBRule} {r : KBRule} (h : r.oriented) :
    (composeRule rules r).oriented := by
  rw [composeRule]
  dsimp only
  split
  · next k => exact k
  · exact h

theorem composeRule_theory {axioms : List KBEquation} {rules : List KBRule}
    (h : KBTheory.Holds axioms rules) (r : KBRule) :
    KBTheory axioms (composeRule rules r).lhs (composeRule rules r).rhs ↔
      KBTheory axioms r.lhs r.rhs := by
  rw [composeRule]
  dsimp only
  split
  · have e := h.theory (normalizeTerm_theory rules r.rhs)
    exact ⟨fun k => .trans k (.symm e), fun k => .trans k e⟩
  · exact Iff.rfl

theorem composeRules_oriented : ∀ (rs done : List KBRule),
    (∀ r ∈ done, r.oriented) → (∀ r ∈ rs, r.oriented) → ∀ r ∈ composeRules done rs, r.oriented
  | [], done, h, _ => h
  | r :: rs, done, h, hs => by
      refine composeRules_oriented rs _ (fun q hq => ?_) fun q hq => hs q (List.mem_cons_of_mem _ hq)
      rcases List.mem_append.1 hq with hq | hq
      · exact h q hq
      · rw [List.mem_singleton.1 hq]
        exact composeRule_oriented (hs r List.mem_cons_self)

theorem composeRules_theory (axioms : List KBEquation) : ∀ (rs done : List KBRule),
    KBTheory.Holds axioms (composeRules done rs) ↔ KBTheory.Holds axioms (done ++ rs)
  | [], done => by rw [composeRules, List.append_nil]
  | r :: rs, done => by
      rw [composeRules, composeRules_theory axioms rs]
      unfold KBTheory.Holds
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true]
      constructor
      · rintro ⟨⟨h₁, h₂⟩, h₃⟩
        have h : KBTheory.Holds axioms (done ++ rs) := List.forall_mem_append.2 ⟨h₁, h₃⟩
        exact ⟨h₁, (composeRule_theory h r).1 h₂, h₃⟩
      · rintro ⟨h₁, h₂, h₃⟩
        have h : KBTheory.Holds axioms (done ++ rs) := List.forall_mem_append.2 ⟨h₁, h₃⟩
        exact ⟨⟨h₁, (composeRule_theory h r).2 h₂⟩, h₃⟩

theorem deleteTrivialRules_theory (axioms : List KBEquation) (rules : List KBRule) :
    KBTheory.Holds axioms (deleteTrivialRules rules) ↔ KBTheory.Holds axioms rules := by
  constructor
  · intro h r hr
    by_cases k : ruleIsTrivial r = true
    · exact eq_of_beq k ▸ .refl _
    · exact h r (List.mem_filter.2 ⟨hr, by simpa using k⟩)
  · exact fun h r hr => h r (List.mem_filter.1 hr).1

theorem collapseRules_oriented : ∀ (rs done : List KBRule),
    (∀ r ∈ done, r.oriented) → (∀ r ∈ rs, r.oriented) →
      ∀ r ∈ (collapseRules done rs).1, r.oriented
  | [], done, h, _ => h
  | r :: rs, done, h, hs => by
      have hs' : ∀ q ∈ rs, q.oriented := fun q hq => hs q (List.mem_cons_of_mem _ hq)
      rw [collapseRules]
      split
      · refine collapseRules_oriented rs _ (fun q hq => ?_) hs'
        rcases List.mem_append.1 hq with hq | hq
        · exact h q hq
        · rw [List.mem_singleton.1 hq]
          exact hs r List.mem_cons_self
      · exact collapseRules_oriented rs done h hs'

theorem collapseRules_theory (axioms : List KBEquation) : ∀ (rs done : List KBRule),
    (KBTheory.Holds axioms (collapseRules done rs).1 ∧
      ∀ e ∈ (collapseRules done rs).2, KBTheory axioms e.lhs e.rhs) ↔
        KBTheory.Holds axioms (done ++ rs)
  | [], done => by simp [collapseRules]
  | r :: rs, done => by
      rw [collapseRules]
      split
      · rw [collapseRules_theory axioms rs, List.append_assoc]
        rfl
      · next l hl =>
          dsimp only
          rw [List.forall_mem_cons, and_left_comm, collapseRules_theory axioms rs done]
          have split : KBTheory.Holds axioms (done ++ r :: rs) ↔
              KBTheory axioms r.lhs r.rhs ∧ KBTheory.Holds axioms (done ++ rs) := by
            unfold KBTheory.Holds
            simp only [List.forall_mem_append, List.forall_mem_cons]
            exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
          rw [split]
          refine and_congr_left fun h => ?_
          have e := h.theory (rewriteOnce?_sound hl).theory
          exact ⟨fun k => .trans e k, fun k => .trans (.symm e) k⟩

/-! ## Superposition and critical pairs -/

/-- An overlap of two rules: the term where both apply, and the two results. -/
structure CPair where
  peak : KBTerm
  left : KBTerm
  right : KBTerm
  first : KBRule
  second : KBRule
  deriving Repr

/-- Rename the variables of a rule. -/
def KBRule.rename (f : Nat → Nat) (r : KBRule) : KBRule :=
  { lhs := r.lhs.subst fun n => .var (f n)
    rhs := r.rhs.subst fun n => .var (f n) }

/-- The overlap at one position of the left side of `r₁`: unify the subterm there with the
left side of `r₂`.  The variables of the two rules must be disjoint. -/
def superposeAt (r₁ r₂ : KBRule) (h : KBTerm × (KBTerm → KBTerm)) : Option CPair :=
  (KBTerm.unify h.1 r₂.lhs).map fun σ =>
    { peak := r₁.lhs.subst σ
      left := r₁.rhs.subst σ
      right := (h.2 r₂.rhs).subst σ
      first := r₁
      second := r₂ }

/-- The overlap of two rules at the root of both, after renaming the variables apart. -/
def rootSuperpose (r₁ r₂ : KBRule) : List CPair :=
  (superposeAt (r₁.rename (2 * ·)) (r₂.rename (2 * · + 1))
    ((r₁.rename (2 * ·)).lhs, id)).toList

/-- The overlaps of two rules: the left side of the second with each subterm of the left side
of the first that is not a variable, after renaming the variables apart. -/
def superposeTwo (r₁ r₂ : KBRule) : List CPair :=
  (r₁.rename (2 * ·)).lhs.holes.filterMap
    (superposeAt (r₁.rename (2 * ·)) (r₂.rename (2 * · + 1)))

/-- All overlaps of the rules in a list. -/
def superposeRules (rules : List KBRule) : List CPair :=
  (rules.map (fun r₁ => rules.map (fun r₂ => superposeTwo r₁ r₂))).flatten.flatten

/-- The equation between the two results. -/
def CPair.toEquation (cp : CPair) : KBEquation :=
  { lhs := cp.left, rhs := cp.right }

theorem KBTerm.subst_subst (σ τ : Nat → KBTerm) : ∀ t : KBTerm,
    (t.subst σ).subst τ = t.subst fun n => (σ n).subst τ := fun t =>
  KBTerm.rec (motive_1 := fun t => (t.subst σ).subst τ = t.subst fun n => (σ n).subst τ)
    (motive_2 := fun ts => ts.map (fun t => (t.subst σ).subst τ) =
      ts.map fun t => t.subst fun n => (σ n).subst τ)
    (fun _ => rfl)
    (fun f args ih => by
      simp only [KBTerm.subst_app, List.map_map]
      exact _root_.congrArg _ ih)
    rfl (fun t ts h hs => by simp only [List.map_cons, h, hs]) t

/-- Each overlap is a peak: the two rules rewrite its source to its two sides. -/
theorem superposeTwo_peak {rules : List KBRule} {r₁ r₂ : KBRule} (h₁ : r₁ ∈ rules)
    (h₂ : r₂ ∈ rules) {cp : CPair} (h : cp ∈ superposeTwo r₁ r₂) :
    KBStep rules cp.peak cp.left ∧ KBStep rules cp.peak cp.right := by
  obtain ⟨c, hc, h⟩ := List.mem_filterMap.1 h
  obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hctx, e⟩ := KBTerm.holes_spec _ c hc
  obtain ⟨d, hd, hsub⟩ := hctx.subst σ
  dsimp only
  constructor
  · simp only [KBRule.rename, KBTerm.subst_subst]
    exact .root _ h₁
  · rw [← e, hsub, hsub, KBTerm.unify_sound hσ]
    refine hd.step ?_
    simp only [KBRule.rename, KBTerm.subst_subst]
    exact .root _ h₂

theorem mem_superposeRules {rules : List KBRule} {cp : CPair} :
    cp ∈ superposeRules rules ↔ ∃ r₁ ∈ rules, ∃ r₂ ∈ rules, cp ∈ superposeTwo r₁ r₂ := by
  unfold superposeRules
  constructor
  · intro h
    obtain ⟨l, hl, h⟩ := List.mem_flatten.1 h
    obtain ⟨m, hm, hl⟩ := List.mem_flatten.1 hl
    obtain ⟨r₁, h₁, rfl⟩ := List.mem_map.1 hm
    obtain ⟨r₂, h₂, rfl⟩ := List.mem_map.1 hl
    exact ⟨r₁, h₁, r₂, h₂, h⟩
  · rintro ⟨r₁, h₁, r₂, h₂, h⟩
    exact List.mem_flatten.2 ⟨_, List.mem_flatten.2
      ⟨_, List.mem_map_of_mem h₁, List.mem_map_of_mem h₂⟩, h⟩

/-- The two sides of each overlap are equal in the theory of the rules. -/
theorem superposeTwo_sound {rules : List KBRule} {cp : CPair} (h : cp ∈ superposeRules rules) :
    KBTheory (rules.map KBRule.toEquation) cp.left cp.right := by
  obtain ⟨r₁, h₁, r₂, h₂, h⟩ := mem_superposeRules.1 h
  obtain ⟨hl, hr⟩ := superposeTwo_peak h₁ h₂ h
  exact .trans (.symm hl.theory) hr.theory

/-! ## Completion loop: orient, inter-reduce, superpose -/

/-- Equations still to treat, and the rules so far. -/
structure CompletionState where
  pending : List KBEquation
  rules : List KBRule
  deriving Repr, DecidableEq

/-- The equations and the rules of a state together. -/
def CompletionState.equations (st : CompletionState) : List KBEquation :=
  st.pending ++ st.rules.map KBRule.toEquation

/-- Normalize the pending equations with the rules, and orient them. -/
def orientationPass (st : CompletionState) : CompletionState :=
  let oriented := orientEquations (st.pending.map (simplifyEquation st.rules))
  { pending := oriented.2
    rules := st.rules ++ oriented.1 }

/-- Keep the first copy of each equation. -/
def dedupEquations : List KBEquation → List KBEquation
  | [] => []
  | e :: es => e :: (dedupEquations es).filter fun e' => decide (e' ≠ e)

/-- Normalize equations with the rules, drop those that become solved, and keep one copy of
each of the others. -/
def reduceEquations (rules : List KBRule) (es : List KBEquation) : List KBEquation :=
  dedupEquations ((es.map (simplifyEquation rules)).filter fun e => decide (e.lhs ≠ e.rhs))

/-- Add the equations of all overlaps.  Only the unsolved ones stay pending. -/
def superpositionPass (st : CompletionState) : CompletionState :=
  { pending := reduceEquations st.rules
      (st.pending ++ (superposeRules st.rules).map CPair.toEquation)
    rules := st.rules }

/-- Take out the rules with a reducible left side, and compose the rest. -/
def interReductionPass (st : CompletionState) : CompletionState :=
  let collapsed := collapseRules [] st.rules
  { pending := collapsed.2 ++ st.pending
    rules := interReduceStep collapsed.1 }

/-- One round.  Inter-reduction comes before superposition, so that overlaps are computed for
fewer rules. -/
def completionStep (st : CompletionState) : CompletionState :=
  superpositionPass (interReductionPass (orientationPass st))

/-- A given number of rounds. -/
def completionLoop : Nat → CompletionState → CompletionState
  | 0, st => st
  | fuel + 1, st => completionLoop fuel (completionStep st)

/-- Run completion on a list of equations. -/
def complete (fuel : Nat) (eqs : List KBEquation) : CompletionState :=
  completionLoop fuel { pending := eqs, rules := [] }

/-! ## Correctness of completion -/

/-- A theory contains a state if it contains all its equations and rules. -/
def CompletionState.In (st : CompletionState) (axioms : List KBEquation) : Prop :=
  (∀ e ∈ st.pending, KBTheory axioms e.lhs e.rhs) ∧ KBTheory.Holds axioms st.rules

theorem CompletionState.in_iff (st : CompletionState) (axioms : List KBEquation) :
    st.In axioms ↔ ∀ e ∈ st.equations, KBTheory axioms e.lhs e.rhs := by
  unfold CompletionState.In CompletionState.equations KBTheory.Holds
  simp only [List.forall_mem_append, List.forall_mem_map]
  exact Iff.rfl

theorem simplifyEquation_theory {axioms : List KBEquation} {rules : List KBRule}
    (h : KBTheory.Holds axioms rules) (e : KBEquation) :
    KBTheory axioms (simplifyEquation rules e).lhs (simplifyEquation rules e).rhs ↔
      KBTheory axioms e.lhs e.rhs := by
  have h₁ := h.theory (normalizeTerm_theory rules e.lhs)
  have h₂ := h.theory (normalizeTerm_theory rules e.rhs)
  exact ⟨fun k => .trans h₁ (.trans k (.symm h₂)), fun k => .trans (.symm h₁) (.trans k h₂)⟩

theorem orientationPass_in (st : CompletionState) (axioms : List KBEquation) :
    (orientationPass st).In axioms ↔ st.In axioms := by
  unfold CompletionState.In orientationPass
  dsimp only
  have h := orientEquations_theory axioms (st.pending.map (simplifyEquation st.rules))
  have key : KBTheory.Holds axioms st.rules →
      ((∀ e ∈ st.pending.map (simplifyEquation st.rules), KBTheory axioms e.lhs e.rhs) ↔
        ∀ e ∈ st.pending, KBTheory axioms e.lhs e.rhs) := by
    intro hr
    rw [List.forall_mem_map]
    exact forall₂_congr fun e _ => simplifyEquation_theory hr e
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨hr, h₂⟩ := List.forall_mem_append.1 h₂
    exact ⟨(key hr).1 (h.1 ⟨h₂, h₁⟩), hr⟩
  · rintro ⟨h₁, hr⟩
    obtain ⟨h₂, h₁⟩ := h.2 ((key hr).2 h₁)
    exact ⟨h₁, List.forall_mem_append.2 ⟨hr, h₂⟩⟩

theorem mem_dedupEquations {e : KBEquation} : ∀ {es : List KBEquation},
    e ∈ dedupEquations es ↔ e ∈ es
  | [] => Iff.rfl
  | a :: es => by
      rw [dedupEquations, List.mem_cons, List.mem_filter, mem_dedupEquations, List.mem_cons,
        decide_eq_true_iff]
      by_cases h : e = a <;> simp [h]

theorem dedupEquations_nodup : ∀ es : List KBEquation, (dedupEquations es).Nodup
  | [] => .nil
  | e :: es => by
      rw [dedupEquations, List.nodup_cons]
      exact ⟨fun h => by simpa using (List.mem_filter.1 h).2, (dedupEquations_nodup es).filter _⟩

/-- Each pending equation after a round is unsolved, and there is only one copy of it. -/
theorem completionStep_pending (st : CompletionState) :
    (completionStep st).pending.Nodup ∧ ∀ e ∈ (completionStep st).pending, e.lhs ≠ e.rhs :=
  ⟨dedupEquations_nodup _, fun _ h =>
    of_decide_eq_true (List.mem_filter.1 (mem_dedupEquations.1 h)).2⟩

theorem reduceEquations_theory {axioms : List KBEquation} {rules : List KBRule}
    (h : KBTheory.Holds axioms rules) (es : List KBEquation) :
    (∀ e ∈ reduceEquations rules es, KBTheory axioms e.lhs e.rhs) ↔
      ∀ e ∈ es, KBTheory axioms e.lhs e.rhs := by
  constructor
  · intro k e he
    refine (simplifyEquation_theory h e).1 ?_
    by_cases c : (simplifyEquation rules e).lhs = (simplifyEquation rules e).rhs
    · rw [c]; exact .refl _
    · exact k _ (mem_dedupEquations.2
        (List.mem_filter.2 ⟨List.mem_map_of_mem he, decide_eq_true c⟩))
  · intro k e he
    obtain ⟨e, he', rfl⟩ := List.mem_map.1 (List.mem_filter.1 (mem_dedupEquations.1 he)).1
    exact (simplifyEquation_theory h e).2 (k e he')

theorem superpositionPass_in (st : CompletionState) (axioms : List KBEquation) :
    (superpositionPass st).In axioms ↔ st.In axioms := by
  unfold CompletionState.In superpositionPass
  dsimp only
  refine and_congr_left fun h => ?_
  rw [reduceEquations_theory h, List.forall_mem_append, List.forall_mem_map]
  exact ⟨fun k => k.1, fun k => ⟨k, fun cp hcp => h.theory (superposeTwo_sound hcp)⟩⟩

theorem interReductionPass_in (st : CompletionState) (axioms : List KBEquation) :
    (interReductionPass st).In axioms ↔ st.In axioms := by
  unfold CompletionState.In interReductionPass interReduceStep
  dsimp only
  rw [List.forall_mem_append, deleteTrivialRules_theory, composeRules_theory, List.nil_append]
  have h := collapseRules_theory axioms st.rules []
  rw [List.nil_append] at h
  rw [← h]
  exact ⟨fun k => ⟨k.1.2, k.2, k.1.1⟩, fun k => ⟨⟨k.2.2, k.1⟩, k.2.1⟩⟩

theorem completionLoop_in (axioms : List KBEquation) : ∀ (fuel : Nat) (st : CompletionState),
    (completionLoop fuel st).In axioms ↔ st.In axioms
  | 0, _ => Iff.rfl
  | fuel + 1, st => by
      rw [completionLoop, completionLoop_in axioms fuel, completionStep, superpositionPass_in,
        interReductionPass_in, orientationPass_in]

/-- **Completion preserves the equational theory.**  After any number of rounds, the pending
equations and the rules together prove the same equations as the input. -/
theorem completion_preserves_equational_theory (fuel : Nat) (eqs : List KBEquation)
    (s t : KBTerm) :
    KBTheory (complete fuel eqs).equations s t ↔ KBTheory eqs s t := by
  have h : ∀ axioms, (∀ e ∈ (complete fuel eqs).equations, KBTheory axioms e.lhs e.rhs) ↔
      ∀ e ∈ eqs, KBTheory axioms e.lhs e.rhs := by
    intro axioms
    rw [← CompletionState.in_iff, complete, completionLoop_in, CompletionState.in_iff]
    simp [CompletionState.equations]
  exact ⟨KBTheory.of_axioms ((h eqs).2 fun _ => .axiom_),
    KBTheory.of_axioms ((h _).1 fun _ => .axiom_)⟩

theorem completionLoop_oriented : ∀ (fuel : Nat) (st : CompletionState),
    (∀ r ∈ st.rules, r.oriented) → ∀ r ∈ (completionLoop fuel st).rules, r.oriented
  | 0, _, h => h
  | fuel + 1, st, h => by
      refine completionLoop_oriented fuel _ fun r hr => ?_
      have h₁ : ∀ r ∈ (orientationPass st).rules, r.oriented :=
        List.forall_mem_append.2 ⟨h, orientEquations_oriented _⟩
      have h₂ := collapseRules_oriented (orientationPass st).rules [] (fun _ h => nomatch h) h₁
      exact composeRules_oriented _ [] (fun _ h => nomatch h) h₂ r (List.mem_filter.1 hr).1

/-- Every rule that completion produces is oriented. -/
theorem complete_oriented (fuel : Nat) (eqs : List KBEquation) :
    ∀ r ∈ (complete fuel eqs).rules, r.oriented :=
  completionLoop_oriented fuel _ fun _ h => nomatch h

/-- The rules of every stage of completion terminate. -/
theorem complete_terminates (fuel : Nat) (eqs : List KBEquation) :
    WellFounded fun t s => KBStep (complete fuel eqs).rules s t :=
  oriented_terminates (complete_oriented fuel eqs)

/-! ## Connection to the 77 Step constructors -/

/-- Classification of each Step constructor into a groupoid rule shape. -/
inductive RuleShape where
  | symmRefl
  | symmSymm
  | transReflLeft
  | transReflRight
  | transSymm
  | symmTrans
  | symmTransCongr
  | transAssoc
  | cancelLeft
  | cancelRight
  | identity  -- fallback for type-specific rules
  deriving Repr

/-- Map each of the 77 StepRules to its groupoid shape.  Only the ten groupoid and
cancellation rules have a shape of their own; the others go to `identity`. -/
def stepRuleShape : StepRule → RuleShape
  | .symm_refl => .symmRefl
  | .symm_symm => .symmSymm
  | .trans_refl_left => .transReflLeft
  | .trans_refl_right => .transReflRight
  | .trans_symm => .transSymm
  | .symm_trans => .symmTrans
  | .symm_trans_congr => .symmTransCongr
  | .trans_assoc => .transAssoc
  | .trans_cancel_left => .cancelLeft
  | .trans_cancel_right => .cancelRight
  | _ => .identity

/-- The (LHS, RHS) Expr pair for each rule shape. -/
def shapeExprPair : RuleShape → Expr × Expr
  | .symmRefl => (.symm .refl, .refl)
  | .symmSymm => (.symm (.symm (.atom 0)), .atom 0)
  | .transReflLeft => (.trans .refl (.atom 0), .atom 0)
  | .transReflRight => (.trans (.atom 0) .refl, .atom 0)
  | .transSymm => (.trans (.atom 0) (.symm (.atom 0)), .refl)
  | .symmTrans => (.trans (.symm (.atom 0)) (.atom 0), .refl)
  | .symmTransCongr =>
    (.symm (.trans (.atom 0) (.atom 1)),
     .trans (.symm (.atom 1)) (.symm (.atom 0)))
  | .transAssoc =>
    (.trans (.trans (.atom 0) (.atom 1)) (.atom 2),
     .trans (.atom 0) (.trans (.atom 1) (.atom 2)))
  | .cancelLeft =>
    (.trans (.atom 0) (.trans (.symm (.atom 0)) (.atom 1)), .atom 1)
  | .cancelRight =>
    (.trans (.symm (.atom 0)) (.trans (.atom 0) (.atom 1)), .atom 1)
  | .identity => (.trans .refl (.atom 0), .atom 0)

def stepRuleExprPair (r : StepRule) : Expr × Expr :=
  shapeExprPair (stepRuleShape r)

/-- Concrete KB rule for each catalogued Step constructor. -/
def StepToKBRule (r : StepRule) : KBRule :=
  let pair := stepRuleExprPair r
  { lhs := KBEncoding.encodeExpr pair.1
    rhs := KBEncoding.encodeExpr pair.2 }

/-- One KB rule for each of the 77 rules. -/
noncomputable def orientedStepRules : List KBRule :=
  allStepRules.map StepToKBRule

theorem orientedStepRules_length : orientedStepRules.length = 77 := by
  simp [orientedStepRules, allStepRules]

/-- The 10 core groupoid rules (the ones that are distinct shapes). -/
def groupoidRules : List KBRule := [
  -- symm_refl: symm(refl) → refl
  { lhs := KBEncoding.encode_symm KBEncoding.encode_refl
    rhs := KBEncoding.encode_refl },
  -- symm_symm: symm(symm(x)) → x
  { lhs := KBEncoding.encode_symm (KBEncoding.encode_symm (.var 0))
    rhs := .var 0 },
  -- trans_refl_left: trans(refl, x) → x
  { lhs := KBEncoding.encode_trans KBEncoding.encode_refl (.var 0)
    rhs := .var 0 },
  -- trans_refl_right: trans(x, refl) → x
  { lhs := KBEncoding.encode_trans (.var 0) KBEncoding.encode_refl
    rhs := .var 0 },
  -- trans_symm: trans(x, symm(x)) → refl
  { lhs := KBEncoding.encode_trans (.var 0) (KBEncoding.encode_symm (.var 0))
    rhs := KBEncoding.encode_refl },
  -- symm_trans: trans(symm(x), x) → refl
  { lhs := KBEncoding.encode_trans (KBEncoding.encode_symm (.var 0)) (.var 0)
    rhs := KBEncoding.encode_refl },
  -- symm_trans_congr: symm(trans(x,y)) → trans(symm(y), symm(x))
  { lhs := KBEncoding.encode_symm (KBEncoding.encode_trans (.var 0) (.var 1))
    rhs := KBEncoding.encode_trans (KBEncoding.encode_symm (.var 1))
             (KBEncoding.encode_symm (.var 0)) },
  -- trans_assoc: trans(trans(x,y),z) → trans(x, trans(y,z))
  { lhs := KBEncoding.encode_trans (KBEncoding.encode_trans (.var 0) (.var 1)) (.var 2)
    rhs := KBEncoding.encode_trans (.var 0) (KBEncoding.encode_trans (.var 1) (.var 2)) },
  -- cancel_left: trans(x, trans(symm(x), y)) → y
  { lhs := KBEncoding.encode_trans (.var 0)
             (KBEncoding.encode_trans (KBEncoding.encode_symm (.var 0)) (.var 1))
    rhs := .var 1 },
  -- cancel_right: trans(symm(x), trans(x, y)) → y
  { lhs := KBEncoding.encode_trans (KBEncoding.encode_symm (.var 0))
             (KBEncoding.encode_trans (.var 0) (.var 1))
    rhs := .var 1 }
]

theorem groupoidRules_length : groupoidRules.length = 10 := by rfl

/-- The ten completed groupoid rules are oriented. -/
theorem groupoidRules_oriented : ∀ r ∈ groupoidRules, r.oriented := by decide

/-- So rewriting with them terminates. -/
theorem groupoidRules_terminate : WellFounded fun t s => KBStep groupoidRules s t :=
  oriented_terminates groupoidRules_oriented

/-- The first eight rules, without the two cancellation rules, as equations. -/
def groupoidEquations : List KBEquation := (groupoidRules.take 8).map KBRule.toEquation

open KBEncoding in
/-- **Completion finds the two cancellation rules.**  After two rounds on the eight groupoid
equations, the rules are those eight and `x · (x⁻¹ · y) → y`, `x⁻¹ · (x · y) → y`, up to the
names of the variables. -/
theorem complete_groupoidEquations :
    (complete 2 groupoidEquations).rules = groupoidRules.take 8 ++
      [⟨encode_trans (.var 1) (encode_trans (encode_symm (.var 1)) (.var 4)), .var 4⟩,
        ⟨encode_trans (encode_symm (.var 1)) (encode_trans (.var 1) (.var 4)), .var 4⟩] := by
  decide +kernel

/-- After these two rounds nothing is pending, and further rounds change nothing. -/
theorem complete_groupoidEquations_stable (n : Nat) :
    (complete 2 groupoidEquations).pending = [] ∧
      complete (n + 2) groupoidEquations = complete 2 groupoidEquations := by
  refine ⟨by decide +kernel, ?_⟩
  have fixed : completionStep (complete 2 groupoidEquations) = complete 2 groupoidEquations := by
    decide +kernel
  have loop : ∀ (n : Nat) (st : CompletionState), completionStep st = st →
      completionLoop n st = st := by
    intro n
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih => exact fun st h => by rw [completionLoop, h, ih st h]
  have split : ∀ (n : Nat) (st : CompletionState),
      completionLoop (n + 2) st = completionLoop n (completionLoop 2 st) := fun _ _ => rfl
  exact (split n _).trans (loop n _ fixed)

/-- The rule `f(x) → x` overlaps itself, but that overlap is solved, so nothing is pending. -/
theorem complete_unary : complete 1 [⟨.app 3 [.var 0], .var 0⟩] =
    { pending := [], rules := [⟨.app 3 [.var 0], .var 0⟩] } := by
  decide +kernel

/-- The ten rules have 65 computed overlaps: the 48 critical pairs of `CriticalPairEnum`, the
7 of them at the root a second time with the rules exchanged, and each rule with itself. -/
theorem groupoidRules_overlaps : (superposeRules groupoidRules).length = 65 := by
  decide +kernel

/-- The two sides of each overlap of the ten rules have the same normalization. -/
theorem groupoidRules_overlaps_join : ∀ cp ∈ superposeRules groupoidRules,
    normalizeTerm groupoidRules cp.left = normalizeTerm groupoidRules cp.right := by
  decide +kernel

/-- For the first eight rules alone this fails. -/
theorem eight_rules_overlaps_not_join : ¬ ∀ cp ∈ superposeRules (groupoidRules.take 8),
    normalizeTerm (groupoidRules.take 8) cp.left =
      normalizeTerm (groupoidRules.take 8) cp.right := by
  decide +kernel

/-- The rules assigned to the 77 constructors are oriented. -/
theorem StepToKBRule_oriented (r : StepRule) : (StepToKBRule r).oriented := by
  cases r <;> decide

/-- `refl · x` is not greater than `symm t`, for any `t`.  An order that counts only the root
and its arguments would orient this pair, however large `t` is. -/
theorem not_oriented_symm (t : KBTerm) :
    ¬ KBRule.oriented ⟨KBEncoding.encode_trans KBEncoding.encode_refl (.var 0),
        KBEncoding.encode_symm t⟩ := by
  have refl : ∀ n, KBTerm.greaterAux n KBEncoding.encode_refl (KBEncoding.encode_symm t) = false
    | 0 => rfl
    | _ + 1 => by
        simp [KBTerm.greaterAux, KBTerm.lexGreater, KBEncoding.op_refl, KBEncoding.op_symm,
          KBTerm.level]
  have var : ∀ n, KBTerm.greaterAux n (.var 0) (KBEncoding.encode_symm t) = false
    | 0 => rfl
    | _ + 1 => rfl
  have key : ∀ n, KBTerm.greaterAux n (KBEncoding.encode_trans KBEncoding.encode_refl (.var 0))
      (KBEncoding.encode_symm t) = false
    | 0 => rfl
    | n + 1 => by
        have h₁ : KBTerm.greaterAux n (.app 0 []) (.app 1 [t]) = false := refl n
        have h₂ : KBTerm.greaterAux n (.var 0) (.app 1 [t]) = false := var n
        simp [KBTerm.greaterAux, h₁, h₂, KBEncoding.op_refl, KBEncoding.op_symm,
          KBEncoding.op_trans, KBTerm.level]
  intro h
  exact absurd (h.symm.trans (key _)) (by decide)

/-! ## Termination of oriented rules via GroupoidTRS weight -/

/-- Lexicographic ordering on pairs. -/
noncomputable def NatLex : Nat × Nat → Nat × Nat → Prop :=
  fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

private theorem natLex_acc : ∀ w l : Nat, Acc NatLex (w, l) := by
  intro w
  induction w using Nat.strongRecOn with
  | _ w ihw =>
    intro l
    induction l using Nat.strongRecOn with
    | _ l ihl =>
      constructor
      intro ⟨w', l'⟩ h
      rcases h with hw | ⟨heq, hl⟩
      · exact ihw w' hw l'
      · subst heq; exact ihl l' hl

private theorem natLex_wf : WellFounded NatLex :=
  ⟨fun ⟨w, l⟩ => natLex_acc w l⟩

/-- Weight-based termination check for a KB rule. -/
noncomputable def KBRule.measureOriented (r : KBRule) : Prop :=
  NatLex
    (Expr.weight (KBEncoding.decodeExpr r.rhs), Expr.leftWeight (KBEncoding.decodeExpr r.rhs))
    (Expr.weight (KBEncoding.decodeExpr r.lhs), Expr.leftWeight (KBEncoding.decodeExpr r.lhs))

theorem shape_measure_decrease (s : RuleShape) :
    NatLex
      (Expr.weight (shapeExprPair s).2, Expr.leftWeight (shapeExprPair s).2)
      (Expr.weight (shapeExprPair s).1, Expr.leftWeight (shapeExprPair s).1) := by
  cases s <;> simp [NatLex, shapeExprPair, Expr.weight, Expr.leftWeight, Expr.size] <;> omega

theorem StepToKBRule_measureOriented (r : StepRule) :
    (StepToKBRule r).measureOriented := by
  unfold KBRule.measureOriented StepToKBRule
  simp [stepRuleExprPair, KBEncoding.decode_encodeExpr]
  exact shape_measure_decrease (stepRuleShape r)

/-- The relation with one closed instance for each rule shape: `p` is the left side
and `q` the right side of `shapeExprPair`.

It is not closed under substitution or context, and all rules outside the
groupoid fragment share one placeholder instance.  So its well-foundedness says
nothing about the 77 rules as a whole.  For the groupoid fragment, termination
under substitution and context is `GroupoidTRS.Expr.termination` and
`GroupoidConfluence.cstep_termination`.  On raw `Path`s, `Step` does not
terminate: see `QuotientPathInduction.step_not_wellFounded`. -/
noncomputable def StepShapeRel (q p : Expr) : Prop :=
  ∃ r : StepRule, p = (stepRuleExprPair r).1 ∧ q = (stepRuleExprPair r).2

theorem stepShapeRel_measure_decrease {p q : Expr} (h : StepShapeRel q p) :
    NatLex (Expr.weight q, Expr.leftWeight q) (Expr.weight p, Expr.leftWeight p) := by
  rcases h with ⟨r, rfl, rfl⟩
  exact shape_measure_decrease (stepRuleShape r)

/-- The shape instances `StepShapeRel` form a well-founded relation. -/
theorem stepShapeRel_wellFounded : WellFounded StepShapeRel :=
  Subrelation.wf
    (fun h => stepShapeRel_measure_decrease h)
    (InvImage.wf (fun e => (Expr.weight e, Expr.leftWeight e)) natLex_wf)

/-! ## Bridge to the Expr/CStep completed system -/

/-- Each rule shape maps to a concrete CStep reduction chain. -/
noncomputable def shapeToCRTC (s : RuleShape) :
    CRTC (KBEncoding.exprToExpr (shapeExprPair s).1)
         (KBEncoding.exprToExpr (shapeExprPair s).2) := by
  cases s with
  | symmRefl => exact CRTC.single .symm_refl
  | symmSymm => exact CRTC.single (.symm_symm (.atom 0))
  | transReflLeft => exact CRTC.single (.trans_refl_left (.atom 0))
  | transReflRight => exact CRTC.single (.trans_refl_right (.atom 0))
  | transSymm => exact CRTC.single (.trans_symm (.atom 0))
  | symmTrans => exact CRTC.single (.symm_trans (.atom 0))
  | symmTransCongr => exact CRTC.single (.symm_trans_congr (.atom 0) (.atom 1))
  | transAssoc => exact CRTC.single (.trans_assoc (.atom 0) (.atom 1) (.atom 2))
  | cancelLeft => exact CRTC.single (.trans_cancel_left (.atom 0) (.atom 1))
  | cancelRight => exact CRTC.single (.trans_cancel_right (.atom 0) (.atom 1))
  | identity => exact CRTC.single (.trans_refl_left (.atom 0))

theorem stepRuleToCRTC (r : StepRule) :
    CRTC (KBEncoding.exprToExpr (stepRuleExprPair r).1)
         (KBEncoding.exprToExpr (stepRuleExprPair r).2) := by
  simp [stepRuleExprPair]
  exact shapeToCRTC (stepRuleShape r)

/-! ## A list of rules with its overlaps

`RulesWithOverlaps` records a finite rule list and the branchings computed from it.
Squier's finite derivation type asks for a finite set of 3-cells that generates all
relations between derivations.  That notion, for the completed groupoid rules, is
`Polygraph.CriticalPairBasis.HasFiniteDerivationType`. -/

/-- A list of rules with a list that contains their computed overlaps.  `coherence` is a law
of `refl` that holds for any list. -/
structure RulesWithOverlaps where
  generators : List KBRule
  criticalBranchings : List CPair
  covers : ∀ cp, cp ∈ superposeRules generators → cp ∈ criticalBranchings
  coherence : RwEq
    (Path.trans (Path.trans (Path.refl generators) (Path.refl generators))
      (Path.refl generators))
    (Path.trans (Path.refl generators)
      (Path.trans (Path.refl generators) (Path.refl generators)))

/-- The rules of the 77 shapes with all their computed overlaps. -/
noncomputable def rulesWithOverlaps : RulesWithOverlaps where
  generators := orientedStepRules
  criticalBranchings := superposeRules orientedStepRules
  covers := fun _cp hcp => hcp
  coherence :=
    rweq_tt (Path.refl orientedStepRules)
      (Path.refl orientedStepRules)
      (Path.refl orientedStepRules)

/-- The computed overlaps of `rulesWithOverlaps` are in its list, by definition. -/
theorem rulesWithOverlaps_covers :
    ∀ cp, cp ∈ superposeRules rulesWithOverlaps.generators →
      cp ∈ rulesWithOverlaps.criticalBranchings :=
  rulesWithOverlaps.covers

/-- We cannot have both `StepShapeRel q p` and `StepShapeRel p q`, because every
    shape instance strictly decreases the lexicographic measure
    `(weight, leftWeight)`. -/
theorem stepShapeRel_no_bidirectional {p q : Expr} :
    ¬(StepShapeRel q p ∧ StepShapeRel p q) := by
  intro ⟨s₁, s₂⟩
  have h₁ := stepShapeRel_measure_decrease s₁
  have h₂ := stepShapeRel_measure_decrease s₂
  -- Both h₁ and h₂ assert lexicographic decrease, which is contradictory
  rcases h₁ with hlt₁ | ⟨heq₁, hlt₁'⟩
  · rcases h₂ with hlt₂ | ⟨heq₂, hlt₂'⟩
    · exact Nat.lt_asymm hlt₁ hlt₂
    · exact Nat.ne_of_lt hlt₁ heq₂.symm
  · rcases h₂ with hlt₂ | ⟨heq₂, hlt₂'⟩
    · exact Nat.ne_of_lt hlt₂ heq₁.symm
    · exact Nat.lt_asymm hlt₁' hlt₂'

/-! ## Former names

There are 77 rules, not 78, and the relation covers rule shapes only. -/

@[deprecated orientedStepRules (since := "2026-12-22")]
alias orientedStepRules78 := orientedStepRules
@[deprecated StepShapeRel (since := "2026-12-22")]
alias Step78Rel := StepShapeRel
@[deprecated stepShapeRel_measure_decrease (since := "2026-12-22")]
alias step78_measure_decrease := stepShapeRel_measure_decrease
@[deprecated stepShapeRel_wellFounded (since := "2026-12-22")]
alias orient_all_78_terminating := stepShapeRel_wellFounded
@[deprecated stepShapeRel_no_bidirectional (since := "2026-12-22")]
alias step78_no_bidirectional := stepShapeRel_no_bidirectional
@[deprecated RulesWithOverlaps (since := "2026-12-23"), reducible]
alias FiniteDerivationType := RulesWithOverlaps
@[deprecated rulesWithOverlaps (since := "2026-12-23"), reducible]
alias squierWitness := rulesWithOverlaps
@[deprecated rulesWithOverlaps_covers (since := "2026-12-23")]
alias completion_has_finite_derivation_type := rulesWithOverlaps_covers

end Rewriting
end ComputationalPaths
