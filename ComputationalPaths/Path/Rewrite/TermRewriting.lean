/-
# First-Order Term Rewriting

First-order term rewriting systems over terms built from variables, constants and
binary application (a binary language avoids nested inductive types).

## Main results

- substitutions and their composition (`applySubst_comp`)
- one-step and multi-step rewriting, joinability, confluence and local confluence
- Newman's lemma (`newman`) and uniqueness of normal forms (`unique_nf`)
- a decreasing measure that is monotone in both arguments of `app` proves termination
  (`RuleMeasure.isTerminating`); a rule `l → r` where `r` is an instance of `l` prevents it
  (`not_isTerminating_of_rhs_instance`)
- substitution applied to computational paths between terms (`substPath`)
- conversion, and convertible substitutions giving convertible instances
  (`TConv.applySubst_congr`)

Overlaps of two rules are not computed here: `superposeTwo` in `KnuthBendix.lean`
finds them by unification.

## References

- Baader & Nipkow, "Term Rewriting and All That" (1998)
-/

import ComputationalPaths.Path.Basic

namespace ComputationalPaths.Path.Rewrite.TermRewriting

universe u

/-! ## First-Order Terms (Binary)

We use a simplified term language: constants, variables, and binary application.
This avoids nested inductive issues while retaining the essential structure. -/

/-- First-order terms: variables, constants, and binary application. -/
inductive Term where
  | var (n : Nat) : Term
  | const (c : Nat) : Term
  | app (f : Term) (x : Term) : Term
  deriving DecidableEq, Repr

namespace Term

/-- Size of a term. -/
@[simp] noncomputable def size : Term → Nat
  | .var _ => 1
  | .const _ => 1
  | .app f x => f.size + x.size + 1

theorem size_pos (t : Term) : 0 < t.size := by
  cases t <;> simp <;> omega

/-- Depth of a term. -/
@[simp] noncomputable def depth : Term → Nat
  | .var _ => 0
  | .const _ => 0
  | .app f x => max f.depth x.depth + 1

/-- Count variable occurrences. -/
@[simp] noncomputable def varCount : Term → Nat
  | .var _ => 1
  | .const _ => 0
  | .app f x => f.varCount + x.varCount

/-- Check if a variable occurs in a term. -/
@[simp] noncomputable def hasVar (n : Nat) : Term → Bool
  | .var m => n == m
  | .const _ => false
  | .app f x => f.hasVar n || x.hasVar n

/-- A term is ground if it has no variables. -/
@[simp] noncomputable def isGround : Term → Bool
  | .var _ => false
  | .const _ => true
  | .app f x => f.isGround && x.isGround

end Term

/-! ## Substitutions -/

/-- A substitution maps variables to terms. -/
noncomputable def Subst := Nat → Term

/-- The identity substitution. -/
noncomputable def Subst.id : Subst := Term.var

/-- Apply a substitution to a term. -/
@[simp] noncomputable def applySubst (σ : Subst) : Term → Term
  | .var n => σ n
  | .const c => .const c
  | .app f x => .app (applySubst σ f) (applySubst σ x)

/-- Identity substitution is the identity function. -/
@[simp] theorem applySubst_id (t : Term) : applySubst Subst.id t = t := by
  induction t with
  | var n => simp [Subst.id]
  | const c => simp
  | app f x ihf ihx => simp [ihf, ihx]

/-- Composition of substitutions. -/
noncomputable def Subst.comp (σ τ : Subst) : Subst :=
  fun n => applySubst σ (τ n)

/-- Applying composed substitutions = applying sequentially. -/
theorem applySubst_comp (σ τ : Subst) (t : Term) :
    applySubst (Subst.comp σ τ) t = applySubst σ (applySubst τ t) := by
  induction t with
  | var n => simp [Subst.comp]
  | const c => simp
  | app f x ihf ihx => simp [ihf, ihx]

/-- Identity is left identity for composition. -/
theorem Subst.comp_id_left (σ : Subst) (n : Nat) :
    Subst.comp Subst.id σ n = σ n := by
  simp [Subst.comp]

/-- Identity is right identity for composition. -/
theorem Subst.comp_id_right (σ : Subst) (n : Nat) :
    Subst.comp σ Subst.id n = σ n := by
  simp [Subst.comp, Subst.id]

/-- Composition is associative. -/
theorem Subst.comp_assoc (σ τ ρ : Subst) (n : Nat) :
    Subst.comp (Subst.comp σ τ) ρ n = Subst.comp σ (Subst.comp τ ρ) n := by
  simp [Subst.comp, applySubst_comp]

/-! ## Rewrite Rules and Rewriting -/

/-- A rewrite rule. -/
structure TRule where
  lhs : Term
  rhs : Term

/-- One-step rewriting: apply a rule with a matching substitution. -/
inductive TStep (rules : List TRule) : Term → Term → Type where
  | root (r : TRule) (σ : Subst) :
      r ∈ rules →
      TStep rules (applySubst σ r.lhs) (applySubst σ r.rhs)
  | appL {f f' x : Term} :
      TStep rules f f' → TStep rules (.app f x) (.app f' x)
  | appR {f x x' : Term} :
      TStep rules x x' → TStep rules (.app f x) (.app f x')

/-- Multi-step rewriting. -/
inductive TRtc (rules : List TRule) : Term → Term → Prop where
  | refl (t : Term) : TRtc rules t t
  | head {a b c : Term} : TStep rules a b → TRtc rules b c → TRtc rules a c

namespace TRtc

variable {rules : List TRule}

theorem single {a b : Term} (h : TStep rules a b) : TRtc rules a b :=
  .head h (.refl b)

theorem trans {a b c : Term} (h₁ : TRtc rules a b) (h₂ : TRtc rules b c) :
    TRtc rules a c := by
  induction h₁ with
  | refl => exact h₂
  | head step _ ih => exact .head step (ih h₂)

/-- AppL congruence for multi-step. -/
theorem appL_congr {f f' : Term} (x : Term) (h : TRtc rules f f') :
    TRtc rules (.app f x) (.app f' x) := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.appL step) ih

/-- AppR congruence for multi-step. -/
theorem appR_congr (f : Term) {x x' : Term} (h : TRtc rules x x') :
    TRtc rules (.app f x) (.app f x') := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .head (.appR step) ih

end TRtc

/-! ## Confluence -/

/-- Two terms are joinable when both rewrite to a common term. -/
def Joinable (rules : List TRule) (s t : Term) : Prop :=
  ∃ u, TRtc rules s u ∧ TRtc rules t u

/-- Confluence. -/
noncomputable def IsConfluent (rules : List TRule) : Prop :=
  ∀ a b c, TRtc rules a b → TRtc rules a c → Joinable rules b c

/-- Local confluence (weak Church-Rosser). -/
noncomputable def IsLocallyConfluent (rules : List TRule) : Prop :=
  ∀ a b c, Nonempty (TStep rules a b) → Nonempty (TStep rules a c) → Joinable rules b c

/-- Confluence implies local confluence. -/
theorem confluent_implies_lc {rules : List TRule}
    (hc : IsConfluent rules) : IsLocallyConfluent rules := by
  intro a b c h₁ h₂
  rcases h₁ with ⟨h₁⟩
  rcases h₂ with ⟨h₂⟩
  exact hc a b c (.single h₁) (.single h₂)

/-! ## Normal Forms -/

/-- A term is in normal form. -/
noncomputable def IsNF (rules : List TRule) (t : Term) : Prop :=
  ∀ t', ¬ Nonempty (TStep rules t t')

/-- Normal forms are unique in confluent systems. -/
theorem unique_nf {rules : List TRule} (hc : IsConfluent rules)
    {a nf₁ nf₂ : Term}
    (h₁ : TRtc rules a nf₁) (hnf₁ : IsNF rules nf₁)
    (h₂ : TRtc rules a nf₂) (hnf₂ : IsNF rules nf₂) :
    nf₁ = nf₂ := by
  obtain ⟨d, hd₁, hd₂⟩ := hc a nf₁ nf₂ h₁ h₂
  cases hd₁ with
  | refl => cases hd₂ with
    | refl => rfl
    | head step _ => exact absurd ⟨step⟩ (hnf₂ _)
  | head step _ => exact absurd ⟨step⟩ (hnf₁ _)

/-- Variables are normal forms if no rule has a variable as a matched LHS instance. -/
theorem var_nf {rules : List TRule} (n : Nat)
    (h : ∀ r ∈ rules, ∀ σ, applySubst σ r.lhs ≠ .var n) :
    IsNF rules (.var n) := by
  intro t' ht
  rcases ht with ⟨ht⟩
  have : ∃ s, .var n = s ∧ Nonempty (TStep rules s t') := ⟨_, rfl, ⟨ht⟩⟩
  obtain ⟨s, hs, hstep⟩ := this
  rcases hstep with ⟨hstep⟩
  induction hstep with
  | root r σ hmem => exact h r hmem σ hs.symm
  | appL _ _ => cases hs
  | appR _ _ => cases hs

/-- Constants are normal forms if no rule matches. -/
theorem const_nf {rules : List TRule} (c : Nat)
    (h : ∀ r ∈ rules, ∀ σ, applySubst σ r.lhs ≠ .const c) :
    IsNF rules (.const c) := by
  intro t' ht
  rcases ht with ⟨ht⟩
  have : ∃ s, .const c = s ∧ Nonempty (TStep rules s t') := ⟨_, rfl, ⟨ht⟩⟩
  obtain ⟨s, hs, hstep⟩ := this
  rcases hstep with ⟨hstep⟩
  induction hstep with
  | root r σ hmem => exact h r hmem σ hs.symm
  | appL _ _ => cases hs
  | appR _ _ => cases hs

/-! ## Termination -/

/-- Terminating (strongly normalizing). -/
noncomputable def IsTerminating (rules : List TRule) : Prop :=
  WellFounded (fun a b => Nonempty (TStep rules b a))

/-- Newman's Lemma: WF + WCR → CR. -/
theorem newman {rules : List TRule}
    (hwf : IsTerminating rules)
    (hlc : IsLocallyConfluent rules) :
    IsConfluent rules := by
  intro a
  induction a using hwf.induction with
  | _ a ih =>
    intro b c hab hac
    cases hab with
    | refl => exact ⟨c, hac, .refl c⟩
    | head step_ab rest_ab =>
      cases hac with
      | refl => exact ⟨b, .refl b, .head step_ab rest_ab⟩
      | head step_ac rest_ac =>
        -- a →₁ ab_tgt, a →₁ ac_tgt
        -- Local confluence gives d₁ with ab_tgt →* d₁, ac_tgt →* d₁
        obtain ⟨d₁, hbd₁, hcd₁⟩ := hlc a _ _ ⟨step_ab⟩ ⟨step_ac⟩
        -- IH at ab_tgt: join (rest_ab target = b) and d₁
        have ihab := ih _ ⟨step_ab⟩
        obtain ⟨d₂, hbd₂, hd₁d₂⟩ := ihab b d₁ rest_ab hbd₁
        -- IH at ac_tgt: join d₁ and (rest_ac target = c)
        have ihac := ih _ ⟨step_ac⟩
        obtain ⟨d₃, hd₁d₃, hcd₃⟩ := ihac d₁ c hcd₁ rest_ac
        -- Now d₁ →* d₂ and d₁ →* d₃, join them using IH at ab_tgt
        -- ab_tgt →* d₁ →* d₂ and ab_tgt →* d₁ →* d₃
        obtain ⟨d₄, hd₂d₄, hd₃d₄⟩ := ihab d₂ d₃ (hbd₁.trans hd₁d₂) (hbd₁.trans hd₁d₃)
        exact ⟨d₄, hbd₂.trans hd₂d₄, hcd₃.trans hd₃d₄⟩

/-- A terminating system has no infinite reduction. -/
theorem IsTerminating.no_infinite_reduction {rules : List TRule} (h : IsTerminating rules) :
    ¬ ∃ t : Nat → Term, ∀ n, Nonempty (TStep rules (t n) (t (n + 1))) := by
  rintro ⟨t, ht⟩
  have key : ∀ a n, t n ≠ a := by
    intro a
    induction a using h.induction with
    | _ a ih =>
      intro n hn
      exact ih (t (n + 1)) (hn ▸ ht n) (n + 1) rfl
  exact key (t 0) 0 rfl

/-! ### Termination by a measure -/

/-- A measure for a list of rules: every instance of every rule makes it smaller.  This is about
reductions at the root; for reductions inside a term see `RuleMeasure.IsMonotone`. -/
structure RuleMeasure (rules : List TRule) where
  /-- The measure of a term. -/
  value : Term → Nat
  /-- Every instance of a rule decreases it. -/
  decreasing : ∀ r ∈ rules, ∀ σ : Subst,
    value (applySubst σ r.rhs) < value (applySubst σ r.lhs)

/-- A smaller argument of `app` gives a smaller term. -/
structure RuleMeasure.IsMonotone {rules : List TRule} (m : RuleMeasure rules) : Prop where
  appL : ∀ {f f' : Term} (x : Term), m.value f' < m.value f →
    m.value (.app f' x) < m.value (.app f x)
  appR : ∀ (f : Term) {x x' : Term}, m.value x' < m.value x →
    m.value (.app f x') < m.value (.app f x)

/-- With a measure there is no infinite sequence of reductions at the root, where each reduction
may use its own rule and substitution. -/
theorem RuleMeasure.no_infinite_root_reduction {rules : List TRule} (m : RuleMeasure rules) :
    ¬ ∃ t : Nat → Term, ∀ n, ∃ r ∈ rules, ∃ σ : Subst,
      t n = applySubst σ r.lhs ∧ t (n + 1) = applySubst σ r.rhs := by
  rintro ⟨t, ht⟩
  have bound : ∀ n, m.value (t n) + n ≤ m.value (t 0) := by
    intro n
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      obtain ⟨r, hr, σ, h₁, h₂⟩ := ht n
      have h := m.decreasing r hr σ
      rw [← h₁, ← h₂] at h
      omega
  have := bound (m.value (t 0) + 1)
  omega

/-- Every reduction, at any position, decreases a monotone measure. -/
theorem RuleMeasure.value_lt_of_step {rules : List TRule} (m : RuleMeasure rules)
    (hm : m.IsMonotone) {s t : Term} (h : TStep rules s t) : m.value t < m.value s := by
  induction h with
  | root r σ hr => exact m.decreasing r hr σ
  | appL _ ih => exact hm.appL _ ih
  | appR _ ih => exact hm.appR _ ih

/-- A system with a monotone measure is terminating. -/
theorem RuleMeasure.isTerminating {rules : List TRule} (m : RuleMeasure rules)
    (hm : m.IsMonotone) : IsTerminating rules :=
  Subrelation.wf (fun ⟨h⟩ => m.value_lt_of_step hm h) (InvImage.wf m.value Nat.lt_wfRel.wf)

/-- A rule whose right side is an instance of its left side can be applied forever at the root. -/
theorem infinite_root_reduction_of_rhs_instance {rules : List TRule} {r : TRule}
    (hr : r ∈ rules) (τ : Subst) (h : r.rhs = applySubst τ r.lhs) :
    ∃ t : Nat → Term, ∀ n, ∃ r ∈ rules, ∃ σ : Subst,
      t n = applySubst σ r.lhs ∧ t (n + 1) = applySubst σ r.rhs := by
  let σ : Nat → Subst := fun n => Nat.rec Subst.id (fun _ ρ => Subst.comp ρ τ) n
  exact ⟨fun n => applySubst (σ n) r.lhs, fun n => ⟨r, hr, σ n, rfl, by
    rw [h, ← applySubst_comp]⟩⟩

/-- A system with a rule whose right side is an instance of its left side has no measure. -/
theorem RuleMeasure.isEmpty_of_rhs_instance {rules : List TRule} {r : TRule}
    (hr : r ∈ rules) (τ : Subst) (h : r.rhs = applySubst τ r.lhs) :
    ¬ Nonempty (RuleMeasure rules) := fun ⟨m⟩ =>
  m.no_infinite_root_reduction (infinite_root_reduction_of_rhs_instance hr τ h)

/-- Such a system is not terminating. -/
theorem not_isTerminating_of_rhs_instance {rules : List TRule} {r : TRule}
    (hr : r ∈ rules) (τ : Subst) (h : r.rhs = applySubst τ r.lhs) :
    ¬ IsTerminating rules := by
  intro hw
  obtain ⟨t, ht⟩ := infinite_root_reduction_of_rhs_instance hr τ h
  refine hw.no_infinite_reduction ⟨t, fun n => ?_⟩
  obtain ⟨r, hr, σ, h₁, h₂⟩ := ht n
  rw [h₁, h₂]
  exact ⟨.root r σ hr⟩

/-- A rule `t → t` prevents termination, and there is no measure for it. -/
theorem not_isTerminating_of_reflexive_rule {rules : List TRule} {r : TRule}
    (hr : r ∈ rules) (h : r.lhs = r.rhs) :
    ¬ IsTerminating rules ∧ ¬ Nonempty (RuleMeasure rules) :=
  have h' : r.rhs = applySubst Subst.id r.lhs := by rw [applySubst_id, h]
  ⟨not_isTerminating_of_rhs_instance hr _ h', RuleMeasure.isEmpty_of_rhs_instance hr _ h'⟩

/-- The rule `f x → f (f x)`, with the constant `c` for `f`. -/
def growingRule (c : Nat) : TRule :=
  ⟨.app (.const c) (.var 0), .app (.const c) (.app (.const c) (.var 0))⟩

/-- The rule `f x → f (f x)` prevents termination, and there is no measure for it.  Its two sides
are different terms, so a function that is larger on the left side alone does exist: the condition
on a measure has to be about all instances. -/
theorem not_isTerminating_of_growing_rule {rules : List TRule} {c : Nat}
    (hr : growingRule c ∈ rules) :
    ¬ IsTerminating rules ∧ ¬ Nonempty (RuleMeasure rules) :=
  have h : (growingRule c).rhs =
      applySubst (fun _ => .app (.const c) (.var 0)) (growingRule c).lhs := rfl
  ⟨not_isTerminating_of_rhs_instance hr _ h, RuleMeasure.isEmpty_of_rhs_instance hr _ h⟩

/-- The rule `k x y → x` of combinatory logic, with the constant 0 for `k`. -/
def projectionRule : TRule :=
  ⟨.app (.app (.const 0) (.var 0)) (.var 1), .var 0⟩

/-- The system with the rule `k x y → x` is terminating: the size is a monotone measure. -/
theorem projectionRule_isTerminating : IsTerminating [projectionRule] :=
  RuleMeasure.isTerminating
    { value := Term.size
      decreasing := by
        intro r hr σ
        obtain rfl := List.mem_singleton.mp hr
        simp only [projectionRule, applySubst, Term.size]
        omega }
    { appL := fun x h => by simp only [Term.size] at h ⊢; omega
      appR := fun f _ _ h => by simp only [Term.size] at h ⊢; omega }

/-- Monotonicity can't be dropped from `RuleMeasure.isTerminating`: the rule `a → f a` has a
measure, which is 1 at `a` and 0 elsewhere, but `a → f a → f (f a) → ⋯` never ends. -/
theorem measure_without_monotonicity :
    ∃ rules, Nonempty (RuleMeasure rules) ∧ ¬ IsTerminating rules := by
  refine ⟨[⟨.const 0, .app (.const 1) (.const 0)⟩],
    ⟨{ value := fun t => if t = .const 0 then 1 else 0, decreasing := ?_ }⟩, fun h => ?_⟩
  · intro r hr σ
    obtain rfl := List.mem_singleton.mp hr
    simp
  · let t : Nat → Term := fun n => Nat.rec (.const 0) (fun _ s => .app (.const 1) s) n
    refine h.no_infinite_reduction ⟨t, fun n => ?_⟩
    induction n with
    | zero => exact ⟨.root ⟨.const 0, .app (.const 1) (.const 0)⟩ Subst.id
        (List.mem_singleton.mpr rfl)⟩
    | succ n ih => exact ih.elim fun s => ⟨.appR s⟩

/-! ## Substitution as Path Transport -/

/-- Substitution maps paths to paths via congrArg. -/
noncomputable def substPath (σ : Subst) {s t : Term}
    (p : ComputationalPaths.Path s t) :
    ComputationalPaths.Path (applySubst σ s) (applySubst σ t) :=
  ComputationalPaths.Path.congrArg (applySubst σ) p

/-- substPath preserves reflexivity. -/
@[simp] theorem substPath_refl (σ : Subst) (t : Term) :
    substPath σ (ComputationalPaths.Path.refl t) =
      ComputationalPaths.Path.refl (applySubst σ t) := by
  simp [substPath]

/-- substPath preserves transitivity. -/
@[simp] theorem substPath_trans (σ : Subst) {s t u : Term}
    (p : ComputationalPaths.Path s t) (q : ComputationalPaths.Path t u) :
    substPath σ (ComputationalPaths.Path.trans p q) =
      ComputationalPaths.Path.trans (substPath σ p) (substPath σ q) := by
  simp [substPath]

/-- substPath preserves symmetry. -/
@[simp] theorem substPath_symm (σ : Subst) {s t : Term}
    (p : ComputationalPaths.Path s t) :
    substPath σ (ComputationalPaths.Path.symm p) =
      ComputationalPaths.Path.symm (substPath σ p) := by
  simp [substPath]

/-- Identity substitution yields same toEq (up to congrArg). -/
theorem substPath_id_toEq {s t : Term}
    (p : ComputationalPaths.Path s t) :
    (substPath Subst.id p).toEq =
      _root_.congrArg (applySubst Subst.id) p.toEq := by
  simp

/-! ## Conversion -/

/-- Conversion: symmetric closure of rewriting. -/
inductive TConv (rules : List TRule) : Term → Term → Prop where
  | refl (t : Term) : TConv rules t t
  | fwd : TStep rules s t → TConv rules s t
  | bwd : TStep rules t s → TConv rules s t
  | trans : TConv rules a b → TConv rules b c → TConv rules a c

theorem TConv.symm {rules : List TRule} {s t : Term}
    (h : TConv rules s t) : TConv rules t s := by
  induction h with
  | refl => exact .refl _
  | fwd h => exact .bwd h
  | bwd h => exact .fwd h
  | trans _ _ ih1 ih2 => exact .trans ih2 ih1

theorem TRtc.toConv {rules : List TRule} {s t : Term}
    (h : TRtc rules s t) : TConv rules s t := by
  induction h with
  | refl => exact .refl _
  | head step _ ih => exact .trans (.fwd step) ih

theorem TConv.appL {rules : List TRule} {f f' : Term} (x : Term) (h : TConv rules f f') :
    TConv rules (.app f x) (.app f' x) := by
  induction h with
  | refl => exact .refl _
  | fwd h => exact .fwd (.appL h)
  | bwd h => exact .bwd (.appL h)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem TConv.appR {rules : List TRule} (f : Term) {x x' : Term} (h : TConv rules x x') :
    TConv rules (.app f x) (.app f x') := by
  induction h with
  | refl => exact .refl _
  | fwd h => exact .fwd (.appR h)
  | bwd h => exact .bwd (.appR h)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Substitutions that are convertible at every variable give convertible instances. -/
theorem TConv.applySubst_congr {rules : List TRule} {σ τ : Subst}
    (h : ∀ n, TConv rules (σ n) (τ n)) (t : Term) :
    TConv rules (applySubst σ t) (applySubst τ t) := by
  induction t with
  | var n => exact h n
  | const _ => exact .refl _
  | app f x ihf ihx => exact .trans (.appL _ ihf) (.appR _ ihx)

/-! ## Empty System -/

theorem no_step_empty {a b : Term} : ¬ Nonempty (TStep ([] : List TRule) a b) := by
  intro h
  rcases h with ⟨h⟩
  induction h with
  | root r _ hmem => simp at hmem
  | appL _ ih => exact ih
  | appR _ ih => exact ih

theorem empty_confluent : IsConfluent ([] : List TRule) := by
  intro a b c hab hac
  cases hab with
  | refl => exact ⟨c, hac, .refl c⟩
  | head step _ => exact absurd ⟨step⟩ no_step_empty

/-- In the empty system, conversion is equality. -/
theorem conv_empty_eq {a b : Term} (h : TConv ([] : List TRule) a b) :
    a = b := by
  induction h with
  | refl => rfl
  | fwd h => exact absurd ⟨h⟩ no_step_empty
  | bwd h => exact absurd ⟨h⟩ no_step_empty
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## Ground Terms -/

/-- Substitution on ground terms is identity. -/
theorem applySubst_ground (σ : Subst) (t : Term) (hg : t.isGround = true) :
    applySubst σ t = t := by
  induction t with
  | var _ => simp [Term.isGround] at hg
  | const _ => simp
  | app f x ihf ihx =>
    simp [Term.isGround] at hg
    simp [ihf hg.1, ihx hg.2]

/-- Ground terms have zero variable count. -/
theorem ground_varCount_zero (t : Term) (hg : t.isGround = true) :
    t.varCount = 0 := by
  induction t with
  | var _ => simp [Term.isGround] at hg
  | const _ => simp
  | app f x ihf ihx =>
    simp [Term.isGround] at hg
    simp [ihf hg.1, ihx hg.2]

end ComputationalPaths.Path.Rewrite.TermRewriting
