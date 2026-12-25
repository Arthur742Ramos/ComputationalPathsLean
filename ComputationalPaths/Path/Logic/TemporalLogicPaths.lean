/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Temporal Logic

This module has linear temporal operators on infinite traces (next, always, eventually,
until, weak until and release), the CTL quantifiers over the traces of a transition system,
and strong and weak fairness.  The operators take trace propositions, so they can be nested;
`now φ` is the trace proposition of a state predicate `φ`.

## Main results

- `not_always_iff_eventually_not`: `¬□Φ ↔ ◇¬Φ`
- `eventually_idempotent`, `always_idempotent`: `◇◇Φ ↔ ◇Φ` and `□□Φ ↔ □Φ`
- `until_expand`: `Φ U Ψ ↔ Ψ ∨ (Φ ∧ X(Φ U Ψ))`
- `not_ag_iff_ef_not`: `¬AG φ ↔ EF ¬φ`
- `strong_implies_weak_fairness`
- `traceSuffix_suffix`, `validTrace_suffix`: suffixes of traces

## References

- Baier & Katoen, "Principles of Model Checking"
- Pnueli, "The Temporal Logic of Programs"
-/

namespace ComputationalPaths
namespace Path
namespace Logic
namespace TemporalLogicPaths

universe u

open ComputationalPaths.Path

/-! ## Transition Systems -/

/-- A transition system: states with a next-state relation. -/
structure TransSystem (S : Type u) where
  next : S → S → Prop
  init : S → Prop

/-- A trace: an infinite sequence of states. -/
noncomputable def Trace (S : Type u) := Nat → S

/-- A trace is valid if each consecutive pair is a transition. -/
noncomputable def validTrace {S : Type u} (T : TransSystem S) (σ : Trace S) : Prop :=
  ∀ i : Nat, T.next (σ i) (σ (i + 1))

/-- A trace starts from an initial state. -/
noncomputable def initTrace {S : Type u} (T : TransSystem S) (σ : Trace S) : Prop :=
  T.init (σ 0)

/-! ## LTL Operators -/

/-- State proposition: a predicate on states. -/
abbrev StateProp (S : Type u) := S → Prop

/-- Trace proposition: a predicate on traces from a given position. -/
abbrev TraceProp (S : Type u) := Trace S → Nat → Prop

/-- The state predicate `φ` holds at the current position. -/
def now {S : Type u} (φ : StateProp S) : TraceProp S :=
  fun σ i => φ (σ i)

/-- Next operator: XΦ holds at position i iff Φ holds at i+1. -/
noncomputable def nextOp {S : Type u} (Φ : TraceProp S) : TraceProp S :=
  fun σ i => Φ σ (i + 1)

/-- Always operator: □Φ (GΦ) holds at i iff Φ holds at all j ≥ i. -/
noncomputable def alwaysOp {S : Type u} (Φ : TraceProp S) : TraceProp S :=
  fun σ i => ∀ j : Nat, i ≤ j → Φ σ j

/-- Eventually operator: ◇Φ (FΦ) holds at i iff Φ holds at some j ≥ i. -/
noncomputable def eventuallyOp {S : Type u} (Φ : TraceProp S) : TraceProp S :=
  fun σ i => ∃ j : Nat, i ≤ j ∧ Φ σ j

/-- Until operator: Φ U Ψ holds at i iff Ψ eventually holds and Φ holds until then. -/
noncomputable def untilOp {S : Type u} (Φ Ψ : TraceProp S) : TraceProp S :=
  fun σ i => ∃ j : Nat, i ≤ j ∧ Ψ σ j ∧ ∀ k : Nat, i ≤ k → k < j → Φ σ k

/-- Weak until: Φ W Ψ = (Φ U Ψ) ∨ □Φ. -/
noncomputable def weakUntilOp {S : Type u} (Φ Ψ : TraceProp S) : TraceProp S :=
  fun σ i => untilOp Φ Ψ σ i ∨ alwaysOp Φ σ i

/-- Release operator: Φ R Ψ = Ψ W (Φ ∧ Ψ). -/
noncomputable def releaseOp {S : Type u} (Φ Ψ : TraceProp S) : TraceProp S :=
  fun σ i => weakUntilOp Ψ (fun σ j => Φ σ j ∧ Ψ σ j) σ i

/-! ## LTL Theorems -/

/-- Always implies current: □Φ at i implies Φ at i. -/
theorem always_implies_current {S : Type u} (Φ : TraceProp S)
    (σ : Trace S) (i : Nat) (h : alwaysOp Φ σ i) : Φ σ i :=
  h i (Nat.le_refl i)

/-- Always implies next: □Φ implies X□Φ. -/
theorem always_implies_next {S : Type u} (Φ : TraceProp S)
    (σ : Trace S) (i : Nat) (h : alwaysOp Φ σ i) :
    nextOp (alwaysOp Φ) σ i := by
  intro j hj
  exact h j (Nat.le_trans (Nat.le_succ i) hj)

/-- Always distributes over conjunction. -/
theorem always_conj {S : Type u} (Φ Ψ : TraceProp S)
    (σ : Trace S) (i : Nat) :
    alwaysOp (fun σ j => Φ σ j ∧ Ψ σ j) σ i ↔
    (alwaysOp Φ σ i ∧ alwaysOp Ψ σ i) := by
  constructor
  · intro h
    exact ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2⟩
  · intro ⟨h₁, h₂⟩ j hj
    exact ⟨h₁ j hj, h₂ j hj⟩

/-- Eventually-always duality: ¬□Φ ↔ ◇¬Φ. -/
theorem not_always_iff_eventually_not {S : Type u} (Φ : TraceProp S)
    (σ : Trace S) (i : Nat) :
    ¬ alwaysOp Φ σ i ↔ eventuallyOp (fun σ j => ¬ Φ σ j) σ i := by
  classical
  constructor
  · intro h
    by_cases hne : eventuallyOp (fun σ j => ¬ Φ σ j) σ i
    · exact hne
    · exfalso
      apply h
      intro j hj
      have hnn : ¬ ¬ Φ σ j := by
        intro hnΦ
        exact hne ⟨j, hj, hnΦ⟩
      exact Classical.not_not.mp hnn
  · intro ⟨j, hj, hnΦ⟩ hall
    exact hnΦ (hall j hj)

/-- Eventually implies until: ◇Ψ implies ⊤ U Ψ. -/
theorem eventually_implies_until {S : Type u} (Ψ : TraceProp S)
    (σ : Trace S) (i : Nat) (h : eventuallyOp Ψ σ i) :
    untilOp (fun _ _ => True) Ψ σ i := by
  obtain ⟨j, hj, hΨ⟩ := h
  exact ⟨j, hj, hΨ, fun _ _ _ => trivial⟩

/-- Until implies eventually: Φ U Ψ implies ◇Ψ. -/
theorem until_implies_eventually {S : Type u} (Φ Ψ : TraceProp S)
    (σ : Trace S) (i : Nat) (h : untilOp Φ Ψ σ i) :
    eventuallyOp Ψ σ i := by
  obtain ⟨j, hj, hΨ, _⟩ := h
  exact ⟨j, hj, hΨ⟩

/-- The expansion law: Φ U Ψ ↔ Ψ ∨ (Φ ∧ X(Φ U Ψ)). -/
theorem until_expand {S : Type u} (Φ Ψ : TraceProp S) (σ : Trace S) (i : Nat) :
    untilOp Φ Ψ σ i ↔ Ψ σ i ∨ (Φ σ i ∧ nextOp (untilOp Φ Ψ) σ i) := by
  constructor
  · rintro ⟨j, hj, hΨ, hΦ⟩
    by_cases h : j = i
    · subst h
      exact Or.inl hΨ
    · exact Or.inr ⟨hΦ i (Nat.le_refl i) (by omega), j, by omega, hΨ,
        fun k hk hkj => hΦ k (by omega) hkj⟩
  · rintro (hΨ | ⟨hΦi, j, hj, hΨ, hΦ⟩)
    · exact ⟨i, Nat.le_refl i, hΨ, fun k hk hki => absurd hki (by omega)⟩
    · refine ⟨j, by omega, hΨ, fun k hk hkj => ?_⟩
      by_cases h : k = i
      · subst h
        exact hΦi
      · exact hΦ k (by omega) hkj

/-- Always is monotone. -/
theorem always_monotone {S : Type u} (Φ Ψ : TraceProp S)
    (h : ∀ σ i, Φ σ i → Ψ σ i) (σ : Trace S) (i : Nat) :
    alwaysOp Φ σ i → alwaysOp Ψ σ i := by
  intro hall j hj
  exact h _ _ (hall j hj)

/-- Eventually is monotone. -/
theorem eventually_monotone {S : Type u} (Φ Ψ : TraceProp S)
    (h : ∀ σ i, Φ σ i → Ψ σ i) (σ : Trace S) (i : Nat) :
    eventuallyOp Φ σ i → eventuallyOp Ψ σ i := by
  intro ⟨j, hj, hΦ⟩
  exact ⟨j, hj, h _ _ hΦ⟩

/-- ◇◇Φ ↔ ◇Φ. -/
theorem eventually_idempotent {S : Type u} (Φ : TraceProp S)
    (σ : Trace S) (i : Nat) :
    eventuallyOp (eventuallyOp Φ) σ i ↔ eventuallyOp Φ σ i := by
  constructor
  · rintro ⟨j, hij, k, hjk, h⟩
    exact ⟨k, Nat.le_trans hij hjk, h⟩
  · intro h
    exact ⟨i, Nat.le_refl i, h⟩

/-- □□Φ ↔ □Φ. -/
theorem always_idempotent {S : Type u} (Φ : TraceProp S)
    (σ : Trace S) (i : Nat) :
    alwaysOp (alwaysOp Φ) σ i ↔ alwaysOp Φ σ i := by
  constructor
  · intro h j hj
    exact h j hj j (Nat.le_refl j)
  · intro h j hij k hjk
    exact h k (Nat.le_trans hij hjk)

/-! ## CTL Operators -/

/-- CTL universal quantifier: for all traces from a state. -/
noncomputable def ctlForAll {S : Type u} (T : TransSystem S) (ψ : TraceProp S)
    (s : S) : Prop :=
  ∀ σ : Trace S, σ 0 = s → validTrace T σ → ψ σ 0

/-- CTL existential quantifier: exists a trace from a state. -/
noncomputable def ctlExists {S : Type u} (T : TransSystem S) (ψ : TraceProp S)
    (s : S) : Prop :=
  ∃ σ : Trace S, σ 0 = s ∧ validTrace T σ ∧ ψ σ 0

/-- AG: for all paths, always. -/
noncomputable def agOp {S : Type u} (T : TransSystem S) (φ : StateProp S) : StateProp S :=
  ctlForAll T (alwaysOp (now φ))

/-- EF: exists a path, eventually. -/
noncomputable def efOp {S : Type u} (T : TransSystem S) (φ : StateProp S) : StateProp S :=
  ctlExists T (eventuallyOp (now φ))

/-- AG implies current state. -/
theorem ag_implies_current {S : Type u} (T : TransSystem S) (φ : StateProp S)
    (s : S) (σ : Trace S) (hσ0 : σ 0 = s) (hvalid : validTrace T σ)
    (h : agOp T φ s) : φ s := by
  have := h σ hσ0 hvalid
  rw [← hσ0]
  exact this 0 (Nat.le_refl 0)

/-- EF is monotone. -/
theorem ef_monotone {S : Type u} (T : TransSystem S) (φ ψ : StateProp S)
    (h : ∀ s, φ s → ψ s) (s : S) :
    efOp T φ s → efOp T ψ s := by
  intro ⟨σ, hσ0, hvalid, hef⟩
  exact ⟨σ, hσ0, hvalid,
    eventually_monotone (now φ) (now ψ) (fun σ i => h (σ i)) σ 0 hef⟩

/-- The duality of AG and EF: ¬AG φ ↔ EF ¬φ. -/
theorem not_ag_iff_ef_not {S : Type u} (T : TransSystem S) (φ : StateProp S) (s : S) :
    ¬ agOp T φ s ↔ efOp T (fun t => ¬ φ t) s := by
  classical
  constructor
  · intro h
    refine Classical.byContradiction (fun hef => h (fun σ h0 hv => ?_))
    exact Classical.byContradiction (fun ha =>
      hef ⟨σ, h0, hv, (not_always_iff_eventually_not (now φ) σ 0).1 ha⟩)
  · rintro ⟨σ, h0, hv, he⟩ h
    exact (not_always_iff_eventually_not (now φ) σ 0).2 he (h σ h0 hv)

/-! ## Fairness -/

/-- Strong fairness: if φ is enabled infinitely often, it occurs infinitely often. -/
noncomputable def strongFairness {S : Type u} (enabled occurs : StateProp S) (σ : Trace S) : Prop :=
  (∀ i, eventuallyOp (now enabled) σ i) → (∀ i, eventuallyOp (now occurs) σ i)

/-- Weak fairness: if φ is from some point on always enabled, it occurs infinitely often. -/
noncomputable def weakFairness {S : Type u} (enabled occurs : StateProp S) (σ : Trace S) : Prop :=
  (∃ n, alwaysOp (now enabled) σ n) → (∀ i, eventuallyOp (now occurs) σ i)

/-- Strong fairness implies weak fairness. -/
theorem strong_implies_weak_fairness {S : Type u}
    (enabled occurs : StateProp S) (σ : Trace S) :
    strongFairness enabled occurs σ → weakFairness enabled occurs σ := by
  intro hstrong ⟨n, halways⟩
  apply hstrong
  intro i
  exact ⟨max i n, Nat.le_max_left i n, halways (max i n) (Nat.le_max_right i n)⟩

/-! ## Shifts and suffixes -/

/-- What holds always from a position holds always from each later one. -/
theorem always_shift {S : Type u} (Φ : TraceProp S)
    (σ : Trace S) (i j : Nat) (hij : i ≤ j)
    (h : alwaysOp Φ σ i) : alwaysOp Φ σ j := by
  intro k hk
  exact h k (Nat.le_trans hij hk)

/-- The suffix of a trace that starts at position `k`. -/
noncomputable def traceSuffix {S : Type u} (σ : Trace S) (k : Nat) : Trace S :=
  fun i => σ (k + i)

/-- A suffix of a suffix is a suffix, at the sum of the two positions. -/
noncomputable def traceSuffix_suffix {S : Type u} (σ : Trace S) (j k : Nat) :
    Path (traceSuffix (traceSuffix σ j) k) (traceSuffix σ (j + k)) :=
  Path.stepChain (funext fun i => _root_.congrArg σ (Nat.add_assoc j k i).symm)

/-- Valid trace suffix is valid. -/
theorem validTrace_suffix {S : Type u} (T : TransSystem S)
    (σ : Trace S) (k : Nat) (h : validTrace T σ) :
    validTrace T (traceSuffix σ k) := by
  intro i
  simp [traceSuffix]
  have heq : k + (i + 1) = k + i + 1 := by omega
  rw [heq]
  exact h (k + i)

end TemporalLogicPaths
end Logic
end Path
end ComputationalPaths
