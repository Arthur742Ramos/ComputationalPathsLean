/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic

/-!
# Event structures and their configurations

Prime event structures: a partial order of causality with finitely many causes per event, and
a symmetric, irreflexive conflict relation that is inherited along causality.  A configuration
is a set of events that is closed under causes and has no conflicting pair.

## Main results

- `causes`: the causes of an event form a configuration.
- `eventDomain_eq_causes`: inside a configuration that contains `e`, the causal history of
  `e` is `causes e`.
- `union_isConfiguration_iff`: the union of two configurations is a configuration exactly if
  no conflict joins them.
- `Configuration.inter`: the intersection of two configurations is a configuration.
- `fork`, `fork_configurations`: three events with `0 ≤ 1`, `0 ≤ 2` and `1 # 2` have exactly
  four configurations.

## References

- Nielsen, Plotkin and Winskel, "Petri nets, event structures and domains"
-/

namespace ComputationalPaths
namespace Path
namespace Computation
namespace EventStructurePaths

universe u

/-! ## Event structures -/

/-- A prime event structure. -/
structure EventStructure (E : Type u) where
  /-- `causality e₁ e₂` means that `e₁` must precede `e₂`. -/
  causality : E → E → Prop
  /-- Two events in conflict cannot both occur. -/
  conflict : E → E → Prop
  /-- Causality is reflexive. -/
  causal_refl : ∀ e, causality e e
  /-- Causality is transitive. -/
  causal_trans : ∀ e₁ e₂ e₃, causality e₁ e₂ → causality e₂ e₃ → causality e₁ e₃
  /-- Causality is antisymmetric. -/
  causal_antisymm : ∀ e₁ e₂, causality e₁ e₂ → causality e₂ e₁ → e₁ = e₂
  /-- Conflict is symmetric. -/
  conflict_symm : ∀ e₁ e₂, conflict e₁ e₂ → conflict e₂ e₁
  /-- Conflict is irreflexive. -/
  conflict_irrefl : ∀ e, ¬ conflict e e
  /-- Conflict is inherited along causality. -/
  conflict_hered : ∀ e₁ e₂ e₃, conflict e₁ e₂ → causality e₂ e₃ → conflict e₁ e₃
  /-- Every event has finitely many causes. -/
  finite_causes : ∀ e, ∃ l : List E, ∀ e', causality e' e → e' ∈ l

/-- A configuration: a set of events that is causally closed and conflict-free. -/
structure Configuration (E : Type u) (es : EventStructure E) where
  /-- The events that have occurred. -/
  events : E → Prop
  /-- Causal closure: if `e` is in the set and `e' ≤ e`, then `e'` is in it. -/
  causal_closed : ∀ e e', events e → es.causality e' e → events e'
  /-- No two events of the set are in conflict. -/
  conflict_free : ∀ e₁ e₂, events e₁ → events e₂ → ¬ es.conflict e₁ e₂

variable {E : Type u} {es : EventStructure E}

/-- The empty configuration. -/
noncomputable def emptyConfig (es : EventStructure E) : Configuration E es where
  events := fun _ => False
  causal_closed := fun _ _ h _ => h.elim
  conflict_free := fun _ _ h _ => h.elim

/-- Inclusion of configurations. -/
noncomputable def configInclusion (c₁ c₂ : Configuration E es) : Prop :=
  ∀ e, c₁.events e → c₂.events e

/-- Inclusion of configurations is transitive. -/
theorem configInclusion_trans (c₁ c₂ c₃ : Configuration E es) :
    configInclusion c₁ c₂ → configInclusion c₂ c₃ → configInclusion c₁ c₃ :=
  fun h₁ h₂ e he => h₂ e (h₁ e he)

/-- The empty configuration is included in every configuration. -/
theorem emptyConfig_least (c : Configuration E es) : configInclusion (emptyConfig es) c :=
  fun _ h => h.elim

/-! ## Causes and causal histories -/

/-- The causes of an event form a configuration: two conflicting causes of `e` would put `e`
in conflict with itself. -/
noncomputable def causes (es : EventStructure E) (e : E) : Configuration E es where
  events := fun e' => es.causality e' e
  causal_closed := fun a b ha hb => es.causal_trans b a e hb ha
  conflict_free := fun a b ha hb h => by
    have h₁ : es.conflict a e := es.conflict_hered a b e h hb
    have h₂ : es.conflict e e :=
      es.conflict_hered e a e (es.conflict_symm a e h₁) ha
    exact es.conflict_irrefl e h₂

/-- The causal history of an event in a configuration. -/
noncomputable def eventDomain (es : EventStructure E) (c : Configuration E es) (e : E) :
    E → Prop :=
  fun e' => c.events e' ∧ es.causality e' e

/-- An event of a configuration belongs to its own history. -/
theorem eventDomain_self (c : Configuration E es) (e : E) (he : c.events e) :
    eventDomain es c e e :=
  ⟨he, es.causal_refl e⟩

/-- Histories grow along causality. -/
theorem eventDomain_monotone (c : Configuration E es) (e e' : E) (h : es.causality e e') :
    ∀ e'', eventDomain es c e e'' → eventDomain es c e' e'' :=
  fun e'' ⟨hc, hce⟩ => ⟨hc, es.causal_trans e'' e e' hce h⟩

/-- In a configuration that contains `e`, the history of `e` is the set of all its causes, so
it does not depend on the configuration. -/
noncomputable def eventDomain_eq_causes (c : Configuration E es) (e : E) (he : c.events e) :
    Path (eventDomain es c e) (causes es e).events :=
  Path.stepChain (funext fun e' => propext
    ⟨fun h => h.2, fun h => ⟨c.causal_closed e e' he h, h⟩⟩)

/-! ## Union and intersection -/

/-- The union of two configurations is a configuration exactly if no event of one is in
conflict with an event of the other. -/
theorem union_isConfiguration_iff (c₁ c₂ : Configuration E es) :
    (∃ c : Configuration E es, c.events = fun e => c₁.events e ∨ c₂.events e) ↔
      ∀ e₁ e₂, c₁.events e₁ → c₂.events e₂ → ¬ es.conflict e₁ e₂ := by
  constructor
  · rintro ⟨c, hc⟩ e₁ e₂ h₁ h₂
    exact c.conflict_free e₁ e₂ (by rw [hc]; exact Or.inl h₁) (by rw [hc]; exact Or.inr h₂)
  · intro h
    refine ⟨⟨fun e => c₁.events e ∨ c₂.events e, ?_, ?_⟩, rfl⟩
    · rintro e e' (he | he) hc
      · exact Or.inl (c₁.causal_closed e e' he hc)
      · exact Or.inr (c₂.causal_closed e e' he hc)
    · rintro a b (ha | ha) (hb | hb)
      · exact c₁.conflict_free a b ha hb
      · exact h a b ha hb
      · exact fun k => h b a hb ha (es.conflict_symm a b k)
      · exact c₂.conflict_free a b ha hb

/-- The intersection of two configurations. -/
noncomputable def Configuration.inter (c₁ c₂ : Configuration E es) : Configuration E es where
  events := fun e => c₁.events e ∧ c₂.events e
  causal_closed := fun e e' h hc =>
    ⟨c₁.causal_closed e e' h.1 hc, c₂.causal_closed e e' h.2 hc⟩
  conflict_free := fun a b ha hb => c₁.conflict_free a b ha.1 hb.1

/-! ## An example with causality and conflict -/

/-- Three events: `0` causes `1` and `2`, and `1` and `2` are in conflict. -/
noncomputable def fork : EventStructure (Fin 3) where
  causality a b := a = b ∨ a = 0
  conflict a b := (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
  causal_refl _ := Or.inl rfl
  causal_trans a b c h h' := by omega
  causal_antisymm a b h h' := by omega
  conflict_symm a b h := by omega
  conflict_irrefl a h := by omega
  conflict_hered a b c h h' := by omega
  finite_causes _ := ⟨[0, 1, 2], fun e _ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega⟩

/-- The configurations of `fork` are `∅`, `{0}`, `{0, 1}` and `{0, 2}`. -/
theorem fork_configurations (c : Configuration (Fin 3) fork) :
    c.events = (fun _ => False) ∨ c.events = (fun e => e = 0) ∨
      c.events = (causes fork 1).events ∨ c.events = (causes fork 2).events := by
  have h₀ : ∀ e, c.events e → c.events 0 := fun e he =>
    c.causal_closed e 0 he (Or.inr rfl)
  have h₁₂ : c.events 1 → ¬ c.events 2 := fun h1 h2 =>
    c.conflict_free 1 2 h1 h2 (Or.inl ⟨rfl, rfl⟩)
  have cases3 : ∀ e : Fin 3, e = 0 ∨ e = 1 ∨ e = 2 := by omega
  by_cases h1 : c.events 1
  · refine Or.inr (Or.inr (Or.inl (funext fun e => propext ?_)))
    show c.events e ↔ e = 1 ∨ e = 0
    rcases cases3 e with rfl | rfl | rfl
    · exact ⟨fun _ => Or.inr rfl, fun _ => h₀ 1 h1⟩
    · exact ⟨fun _ => Or.inl rfl, fun _ => h1⟩
    · exact ⟨fun h2 => absurd h2 (h₁₂ h1), fun h => by omega⟩
  by_cases h2 : c.events 2
  · refine Or.inr (Or.inr (Or.inr (funext fun e => propext ?_)))
    show c.events e ↔ e = 2 ∨ e = 0
    rcases cases3 e with rfl | rfl | rfl
    · exact ⟨fun _ => Or.inr rfl, fun _ => h₀ 2 h2⟩
    · exact ⟨fun h => absurd h h1, fun h => by omega⟩
    · exact ⟨fun _ => Or.inl rfl, fun _ => h2⟩
  by_cases h0 : c.events 0
  · refine Or.inr (Or.inl (funext fun e => propext ?_))
    rcases cases3 e with rfl | rfl | rfl
    · exact ⟨fun _ => rfl, fun _ => h0⟩
    · exact ⟨fun h => absurd h h1, fun h => by omega⟩
    · exact ⟨fun h => absurd h h2, fun h => by omega⟩
  · refine Or.inl (funext fun e => propext ⟨fun h => h0 (h₀ e h), False.elim⟩)

/-- The union of `{0, 1}` and `{0, 2}` is not a configuration. -/
theorem fork_no_union :
    ¬ ∃ c : Configuration (Fin 3) fork,
      c.events = fun e => (causes fork 1).events e ∨ (causes fork 2).events e := by
  rw [union_isConfiguration_iff]
  exact fun h => h 1 2 (Or.inl rfl) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩)

/-- The intersection of `{0, 1}` and `{0, 2}` is `{0}`. -/
noncomputable def fork_inter :
    Path ((causes fork 1).inter (causes fork 2)).events (fun e : Fin 3 => e = 0) :=
  Path.stepChain (funext fun e => propext (by
    show (e = 1 ∨ e = 0) ∧ (e = 2 ∨ e = 0) ↔ e = 0
    omega))

/-- The four configurations are different from one another. -/
theorem fork_configurations_distinct :
    [fun _ : Fin 3 => False, fun e => e = 0, (causes fork 1).events,
      (causes fork 2).events].Pairwise (· ≠ ·) := by
  have key : ∀ (P Q : Fin 3 → Prop) (e : Fin 3), ¬ P e → Q e → P ≠ Q :=
    fun _ _ _ hp hq h => hp (h ▸ hq)
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.pairwise_singleton _ _)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro Q (rfl | rfl | rfl)
    · exact key _ _ 0 id rfl
    · exact key _ _ 0 id (Or.inr rfl)
    · exact key _ _ 0 id (Or.inr rfl)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro Q (rfl | rfl)
    · exact key _ _ 1 (show (1 : Fin 3) ≠ 0 by decide) (Or.inl rfl)
    · exact key _ _ 2 (show (2 : Fin 3) ≠ 0 by decide) (Or.inl rfl)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro Q rfl
    exact key _ _ 2 (show ¬ ((2 : Fin 3) = 1 ∨ (2 : Fin 3) = 0) by decide) (Or.inl rfl)

end EventStructurePaths
end Computation
end Path
end ComputationalPaths
