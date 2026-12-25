/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.GroupoidTRS

/-!
# Newman's Lemma and Confluence Analysis for GroupoidTRS

This module provides:
1. An abstract **Newman's Lemma**: termination + local confluence → confluence.
2. A proof that the 8-rule groupoid system `GroupoidTRS.Expr.Step` is **not**
   locally confluent, and so not confluent.

## The critical pair that does not join

`trans_symm` and `trans_assoc` overlap on

    trans(trans(p, q), symm(trans(p, q)))

- Via `trans_symm`: `refl`.
- Via `trans_assoc`: `trans(p, trans(q, symm(trans(p, q))))`.

For atoms `p`, `q` the second term has one further reduct,

    trans(p, trans(q, trans(symm(q), symm(p)))),

which is irreducible.  Neither is `refl`, so the pair does not join
(`critical_pair_not_joinable`).

## How the system is completed

Two cancellation rules close such pairs: `trans_cancel_left` and
`trans_cancel_right`, Rules 76 and 77 of `Step`.  `GroupoidConfluence.lean`
proves that the completed system on `Expr` terminates and is confluent, by
interpreting expressions in the free group.  That proof does not use Newman's
Lemma.  Confluence of all 77 rules of `Step` is not proved.

## References

- Newman, "On Theories with a Combinatorial Definition of Equivalence" (1942)
- Huet, "Confluent Reductions" (1980)
-/

namespace ComputationalPaths.Path.Rewrite.GroupoidTRS

open Expr

/-! ## Reflexive-Transitive Closure -/

/-- Reflexive-transitive closure of a relation. -/
inductive RTC {α : Sort _} (R : α → α → Prop) : α → α → Prop
  | refl (a : α) : RTC R a a
  | head {a b c : α} : R a b → RTC R b c → RTC R a c

namespace RTC

variable {α : Sort _} {R : α → α → Prop}

theorem single {a b : α} (h : R a b) : RTC R a b :=
  .head h (.refl b)

theorem trans {a b c : α} (h₁ : RTC R a b) (h₂ : RTC R b c) : RTC R a c := by
  induction h₁ with
  | refl => exact h₂
  | head step _ ih => exact .head step (ih h₂)

theorem tail {a b c : α} (h₁ : RTC R a b) (h₂ : R b c) : RTC R a c :=
  h₁.trans (.single h₂)

/-- Case analysis: either reflexive or starts with a step. -/
theorem cases_head {a b : α} (h : RTC R a b) :
    (a = b) ∨ (∃ c, R a c ∧ RTC R c b) := by
  cases h with
  | refl => left; rfl
  | head step rest => right; exact ⟨_, step, rest⟩

end RTC

/-! ## Newman's Lemma (Abstract)

This is the standard abstract formulation: for any type with a binary relation,
well-foundedness (termination) plus local confluence implies full confluence.

The proof is by well-founded induction on the source element `a`. Given
diverging multi-step reductions `a ->* b` and `a ->* c`, we extract the
first step of each, apply local confluence, and use the IH to paste the
resulting diagrams together. -/

/-- Newman's Lemma: A terminating, locally confluent relation is confluent. -/
theorem newman_lemma {α : Type _} {R : α → α → Prop}
    (wf : WellFounded (fun y x => R x y))
    (lc : ∀ a b c, R a b → R a c →
      ∃ d, RTC R b d ∧ RTC R c d)
    : ∀ a b c, RTC R a b → RTC R a c →
        ∃ d, RTC R b d ∧ RTC R c d := by
  intro a
  induction a using wf.induction with
  | _ a ih =>
    intro b c hab hac
    -- Decompose a ->* b by extracting the first step
    rcases hab.cases_head with rfl | ⟨a₁, ha_a₁, ha₁_b⟩
    · -- a = b: trivially join at c
      exact ⟨c, hac, .refl _⟩
    · -- a -> a₁ ->* b. Now decompose a ->* c.
      rcases hac.cases_head with rfl | ⟨a₂, ha_a₂, ha₂_c⟩
      · -- a = c: join at b
        exact ⟨b, .refl _, .head ha_a₁ ha₁_b⟩
      · -- Peak: a -> a₁ and a -> a₂, plus a₁ ->* b and a₂ ->* c
        -- Step 1: Local confluence on the peak
        obtain ⟨d₀, h_a₁_d₀, h_a₂_d₀⟩ := lc a a₁ a₂ ha_a₁ ha_a₂
        -- Step 2: IH at a₁ (since R a a₁, so a₁ < a)
        obtain ⟨d₁, h_b_d₁, h_d₀_d₁⟩ := ih a₁ ha_a₁ b d₀ ha₁_b h_a₁_d₀
        -- Step 3: a₂ ->* d₀ ->* d₁
        have h_a₂_d₁ : RTC R a₂ d₁ := h_a₂_d₀.trans h_d₀_d₁
        -- Step 4: IH at a₂ (since R a a₂, so a₂ < a)
        obtain ⟨d₂, h_c_d₂, h_d₁_d₂⟩ := ih a₂ ha_a₂ c d₁ ha₂_c h_a₂_d₁
        -- Step 5: b ->* d₁ ->* d₂ and c ->* d₂
        exact ⟨d₂, h_b_d₁.trans h_d₁_d₂, h_c_d₂⟩

/-! ## Non-Local-Confluence of the 8-Rule System

We exhibit the critical pair that prevents local confluence of the
8 base rules, and prove that it does not join. -/

/-- The term witnessing the critical pair between trans_symm and trans_assoc. -/
noncomputable def critical_pair_witness : Expr :=
  .trans (.trans (.atom 0) (.atom 1)) (.symm (.trans (.atom 0) (.atom 1)))

/-- Via trans_symm, the witness reduces to refl. -/
def critical_pair_left : Step critical_pair_witness .refl :=
  Step.trans_symm _

/-- Via trans_assoc, the witness reduces to a different term. -/
def critical_pair_right :
    Step critical_pair_witness
      (.trans (.atom 0) (.trans (.atom 1) (.symm (.trans (.atom 0) (.atom 1))))) :=
  Step.trans_assoc _ _ _

/-- The right side of the critical pair is NOT refl (syntactically distinct). -/
theorem critical_pair_right_ne_refl :
    Expr.trans (.atom 0) (.trans (.atom 1) (.symm (.trans (.atom 0) (.atom 1)))) ≠ .refl := by
  intro h; cases h

/-- `refl` has no reducts other than itself. -/
theorem rtc_refl_eq {e : Expr} (h : RTC StepProp .refl e) : e = .refl := by
  rcases h.cases_head with h | ⟨_, ⟨s⟩, _⟩
  · exact h.symm
  · cases s

/-- The right side of the critical pair reduces only to itself and to one other
term, neither of which is `refl`. -/
theorem critical_pair_right_reducts {e e' : Expr} (h : RTC StepProp e e')
    (he : e = .trans (.atom 0) (.trans (.atom 1) (.symm (.trans (.atom 0) (.atom 1)))) ∨
      e = .trans (.atom 0) (.trans (.atom 1) (.trans (.symm (.atom 1)) (.symm (.atom 0))))) :
    e' = .trans (.atom 0) (.trans (.atom 1) (.symm (.trans (.atom 0) (.atom 1)))) ∨
      e' = .trans (.atom 0) (.trans (.atom 1) (.trans (.symm (.atom 1)) (.symm (.atom 0)))) := by
  induction h with
  | refl => exact he
  | head s _ ih =>
      apply ih
      obtain ⟨s⟩ := s
      rcases he with rfl | rfl
      · cases s with
        | trans_congr_left _ s => cases s
        | trans_congr_right _ s =>
            cases s with
            | trans_congr_left _ s => cases s
            | trans_congr_right _ s =>
                cases s with
                | symm_trans_congr => exact .inr rfl
                | symm_congr s =>
                    cases s with
                    | trans_congr_left _ s => cases s
                    | trans_congr_right _ s => cases s
      · cases s with
        | trans_congr_left _ s => cases s
        | trans_congr_right _ s =>
            cases s with
            | trans_congr_left _ s => cases s
            | trans_congr_right _ s =>
                cases s with
                | trans_congr_left _ s =>
                    cases s with
                    | symm_congr s => cases s
                | trans_congr_right _ s =>
                    cases s with
                    | symm_congr s => cases s

/-- The two sides of the critical pair have no common reduct. -/
theorem critical_pair_not_joinable :
    ¬ ∃ d, RTC StepProp .refl d ∧
      RTC StepProp
        (.trans (.atom 0) (.trans (.atom 1) (.symm (.trans (.atom 0) (.atom 1))))) d := by
  rintro ⟨d, h₁, h₂⟩
  obtain rfl := rtc_refl_eq h₁
  rcases critical_pair_right_reducts h₂ (.inl rfl) with h | h <;> cases h

/-- **The 8-rule groupoid system is not locally confluent.** -/
theorem step_not_locally_confluent :
    ¬ ∀ a b c : Expr, StepProp a b → StepProp a c →
      ∃ d, RTC StepProp b d ∧ RTC StepProp c d := fun h =>
  critical_pair_not_joinable
    (h _ _ _ ⟨critical_pair_left⟩ ⟨critical_pair_right⟩)

end ComputationalPaths.Path.Rewrite.GroupoidTRS
