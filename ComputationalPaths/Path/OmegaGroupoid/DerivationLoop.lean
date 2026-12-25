/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid.DerivationIrreducible

/-!
# Contracting loops of steps

3-cells from a derivation to its normal form, and from the simple loops of steps to the empty
derivation.
-/

namespace ComputationalPaths
namespace Path
namespace OmegaGroupoid

universe u
variable {A : Type u}

section Contractibility

variable {a b : A}

/-- Prop-level boundary for parallel derivations.

This records the only equality data needed by `MetaStep₃.rweq_transport`: once we
project `Derivation₂` witnesses to the `Eq` proof carried by `rweq_toEq`, Lean's
proof irrelevance identifies the resulting proofs.  The surrounding normalization
machinery stays Type-valued; only this projected equality crosses into `Prop`. -/
theorem derivation₂_toEq_eq {p q : Path a b} (d₁ d₂ : Derivation₂ p q) :
    rweq_toEq d₁.toRwEq = rweq_toEq d₂.toRwEq :=
  rfl

/-- Groupoid-law witness for `normalize_vcomp`. -/
noncomputable def to_normalize_vcomp₃ {p q r : Path a b} :
    (d₁ : Derivation₂ p q) → (d₂ : Derivation₂ q r) →
    Derivation₃ (.vcomp d₁ d₂) (normalize_vcomp d₁ d₂)
  | .refl _, d₂ =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.step (MetaStep₃.vcomp_refl_left d₂))
  | .step s, .refl _ =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.step (MetaStep₃.vcomp_refl_right (.step s)))
  | .step s, .step t =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.refl (.vcomp (.step s) (.step t)))
  | .step s, .inv d =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.refl (.vcomp (.step s) (.inv d)))
  | .step s, .vcomp d₁ d₂ =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.refl (.vcomp (.step s) (.vcomp d₁ d₂)))
  | .inv d, .refl _ =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.step (MetaStep₃.vcomp_refl_right (.inv d)))
  | .inv d, .step t =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.refl (.vcomp (.inv d) (.step t)))
  | .inv d, .inv e =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.refl (.vcomp (.inv d) (.inv e)))
  | .inv d, .vcomp d₁ d₂ =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.refl (.vcomp (.inv d) (.vcomp d₁ d₂)))
  | .vcomp d₁ d₂, .refl _ =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.step (MetaStep₃.vcomp_refl_right (.vcomp d₁ d₂)))
  | .vcomp d₁ d₂, .step s =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.vcomp
            (Derivation₃.step (MetaStep₃.vcomp_assoc d₁ d₂ (.step s)))
            (Derivation₃.vcomp
              (Derivation₃.whiskerLeft₃ d₁ (to_normalize_vcomp₃ d₂ (.step s)))
              (to_normalize_vcomp₃ d₁ (normalize_vcomp d₂ (.step s)))))
  | .vcomp d₁ d₂, .inv d₃ =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.vcomp
            (Derivation₃.step (MetaStep₃.vcomp_assoc d₁ d₂ (.inv d₃)))
            (Derivation₃.vcomp
              (Derivation₃.whiskerLeft₃ d₁ (to_normalize_vcomp₃ d₂ (.inv d₃)))
              (to_normalize_vcomp₃ d₁ (normalize_vcomp d₂ (.inv d₃)))))
  | .vcomp d₁ d₂, .vcomp d₃ d₄ =>
      by
        simpa [normalize_vcomp] using
          (Derivation₃.vcomp
            (Derivation₃.step (MetaStep₃.vcomp_assoc d₁ d₂ (.vcomp d₃ d₄)))
            (Derivation₃.vcomp
              (Derivation₃.whiskerLeft₃ d₁ (to_normalize_vcomp₃ d₂ (.vcomp d₃ d₄)))
              (to_normalize_vcomp₃ d₁ (normalize_vcomp d₂ (.vcomp d₃ d₄)))))

mutual
  /-- Build `Derivation₃ d (normalizeDeriv d)` using only groupoid-law meta-steps. -/
  noncomputable def to_normal_form₃ {p q : Path a b} (d : Derivation₂ p q) :
      Derivation₃ d (normalizeDeriv d) :=
    match d with
    | .refl p => .refl (.refl p)
    | .step s => .refl (.step s)
    | .inv d' => to_normal_form_inv₃ d'
    | .vcomp d₁ d₂ =>
        .vcomp
          (Derivation₃.whiskerRight₃ (to_normal_form₃ d₁) d₂)
          (.vcomp
            (Derivation₃.whiskerLeft₃ (normalizeDeriv d₁) (to_normal_form₃ d₂))
            (to_normalize_vcomp₃ (normalizeDeriv d₁) (normalizeDeriv d₂)))

  /-- Inverse-specialized branch of `to_normal_form₃`. -/
  noncomputable def to_normal_form_inv₃ {p q : Path a b} (d : Derivation₂ p q) :
      Derivation₃ (.inv d) (normalizeInv d) :=
    match d with
    | .refl p =>
        .vcomp
          (.inv (.step (.vcomp_refl_right (.inv (.refl p)))))
          (.step (.vcomp_inv_left (.refl p)))
    | .step s => .refl (.inv (.step s))
    | .inv d' =>
        .vcomp
          (.step (.inv_inv d'))
          (to_normal_form₃ d')
    | .vcomp d₁ d₂ =>
        .vcomp
          (.step (.inv_vcomp d₁ d₂))
          (.vcomp
            (Derivation₃.whiskerRight₃ (to_normal_form_inv₃ d₂) (.inv d₁))
            (.vcomp
              (Derivation₃.whiskerLeft₃ (normalizeInv d₂) (to_normal_form_inv₃ d₁))
              (to_normalize_vcomp₃ (normalizeInv d₂) (normalizeInv d₁))))
end

/-- Append two `StepStar` chains. -/
noncomputable def stepstar_append {p q r : Path a b} :
    StepStar p q → StepStar q r → StepStar p r
  | st, .refl _ => st
  | st, .tail st' t => StepStar.tail (stepstar_append st st') t

/-- Convert a forward-only derivation into `StepStar` when possible. -/
noncomputable def derivation_to_stepstar? {p q : Path a b} :
    Derivation₂ p q → Option (StepStar p q)
  | .refl p => some (StepStar.refl p)
  | .step s => some (StepStar.single s)
  | .inv _ => none
  | .vcomp d₁ d₂ =>
      match derivation_to_stepstar? d₁, derivation_to_stepstar? d₂ with
      | some st₁, some st₂ => some (stepstar_append st₁ st₂)
      | _, _ => none

/-- The `StepStar.single` representative differs from the raw step only by a left unit. -/
noncomputable def derivation₂_of_stepstar_single₃ {p q : Path a b}
    (s : Step p q) :
    Derivation₃ (derivation₂_of_stepstar (StepStar.single s)) (.step s) :=
  .step (.vcomp_refl_left (.step s))

/-- `derivation₂_of_stepstar` respects `stepstar_append` up to groupoid laws. -/
noncomputable def derivation₂_of_stepstar_append₃ {p q r : Path a b}
    (st₁ : StepStar p q) (st₂ : StepStar q r) :
    Derivation₃ (derivation₂_of_stepstar (stepstar_append st₁ st₂))
      (.vcomp (derivation₂_of_stepstar st₁) (derivation₂_of_stepstar st₂)) := by
  induction st₂ with
  | refl =>
      exact .inv (.step (.vcomp_refl_right (derivation₂_of_stepstar st₁)))
  | tail st₂ s ih =>
      exact .vcomp
        (Derivation₃.whiskerRight₃ ih (.step s))
        (.step (.vcomp_assoc (derivation₂_of_stepstar st₁)
          (derivation₂_of_stepstar st₂) (.step s)))

/-- Any derivation whose forward extractor succeeds is connected to that `StepStar`. -/
noncomputable def derivation_to_stepstar_sound₃ {p q : Path a b}
    (d : Derivation₂ p q) {st : StepStar p q}
    (hst : derivation_to_stepstar? d = some st) :
    Derivation₃ (derivation₂_of_stepstar st) d := by
  induction d with
  | refl p =>
      cases hst
      exact .refl (.refl p)
  | step s =>
      cases hst
      exact derivation₂_of_stepstar_single₃ s
  | inv d ih =>
      simp [derivation_to_stepstar?] at hst
  | vcomp d₁ d₂ ih₁ ih₂ =>
      cases h₁ : derivation_to_stepstar? d₁ with
      | none =>
          simp [derivation_to_stepstar?, h₁] at hst
      | some st₁ =>
          cases h₂ : derivation_to_stepstar? d₂ with
          | none =>
              simp [derivation_to_stepstar?, h₁, h₂] at hst
          | some st₂ =>
              simp [derivation_to_stepstar?, h₁, h₂] at hst
              cases hst
              exact .vcomp
                (derivation₂_of_stepstar_append₃ st₁ st₂)
                (.vcomp
                  (Derivation₃.whiskerRight₃ (ih₁ h₁) (derivation₂_of_stepstar st₂))
                  (Derivation₃.whiskerLeft₃ d₁ (ih₂ h₂)))

/-- Prepending a forward step to any derivation with a `StepStar` witness preserves
    the extracted forward chain. -/
theorem derivation_to_stepstar_prepend_step {p q r : Path a b}
    (t : Step p q) {d : Derivation₂ q r} {st : StepStar q r}
    (hst : derivation_to_stepstar? d = some st) :
    derivation_to_stepstar? (normalize_vcomp (.step t) d) =
      some (stepstar_append (StepStar.single t) st) := by
  cases d with
  | refl _ =>
      cases hst
      simp [normalize_vcomp, derivation_to_stepstar?, stepstar_append, StepStar.single]
  | step s =>
      cases hst
      simp [normalize_vcomp, derivation_to_stepstar?, stepstar_append, StepStar.single]
  | inv d =>
      simp [derivation_to_stepstar?] at hst
  | vcomp d₁ d₂ =>
      cases h₁ : derivation_to_stepstar? d₁ with
      | none =>
          simp [derivation_to_stepstar?, h₁] at hst
      | some st₁ =>
          cases h₂ : derivation_to_stepstar? d₂ with
          | none =>
              simp [derivation_to_stepstar?, h₁, h₂] at hst
          | some st₂ =>
              simp [derivation_to_stepstar?, h₁, h₂] at hst
              cases hst
              simp [normalize_vcomp, derivation_to_stepstar?, h₁, h₂, StepStar.single]

/-- Reverse a forward `StepStar` chain into a strict inverse-headed derivation. -/
noncomputable def inverse_derivation_of_stepstar {p q : Path a b} :
    StepStar p q → Derivation₂ q p
  | .refl _ => .refl _
  | .tail st s => .vcomp (.inv (.step s)) (inverse_derivation_of_stepstar st)

/-- Inverting a `StepStar` derivation yields the explicit inverse chain. -/
noncomputable def inv_derivation₂_of_stepstar_to_inverse {p q : Path a b}
    (st : StepStar p q) :
    Derivation₃ (.inv (derivation₂_of_stepstar st)) (inverse_derivation_of_stepstar st) := by
  induction st with
  | refl =>
      simpa only [derivation₂_of_stepstar, inverse_derivation_of_stepstar, normalizeInv] using
        (to_normal_form_inv₃ (.refl p))
  | tail st s ih =>
      simpa [derivation₂_of_stepstar, inverse_derivation_of_stepstar] using
        (.vcomp
          (.step (.inv_vcomp (derivation₂_of_stepstar st) (.step s)))
          (Derivation₃.whiskerLeft₃ (.inv (.step s)) ih))

/-- A forward `StepStar` followed by its explicit inverse chain contracts. -/
noncomputable def inverse_stepstar_loop_contract {p q : Path a b}
    (st : StepStar p q) :
    Derivation₃
      (.vcomp (inverse_derivation_of_stepstar st) (derivation₂_of_stepstar st))
      (.refl q) := by
  induction st with
  | refl =>
      simpa [derivation₂_of_stepstar, inverse_derivation_of_stepstar] using
        (.step (.vcomp_refl_left (.refl p)) : Derivation₃ (.vcomp (.refl p) (.refl p)) (.refl p))
  | tail st s ih =>
      let invTail := inverse_derivation_of_stepstar st
      let fwdTail := derivation₂_of_stepstar st
      exact
        .vcomp
          (.step (.vcomp_assoc (.inv (.step s)) invTail (.vcomp fwdTail (.step s))))
          (.vcomp
            (Derivation₃.whiskerLeft₃ (.inv (.step s))
              (.inv (.step (.vcomp_assoc invTail fwdTail (.step s)))))
            (.vcomp
              (Derivation₃.whiskerLeft₃ (.inv (.step s))
                (Derivation₃.whiskerRight₃ ih (.step s)))
              (.vcomp
                (Derivation₃.whiskerLeft₃ (.inv (.step s))
                  (.step (.vcomp_refl_left (.step s))))
                (.step (.vcomp_inv_left (.step s))))))

/-- Appending one forward step to a strict forward chain preserves its extracted
    `StepStar` witness. -/
theorem derivation_to_stepstar_normalize_vcomp_step {p q r : Path a b}
    {d : Derivation₂ p q} (hd : StrictNormalForm d)
    {st : StepStar p q} (hst : derivation_to_stepstar? d = some st)
    (s : Step q r) :
    derivation_to_stepstar? (normalize_vcomp d (.step s)) =
      some (stepstar_append st (StepStar.single s)) := by
  induction d with
  | refl p =>
      cases hd with
      | refl =>
          cases hst
          simp [normalize_vcomp, derivation_to_stepstar?, stepstar_append, StepStar.single]
  | step t =>
      cases hd with
      | single_step =>
          cases hst
          simp [normalize_vcomp, derivation_to_stepstar?, stepstar_append, StepStar.single]
  | inv d ih =>
      cases hd with
      | single_inv =>
          simp [derivation_to_stepstar?] at hst
  | vcomp d₁ d₂ ih₁ ih₂ =>
      cases hd with
      | cons_step t hrest =>
          cases hstR : derivation_to_stepstar? d₂ with
          | none =>
              simp [derivation_to_stepstar?, hstR] at hst
          | some stR =>
              simp [derivation_to_stepstar?, hstR] at hst
              cases hst
              have htail := ih₂ hrest hstR s
              simpa only [stepstar_append, StepStar.single, normalize_vcomp] using
                (derivation_to_stepstar_prepend_step t htail)
      | cons_inv t hrest =>
          simp [derivation_to_stepstar?] at hst

/-- Any strict forward chain cancels against its inverse constructively. -/
noncomputable def inverse_forward_chain_cancel {p q : Path a b}
    (d : Derivation₂ p q) {st : StepStar p q}
    (hst : derivation_to_stepstar? d = some st) :
    Derivation₃ (.vcomp (.inv d) d) (.refl q) := by
  let hForward : Derivation₃ (derivation₂_of_stepstar st) d :=
    derivation_to_stepstar_sound₃ d hst
  let hInv : Derivation₃ (.inv d) (inverse_derivation_of_stepstar st) :=
    .vcomp
      (inv_congr₃ (.inv hForward))
      (inv_derivation₂_of_stepstar_to_inverse st)
  exact
    .vcomp
      (Derivation₃.whiskerRight₃ hInv d)
      (.vcomp
        (Derivation₃.whiskerLeft₃ (inverse_derivation_of_stepstar st) (.inv hForward))
        (inverse_stepstar_loop_contract st))

/-- Explicit singleton connector for strict one-step normal forms. -/
noncomputable def connect_single_step_strict {p q : Path a b}
    (s₁ s₂ : Step p q) : Derivation₃ (.step s₁) (.step s₂) :=
  .step (.step_eq s₁ s₂)

/-- Explicit singleton connector for strict inverse-step normal forms. -/
noncomputable def connect_single_inv_strict {p q : Path a b}
    (s₁ s₂ : Step p q) : Derivation₃ (.inv (.step s₁)) (.inv (.step s₂)) :=
  inv_congr₃ (connect_single_step_strict s₁ s₂)

/-- Structural connector for aligned `cons_step` strict forms. -/
noncomputable def connect_cons_step_strict {p m q : Path a b}
    (s₁ s₂ : Step p m) {rest₁ rest₂ : Derivation₂ m q}
    (hrest : Derivation₃ rest₁ rest₂) :
    Derivation₃ (.vcomp (.step s₁) rest₁) (.vcomp (.step s₂) rest₂) :=
  .vcomp
    (Derivation₃.whiskerRight₃ (connect_single_step_strict s₁ s₂) rest₁)
    (Derivation₃.whiskerLeft₃ (.step s₂) hrest)

/-- Structural connector for aligned `cons_inv` strict forms. -/
noncomputable def connect_cons_inv_strict {p m q : Path a b}
    (s₁ s₂ : Step p m) {rest₁ rest₂ : Derivation₂ p q}
    (hrest : Derivation₃ rest₁ rest₂) :
    Derivation₃ (.vcomp (.inv (.step s₁)) rest₁) (.vcomp (.inv (.step s₂)) rest₂) :=
  .vcomp
    (Derivation₃.whiskerRight₃ (connect_single_inv_strict s₁ s₂) rest₁)
    (Derivation₃.whiskerLeft₃ (.inv (.step s₂)) hrest)

/-- Structural connector for non-aligned positive heads when both tails are forward chains. -/
noncomputable def connect_cons_step_stepstar_strict {p m₁ m₂ q : Path a b}
    (s₁ : Step p m₁) (s₂ : Step p m₂)
    {rest₁ : Derivation₂ m₁ q} {rest₂ : Derivation₂ m₂ q}
    {st₁ : StepStar m₁ q} {st₂ : StepStar m₂ q}
    (hst₁ : derivation_to_stepstar? rest₁ = some st₁)
    (hst₂ : derivation_to_stepstar? rest₂ = some st₂) :
    Derivation₃ (.vcomp (.step s₁) rest₁) (.vcomp (.step s₂) rest₂) :=
  .vcomp
    (.inv (Derivation₃.whiskerLeft₃ (.step s₁)
      (derivation_to_stepstar_sound₃ rest₁ hst₁)))
    (.vcomp
      (.step (meta_diamond_from_data s₁ s₂ ⟨q, st₁, st₂⟩))
      (Derivation₃.whiskerLeft₃ (.step s₂)
        (derivation_to_stepstar_sound₃ rest₂ hst₂)))

/-- Structural connector from a single forward step to a forward strict chain. -/
noncomputable def connect_step_to_cons_step_stepstar {p m q : Path a b}
    (s₁ : Step p q) (s₂ : Step p m)
    {rest : Derivation₂ m q} {st : StepStar m q}
    (hst : derivation_to_stepstar? rest = some st) :
    Derivation₃ (.step s₁) (.vcomp (.step s₂) rest) :=
  .vcomp
    (.inv (.step (.vcomp_refl_right (.step s₁))))
    (.vcomp
      (.step (meta_diamond_from_data s₁ s₂ ⟨q, StepStar.refl q, st⟩))
      (Derivation₃.whiskerLeft₃ (.step s₂)
        (derivation_to_stepstar_sound₃ rest hst)))

/-- Structural connector from a forward strict chain to a single forward step. -/
noncomputable def connect_cons_step_stepstar_to_step {p m q : Path a b}
    (s₁ : Step p m) (s₂ : Step p q)
    {rest : Derivation₂ m q} {st : StepStar m q}
    (hst : derivation_to_stepstar? rest = some st) :
    Derivation₃ (.vcomp (.step s₁) rest) (.step s₂) :=
  .inv (connect_step_to_cons_step_stepstar s₂ s₁ hst)

/-- If `step s₂ · d₁` connects to a forward tail `rest₂`, then `d₁` connects to
    `inv(step s₂) · rest₂` by explicit associativity and inverse cancellation. -/
noncomputable def connect_forward_to_cons_inv_forward_strict {p q m : Path a b}
    {d₁ : Derivation₂ p q} (s₂ : Step m p) {rest₂ : Derivation₂ m q}
    (hmid : Derivation₃ (.vcomp (.step s₂) d₁) rest₂) :
    Derivation₃ d₁ (.vcomp (.inv (.step s₂)) rest₂) :=
  .inv <|
    .vcomp
      (Derivation₃.whiskerLeft₃ (.inv (.step s₂)) (.inv hmid))
      (.vcomp
        (.inv (.step (.vcomp_assoc (.inv (.step s₂)) (.step s₂) d₁)))
        (.vcomp
          (Derivation₃.whiskerRight₃ (.step (.vcomp_inv_left (.step s₂))) d₁)
          (.step (.vcomp_refl_left d₁))))

/-- Symmetric form of `connect_forward_to_cons_inv_forward_strict`. -/
noncomputable def connect_cons_inv_forward_to_forward_strict {p q m : Path a b}
    (s₁ : Step m p) {rest₁ : Derivation₂ m q} {d₂ : Derivation₂ p q}
    (hmid : Derivation₃ (.vcomp (.step s₁) d₂) rest₁) :
    Derivation₃ (.vcomp (.inv (.step s₁)) rest₁) d₂ :=
  .inv (connect_forward_to_cons_inv_forward_strict (d₁ := d₂) s₁ hmid)

/-- Every raw path carries a definitional left-unit self-step.

On expression syntax the source of `trans_refl_left` is genuinely different from
its target, but on raw `Path` values `Path.trans (Path.refl _) p` simplifies
back to `p`.  This produces singleton strict loops already at the atomic level.
Those loops are now handled constructively by `unit_self_step_contract`, but
they remain the simplest manifestation of the raw-`Path` collapse that the
strict connector has to account for. -/
noncomputable def unit_self_step {p : Path a b} : Step p p := by
  simpa using (Step.trans_refl_left p)

/-- The singleton loop induced by `unit_self_step` is a strict normal form. -/
theorem unit_self_step_is_strict {p : Path a b} :
    StrictNormalForm (.step (unit_self_step (p := p))) := by
  simpa [unit_self_step] using
    (StrictNormalForm.single_step (Step.trans_refl_left p))

/-- Cancel a common right factor from a level-3 comparison. -/
noncomputable def cancel_common_right₃ {p q r : Path a b}
    {d₁ d₂ : Derivation₂ p q} (c : Derivation₂ q r)
    (h : Derivation₃ (.vcomp d₁ c) (.vcomp d₂ c)) :
    Derivation₃ d₁ d₂ :=
  .vcomp
    (.inv (.step (.vcomp_refl_right d₁)))
    (.vcomp
      (Derivation₃.whiskerLeft₃ d₁
        (.inv (.step (.vcomp_inv_right c))))
      (.vcomp
        (.inv (.step (.vcomp_assoc d₁ c (.inv c))))
        (.vcomp
          (Derivation₃.whiskerRight₃ h (.inv c))
          (.vcomp
            (.step (.vcomp_assoc d₂ c (.inv c)))
            (.vcomp
              (Derivation₃.whiskerLeft₃ d₂
                (.step (.vcomp_inv_right c)))
              (.step (.vcomp_refl_right d₂)))))))

/-- Any loop 2-cell that is idempotent up to a 3-cell contracts to `refl`. -/
noncomputable def idempotent_loop_contract {p : Path a b}
    (d : Derivation₂ p p)
    (hidem : Derivation₃ d (.vcomp d d)) :
    Derivation₃ d (.refl p) :=
  .inv <|
    .vcomp
      (.inv (.step (.vcomp_inv_left d)))
      (.vcomp
        (Derivation₃.whiskerLeft₃ (.inv d) hidem)
        (.vcomp
          (.inv (.step (.vcomp_assoc (.inv d) d d)))
          (.vcomp
            (Derivation₃.whiskerRight₃ (.step (.vcomp_inv_left d)) d)
            (.step (.vcomp_refl_left d)))))

/-- The canonical raw self-loop `unit_self_step` is idempotent up to a 3-cell. -/
noncomputable def unit_self_step_idempotent {p : Path a b} :
    Derivation₃
      (.step (unit_self_step (p := p)))
      (.vcomp
        (.step (unit_self_step (p := p)))
        (.step (unit_self_step (p := p)))) := by
  let s₁ : Step p p := by
    simpa using
      (Step.trans_congr_left (Path.refl b) (Step.trans_refl_left p))
  let s₂ : Step p p := by
    simpa using
      (Step.trans_assoc (Path.refl a) p (Path.refl b))
  let s₃ : Step p p := by
    simpa using
      (Step.trans_refl_left (Path.trans p (Path.refl b)))
  have hDiamond :
      Derivation₃ (.step s₁) (.vcomp (.step s₂) (.step s₃)) :=
    connect_step_to_cons_step_stepstar s₁ s₂
      (rest := .step s₃) (st := StepStar.single s₃) rfl
  have hHead :
      Derivation₃ (.step (unit_self_step (p := p))) (.step s₁) :=
    connect_single_step_strict (unit_self_step (p := p)) s₁
  have hTail :
      Derivation₃ (.vcomp (.step s₂) (.step s₃))
        (.vcomp
          (.step (unit_self_step (p := p)))
          (.step (unit_self_step (p := p)))) :=
    connect_cons_step_strict s₂ (unit_self_step (p := p))
      (rest₁ := .step s₃)
      (rest₂ := .step (unit_self_step (p := p)))
      (connect_single_step_strict s₃ (unit_self_step (p := p)))
  exact .vcomp hHead (.vcomp hDiamond hTail)

/-- The canonical raw self-loop contracts to `refl` constructively. -/
noncomputable def unit_self_step_contract {p : Path a b} :
    Derivation₃ (.step (unit_self_step (p := p))) (.refl p) :=
  idempotent_loop_contract (.step (unit_self_step (p := p)))
    (unit_self_step_idempotent (p := p))

/-- Any atomic strict loop contracts by first comparing it with `unit_self_step`. -/
noncomputable def atomic_loop_contract {p : Path a b} (s : Step p p) :
    Derivation₃ (.step s) (.refl p) :=
  .vcomp
    (connect_single_step_strict s (unit_self_step (p := p)))
    (unit_self_step_contract (p := p))

/-- Inverse atomic strict loops contract via `atomic_loop_contract`. -/
noncomputable def atomic_inv_loop_contract {p : Path a b} (s : Step p p) :
    Derivation₃ (.inv (.step s)) (.refl p) :=
  .vcomp
    (inv_congr₃ (atomic_loop_contract s))
    (to_normal_form_inv₃ (.refl p))

/-- Contract a forward atomic self-loop sitting at the head of a strict tail. -/
noncomputable def absorb_atomic_loop_head {p q : Path a b}
    (s : Step p p) (rest : Derivation₂ p q) :
    Derivation₃ (.vcomp (.step s) rest) rest :=
  .vcomp
    (Derivation₃.whiskerRight₃ (atomic_loop_contract s) rest)
    (.step (.vcomp_refl_left rest))

/-- Contract an inverse atomic self-loop sitting at the head of a strict tail. -/
noncomputable def absorb_atomic_inv_loop_head {p q : Path a b}
    (s : Step p p) (rest : Derivation₂ p q) :
    Derivation₃ (.vcomp (.inv (.step s)) rest) rest :=
  .vcomp
    (Derivation₃.whiskerRight₃ (atomic_inv_loop_contract s) rest)
    (.step (.vcomp_refl_left rest))

/-- Any adjacent forward/inverse atomic pair with the same endpoints cancels. -/
noncomputable def cancel_step_inv_pair {p q : Path a b} (s₁ s₂ : Step p q) :
    Derivation₃ (.vcomp (.step s₁) (.inv (.step s₂))) (.refl p) :=
  .vcomp
    (Derivation₃.vcomp_congr_right₃ (d₁ := .step s₁)
      (inv_congr₃ (connect_single_step_strict s₂ s₁)))
    (.step (.vcomp_inv_right (.step s₁)))

/-- Any adjacent inverse/forward atomic pair with the same endpoints cancels. -/
noncomputable def cancel_inv_step_pair {p q : Path a b} (s₁ s₂ : Step q p) :
    Derivation₃ (.vcomp (.inv (.step s₁)) (.step s₂)) (.refl p) :=
  .vcomp
    (Derivation₃.vcomp_congr_right₃ (d₁ := .inv (.step s₁))
      (connect_single_step_strict s₂ s₁))
    (.step (.vcomp_inv_left (.step s₁)))

/-- Contract a strict loop whose first two atomic fragments cancel immediately. -/
noncomputable def step_inv_head_loop_contract {p q : Path a b}
    (s₁ s₂ : Step p q) {rest : Derivation₂ p p}
    (hrest : Derivation₃ rest (.refl p)) :
    Derivation₃ (.vcomp (.step s₁) (.vcomp (.inv (.step s₂)) rest)) (.refl p) :=
  .vcomp
    (.inv (.step (.vcomp_assoc (.step s₁) (.inv (.step s₂)) rest)))
    (.vcomp
      (Derivation₃.whiskerRight₃ (cancel_step_inv_pair s₁ s₂) rest)
      (.vcomp
        (.step (.vcomp_refl_left rest))
        hrest))

/-- Contract a strict loop whose first two atomic fragments cancel immediately. -/
noncomputable def inv_step_head_loop_contract {p q : Path a b}
    (s₁ s₂ : Step q p) {rest : Derivation₂ p p}
    (hrest : Derivation₃ rest (.refl p)) :
    Derivation₃ (.vcomp (.inv (.step s₁)) (.vcomp (.step s₂) rest)) (.refl p) :=
  .vcomp
    (.inv (.step (.vcomp_assoc (.inv (.step s₁)) (.step s₂) rest)))
    (.vcomp
      (Derivation₃.whiskerRight₃ (cancel_inv_step_pair s₁ s₂) rest)
      (.vcomp
        (.step (.vcomp_refl_left rest))
        hrest))

/-- Contract a strict loop whose first three atomic fragments form a
    forward/inverse/forward triangle returning to the base path. -/
noncomputable def step_inv_step_triangle_loop_contract {p q r : Path a b}
    (s : Step p q) (t : Step r q) (u : Step r p)
    {rest : Derivation₂ p p}
    (hrest : Derivation₃ rest (.refl p)) :
    Derivation₃ (.vcomp (.step s) (.vcomp (.inv (.step t)) (.vcomp (.step u) rest))) (.refl p) :=
  let htriangle : Derivation₃ (.step t) (.vcomp (.step u) (.step s)) :=
    connect_step_to_cons_step_stepstar t u
      (rest := .step s) (st := StepStar.single s) rfl
  let hhead : Derivation₃ (.step s) (.vcomp (.inv (.step u)) (.step t)) :=
    connect_forward_to_cons_inv_forward_strict
      (d₁ := .step s) u (.inv htriangle)
  .vcomp
    (Derivation₃.whiskerRight₃ hhead
      (.vcomp (.inv (.step t)) (.vcomp (.step u) rest)))
    (.vcomp
      (.step (.vcomp_assoc (.inv (.step u)) (.step t)
        (.vcomp (.inv (.step t)) (.vcomp (.step u) rest))))
      (.vcomp
        (Derivation₃.whiskerLeft₃ (.inv (.step u))
          (.inv (.step (.vcomp_assoc (.step t) (.inv (.step t))
            (.vcomp (.step u) rest)))))
        (.vcomp
          (Derivation₃.whiskerLeft₃ (.inv (.step u))
            (Derivation₃.whiskerRight₃ (cancel_step_inv_pair t t)
              (.vcomp (.step u) rest)))
          (.vcomp
            (Derivation₃.whiskerLeft₃ (.inv (.step u))
              (.step (.vcomp_refl_left (.vcomp (.step u) rest))))
            (.vcomp
              (.inv (.step (.vcomp_assoc (.inv (.step u)) (.step u) rest)))
              (.vcomp
                (Derivation₃.whiskerRight₃ (cancel_inv_step_pair u u) rest)
                (.vcomp
                  (.step (.vcomp_refl_left rest))
                  hrest)))))))

/-- Special case of `step_inv_step_triangle_loop_contract` with no residual tail. -/
noncomputable def step_inv_step_triangle_contract {p q r : Path a b}
    (s : Step p q) (t : Step r q) (u : Step r p) :
    Derivation₃ (.vcomp (.step s) (.vcomp (.inv (.step t)) (.step u))) (.refl p) :=
  .vcomp
    (Derivation₃.whiskerLeft₃ (.step s)
      (Derivation₃.whiskerLeft₃ (.inv (.step t))
        (.inv (.step (.vcomp_refl_right (.step u))))))
    (step_inv_step_triangle_loop_contract s t u (.refl (.refl p)))

/-- Contract a strict loop whose first three atomic fragments form an
    inverse/inverse/forward triangle returning to the base path. -/
noncomputable def inv_inv_step_triangle_loop_contract {p q r : Path a b}
    (s : Step q p) (t : Step r q) (u : Step r p)
    {rest : Derivation₂ p p}
    (hrest : Derivation₃ rest (.refl p)) :
    Derivation₃ (.vcomp (.inv (.step s)) (.vcomp (.inv (.step t)) (.vcomp (.step u) rest)))
    (.refl p) :=
  let htriangle : Derivation₃ (.step u) (.vcomp (.step t) (.step s)) :=
    .inv (connect_cons_step_stepstar_to_step t u
      (rest := .step s) (st := StepStar.single s) rfl)
  .vcomp
    (.inv (.step (.vcomp_assoc (.inv (.step s)) (.inv (.step t))
      (.vcomp (.step u) rest))))
    (.vcomp
      (Derivation₃.whiskerLeft₃ (.vcomp (.inv (.step s)) (.inv (.step t)))
        (Derivation₃.whiskerRight₃ htriangle rest))
      (.vcomp
        (Derivation₃.whiskerLeft₃ (.vcomp (.inv (.step s)) (.inv (.step t)))
          (.step (.vcomp_assoc (.step t) (.step s) rest)))
        (.vcomp
          (.step (.vcomp_assoc (.inv (.step s)) (.inv (.step t))
            (.vcomp (.step t) (.vcomp (.step s) rest))))
          (.vcomp
            (Derivation₃.whiskerLeft₃ (.inv (.step s))
              (.inv (.step (.vcomp_assoc (.inv (.step t)) (.step t)
                (.vcomp (.step s) rest)))))
            (.vcomp
              (Derivation₃.whiskerLeft₃ (.inv (.step s))
                (Derivation₃.whiskerRight₃ (cancel_inv_step_pair t t)
                  (.vcomp (.step s) rest)))
              (.vcomp
                (Derivation₃.whiskerLeft₃ (.inv (.step s))
                  (.step (.vcomp_refl_left (.vcomp (.step s) rest))))
                (.vcomp
                  (.inv (.step (.vcomp_assoc (.inv (.step s)) (.step s) rest)))
                  (.vcomp
                    (Derivation₃.whiskerRight₃ (cancel_inv_step_pair s s) rest)
                    (.vcomp
                      (.step (.vcomp_refl_left rest))
                      hrest)))))))))

/-- Special case of `inv_inv_step_triangle_loop_contract` with no residual tail. -/
noncomputable def inv_inv_step_triangle_contract {p q r : Path a b}
    (s : Step q p) (t : Step r q) (u : Step r p) :
    Derivation₃ (.vcomp (.inv (.step s)) (.vcomp (.inv (.step t)) (.step u))) (.refl p) :=
  .vcomp
    (Derivation₃.whiskerLeft₃ (.inv (.step s))
      (Derivation₃.whiskerLeft₃ (.inv (.step t))
        (.inv (.step (.vcomp_refl_right (.step u))))))
    (inv_inv_step_triangle_loop_contract s t u (.refl (.refl p)))

/-- A two-step forward loop contracts by joining it to `unit_self_step`. -/
noncomputable def forward_loop_contract {p q : Path a b}
    (s₁ : Step p q) (s₂ : Step q p) :
    Derivation₃ (.vcomp (.step s₂) (.step s₁)) (.refl q) :=
  .vcomp
    (connect_cons_step_stepstar_to_step s₂ (unit_self_step (p := q))
      (rest := .step s₁) (st := StepStar.single s₁) rfl)
    (unit_self_step_contract (p := q))

/-- Structural connector between singleton strict forms with opposite signs. -/
noncomputable def connect_single_step_to_single_inv_strict {p q : Path a b}
    (s₁ : Step p q) (s₂ : Step q p) :
    Derivation₃ (.step s₁) (.inv (.step s₂)) :=
  .vcomp
    (connect_forward_to_cons_inv_forward_strict (d₁ := .step s₁) s₂
      (rest₂ := .refl q) (forward_loop_contract s₁ s₂))
    (.step (.vcomp_refl_right (.inv (.step s₂))))

/-- Symmetric form of `connect_single_step_to_single_inv_strict`. -/
noncomputable def connect_single_inv_to_single_step_strict {p q : Path a b}
    (s₁ : Step q p) (s₂ : Step p q) :
    Derivation₃ (.inv (.step s₁)) (.step s₂) :=
  .inv (connect_single_step_to_single_inv_strict s₂ s₁)

/-- Structural connector from a singleton forward step to a forward strict chain. -/
noncomputable def connect_single_step_to_forward_stepstar_strict {p q : Path a b}
    (s : Step p q) {d : Derivation₂ p q} (hd : StrictNormalForm d)
    {st : StepStar p q} (hst : derivation_to_stepstar? d = some st) :
    Derivation₃ (.step s) d := by
  cases d with
  | refl p =>
      exact atomic_loop_contract s
  | step t =>
      simpa using connect_single_step_strict s t
  | inv e =>
      simp [derivation_to_stepstar?] at hst
  | vcomp dL dR =>
      cases dL with
      | refl r =>
          have hfalse : False := by
            cases hd
          exact False.elim hfalse
      | step t =>
          cases hstR : derivation_to_stepstar? dR with
          | none =>
              simp [derivation_to_stepstar?, hstR] at hst
          | some stR =>
              simpa using
                (connect_step_to_cons_step_stepstar s t
                  (rest := dR) (st := stR) hstR)
      | inv dInner =>
          cases dInner with
          | refl r =>
              have hfalse : False := by
                cases hd
              exact False.elim hfalse
          | step t =>
              simp [derivation_to_stepstar?] at hst
          | inv dInner' =>
              have hfalse : False := by
                cases hd
              exact False.elim hfalse
          | vcomp dLL dLR =>
              have hfalse : False := by
                cases hd
              exact False.elim hfalse
      | vcomp dLL dLR =>
          have hfalse : False := by
            cases hd
          exact False.elim hfalse

/-- Any forward strict loop whose tail is a `StepStar` contracts constructively. -/
noncomputable def forward_stepstar_loop_contract {p q : Path a b}
    (s : Step p q) {rest : Derivation₂ q p} {st : StepStar q p}
    (hst : derivation_to_stepstar? rest = some st) :
    Derivation₃ (.vcomp (.step s) rest) (.refl p) :=
  .vcomp
    (connect_cons_step_stepstar_to_step s (unit_self_step (p := p))
      (rest := rest) (st := st) hst)
    (unit_self_step_contract (p := p))

/-- Any strict loop whose whole derivation is forward-only contracts constructively. -/
noncomputable def forward_strict_loop_contract {p : Path a b}
    (d : Derivation₂ p p) (hd : StrictNormalForm d)
    {st : StepStar p p} (hst : derivation_to_stepstar? d = some st) :
    Derivation₃ d (.refl p) := by
  cases d with
  | refl p =>
      exact .refl (.refl p)
  | step s =>
      exact atomic_loop_contract s
  | inv dInner =>
      simp [derivation_to_stepstar?] at hst
  | vcomp dL dR =>
      cases dL with
      | refl r =>
          have hfalse : False := by
            cases hd
          exact False.elim hfalse
      | step s =>
          cases hstR : derivation_to_stepstar? dR with
          | none =>
              simp [derivation_to_stepstar?, hstR] at hst
          | some stR =>
              simpa using
                (forward_stepstar_loop_contract s
                  (rest := dR) (st := stR) hstR)
      | inv dInner =>
          cases dInner with
          | step t =>
              simp [derivation_to_stepstar?] at hst
          | refl r =>
              have hfalse : False := by
                cases hd
              exact False.elim hfalse
          | inv dInner' =>
              have hfalse : False := by
                cases hd
              exact False.elim hfalse
          | vcomp dLL dLR =>
              have hfalse : False := by
                cases hd
              exact False.elim hfalse
      | vcomp dLL dLR =>
          have hfalse : False := by
            cases hd
          exact False.elim hfalse

/-- A strict loop with negative head and forward tail contracts constructively. -/
noncomputable def inv_forward_stepstar_loop_contract {p q : Path a b}
    (s : Step q p) {rest : Derivation₂ q p} (hrest : StrictNormalForm rest)
    {st : StepStar q p} (hst : derivation_to_stepstar? rest = some st) :
    Derivation₃ (.vcomp (.inv (.step s)) rest) (.refl p) :=
  let hstep : Derivation₃ (.step s) rest :=
    connect_single_step_to_forward_stepstar_strict s hrest hst
  let hmid : Derivation₃ (.vcomp (.step s) (.refl p)) rest :=
    .vcomp
      (.step (.vcomp_refl_right (.step s)))
      hstep
  connect_cons_inv_forward_to_forward_strict (d₂ := .refl p) s hmid

/-- Structural connector from a forward `StepStar` chain to a singleton inverse step. -/
noncomputable def connect_forward_stepstar_to_single_inv_strict {p q : Path a b}
    {d : Derivation₂ p q} {st : StepStar p q}
    (hst : derivation_to_stepstar? d = some st) (s : Step q p) :
    Derivation₃ d (.inv (.step s)) :=
  .vcomp
    (connect_forward_to_cons_inv_forward_strict (d₁ := d) s
      (rest₂ := .refl q)
      (forward_stepstar_loop_contract (s := s) (rest := d) (st := st) hst))
    (.step (.vcomp_refl_right (.inv (.step s))))

/-- Symmetric form of `connect_forward_stepstar_to_single_inv_strict`. -/
noncomputable def connect_single_inv_to_forward_stepstar_strict {p q : Path a b}
    (s : Step q p) {d : Derivation₂ p q} {st : StepStar p q}
    (hst : derivation_to_stepstar? d = some st) :
    Derivation₃ (.inv (.step s)) d :=
  .inv (connect_forward_stepstar_to_single_inv_strict hst s)

end Contractibility
end OmegaGroupoid
end Path
end ComputationalPaths
