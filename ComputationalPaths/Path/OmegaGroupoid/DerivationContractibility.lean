/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid.DerivationLoop

/-!
# Contractibility in dimension three

Any two parallel 2-cells are connected by a 3-cell (`contractibility₃`).
-/

namespace ComputationalPaths
namespace Path
namespace OmegaGroupoid

universe u
variable {A : Type u}

section Contractibility

variable {a b : A}

/-- Residual Prop-level connector used when strict shapes are not structurally alignable.

Atomic loops, mixed-sign singletons, single-step/forward-chain comparisons, and
recursively aligned positive-head strict chains are handled constructively.
When a strict comparison still fails to align, `connect_strict_structural_go`
first retries through normalized inverses.  `strict_transport₃` is now only the
final safety fallback for the remaining longer global strict-shape mismatches
where the current structural recursion still fails to reach a head-aligned or
forward-stepstar comparison before fuel runs out. -/
noncomputable def strict_transport₃ {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} : Derivation₃ d₁ d₂ :=
  .step (.rweq_transport (derivation₂_toEq_eq d₁ d₂))

/-- Fuel-based recursive structural connector on strict normal forms.

This eliminates the direct transport fallback for atomic loops, mixed-sign
singletons, aligned `cons_step` / `cons_inv` chains, and loop/comparison cases
whose forward tails can be interpreted as `StepStar`s.  Remaining unmatched
strict shapes are first rerouted through normalized inverses.  The
residual zero-fuel call to `strict_transport₃` is therefore now just the
catch-all safety case for the hardest global strict-shape comparisons under the
current recursion scheme. -/
noncomputable def connect_strict_structural_go {p q : Path a b} :
    Nat → (d₁ d₂ : Derivation₂ p q) →
    StrictNormalForm d₁ → StrictNormalForm d₂ → Derivation₃ d₁ d₂
  | 0, d₁, d₂, _, _ => strict_transport₃ (d₁ := d₁) (d₂ := d₂)
  | _fuel + 1, d₁, d₂, h₁, h₂ =>
      let viaInverse : {p q : Path a b} → (e₁ e₂ : Derivation₂ p q) → Derivation₃ e₁ e₂ :=
        fun e₁ e₂ =>
          let hInv : Derivation₃ (.inv e₁) (.inv e₂) :=
            .vcomp
              (to_normal_form_inv₃ e₁)
              (.vcomp
                (connect_strict_structural_go _fuel
                  (normalizeInv e₁)
                  (normalizeInv e₂)
                  (normalizeInv_is_strict e₁)
                  (normalizeInv_is_strict e₂))
                (.inv (to_normal_form_inv₃ e₂)))
          .vcomp
            (.inv (.step (.inv_inv e₁)))
            (.vcomp
              (inv_congr₃ hInv)
              (.step (.inv_inv e₂)))
      match d₁, d₂ with
      | .refl p, .refl _ =>
          .refl (.refl p)
      | .step s, .refl _ =>
          atomic_loop_contract s
      | .refl _, .step s =>
          .inv (atomic_loop_contract s)
      | .vcomp (.step s) rest, .refl _ =>
          by
            cases hst : derivation_to_stepstar? rest with
            | none =>
                exact viaInverse _ _
            | some st =>
                exact forward_stepstar_loop_contract s (st := st) hst
      | .refl _, .vcomp (.step s) rest =>
          by
            cases hst : derivation_to_stepstar? rest with
            | none =>
                exact viaInverse _ _
            | some st =>
                exact .inv (forward_stepstar_loop_contract s (st := st) hst)
      | .vcomp (.inv (.step s)) rest, .refl _ =>
          by
            cases hst : derivation_to_stepstar? rest with
            | none =>
                exact viaInverse _ _
            | some st =>
                exact inv_forward_stepstar_loop_contract s
                  (strict_tail_of_cons_inv h₁) (st := st) hst
      | .refl _, .vcomp (.inv (.step s)) rest =>
          by
            cases hst : derivation_to_stepstar? rest with
            | none =>
                exact viaInverse _ _
            | some st =>
                exact .inv (inv_forward_stepstar_loop_contract s
                  (strict_tail_of_cons_inv h₂) (st := st) hst)
      | .step s₁, .step s₂ =>
          by simpa using connect_single_step_strict s₁ s₂
      | .step s₁, .inv (.step s₂) =>
          connect_single_step_to_single_inv_strict s₁ s₂
      | .inv (.step s), .refl _ =>
          atomic_inv_loop_contract s
      | .refl _, .inv (.step s) =>
          .inv (atomic_inv_loop_contract s)
      | .inv (.step s₁), .step s₂ =>
          connect_single_inv_to_single_step_strict s₁ s₂
      | .inv (.step s₁), .inv (.step s₂) =>
          by simpa using connect_single_inv_strict s₁ s₂
      | .step s₁, .vcomp (.step s₂) rest₂ =>
          by
            cases hst₂ : derivation_to_stepstar? rest₂ with
            | none =>
                exact viaInverse _ _
            | some st₂ =>
                exact connect_step_to_cons_step_stepstar s₁ s₂
                  (st := st₂) hst₂
      | .vcomp (.step s₁) rest₁, .step s₂ =>
          by
            cases hst₁ : derivation_to_stepstar? rest₁ with
            | none =>
                exact viaInverse _ _
            | some st₁ =>
                exact connect_cons_step_stepstar_to_step s₁ s₂
                  (st := st₁) hst₁
      | .vcomp (q := m₁) (.step s₁) rest₁, .vcomp (q := m₂) (.step s₂) rest₂ =>
          by
            by_cases hm : m₁ = m₂
            · cases hm
              exact connect_cons_step_strict s₁ s₂
                (connect_strict_structural_go _fuel rest₁ rest₂
                  (strict_tail_of_cons_step h₁)
                  (strict_tail_of_cons_step h₂))
            ·
              cases hst₁ : derivation_to_stepstar? rest₁ with
              | none =>
                  exact viaInverse _ _
              | some st₁ =>
                  cases hst₂ : derivation_to_stepstar? rest₂ with
                  | none =>
                      exact viaInverse _ _
                  | some st₂ =>
                      exact connect_cons_step_stepstar_strict s₁ s₂
                        (st₁ := st₁) (st₂ := st₂) hst₁ hst₂
      | .inv (.step s₁), .vcomp (.inv (.step s₂)) rest₂ =>
          by
            let hmid :=
              connect_strict_structural_go _fuel
                (.vcomp (.step s₂) (.inv (.step s₁))) rest₂
                (strict_prepend_step s₂ h₁)
                (strict_tail_of_cons_inv h₂)
            exact connect_forward_to_cons_inv_forward_strict s₂ hmid
      | .vcomp (.inv (.step s₁)) rest₁, .inv (.step s₂) =>
          by
            let hmid :=
              connect_strict_structural_go _fuel
                (.vcomp (.step s₁) (.inv (.step s₂))) rest₁
                (strict_prepend_step s₁ h₂)
                (strict_tail_of_cons_inv h₁)
            exact connect_cons_inv_forward_to_forward_strict s₁ hmid
      | .vcomp (q := m₁) (.inv (.step s₁)) rest₁, .vcomp (q := m₂) (.inv (.step s₂)) rest₂ =>
          by
            by_cases hm : m₁ = m₂
            · cases hm
              exact connect_cons_inv_strict s₁ s₂
                (connect_strict_structural_go _fuel rest₁ rest₂
                  (strict_tail_of_cons_inv h₁)
                  (strict_tail_of_cons_inv h₂))
            ·
                let hmid :=
                  connect_strict_structural_go _fuel
                    (.vcomp (.step s₂) (.vcomp (.inv (.step s₁)) rest₁)) rest₂
                    (strict_prepend_step s₂ h₁)
                    (strict_tail_of_cons_inv h₂)
                exact connect_forward_to_cons_inv_forward_strict s₂ hmid
      | d₁, .vcomp (.inv (.step s₂)) rest₂ =>
          by
            let hmid :=
              connect_strict_structural_go _fuel
                (.vcomp (.step s₂) d₁) rest₂
                (strict_prepend_step s₂ h₁)
                (strict_tail_of_cons_inv h₂)
            exact connect_forward_to_cons_inv_forward_strict s₂ hmid
      | .vcomp (.inv (.step s₁)) rest₁, d₂ =>
          by
            let hmid :=
              connect_strict_structural_go _fuel
                (.vcomp (.step s₁) d₂) rest₁
                (strict_prepend_step s₁ h₂)
                (strict_tail_of_cons_inv h₁)
            exact connect_cons_inv_forward_to_forward_strict s₁ hmid
      | d₁, .inv (.step s₂) =>
          by
            cases hst₁ : derivation_to_stepstar? d₁ with
            | none =>
                exact viaInverse _ _
            | some st₁ =>
                exact connect_forward_stepstar_to_single_inv_strict hst₁ s₂
      | .inv (.step s₁), d₂ =>
          by
            cases hst₂ : derivation_to_stepstar? d₂ with
            | none =>
                exact viaInverse _ _
            | some st₂ =>
                exact connect_single_inv_to_forward_stepstar_strict s₁ hst₂
      | _, _ =>
          viaInverse _ _

/-- Recursive structural connector on strict normal forms.

This wrapper uses one extra unit of fuel beyond the combined derivation depths,
so even the depth-zero `refl`/`refl` case is handled structurally before the
safety fallback can fire. -/
noncomputable def connect_strict_structural {p q : Path a b}
    (d₁ d₂ : Derivation₂ p q)
    (h₁ : StrictNormalForm d₁) (h₂ : StrictNormalForm d₂) :
    Derivation₃ d₁ d₂ :=
  connect_strict_structural_go (d₁.depth + d₂.depth + 1) d₁ d₂ h₁ h₂

/-- Connector between normalized representatives. -/
noncomputable def connect_normalized {p q : Path a b}
    (n₁ n₂ : Derivation₂ p q) : Derivation₃ n₁ n₂ :=
  .vcomp (to_normal_form₃ n₁)
    (.vcomp (connect_strict_structural (normalizeDeriv n₁) (normalizeDeriv n₂)
        (normalize_is_strict n₁) (normalize_is_strict n₂))
      (.inv (to_normal_form₃ n₂)))

/-- Loop-specialized structural contraction on strict normal forms.

This local recursion handles atomic loops, inverse atomic loops, forward
`StepStar` tails, inverse-headed loops with forward tails, head-cancellable
mixed-sign loops in both orientations, and now also loops whose third atomic
fragment is an isolated forward or inverse self-loop that can be peeled away
constructively before recursing.  Before falling back to `strict_transport₃`,
both the recursive branch and the zero-fuel base case first retry the whole
loop itself and its inverse-normal form as forward `StepStar` chains,
contracting those constructively whenever possible. -/
noncomputable def strict_loop_via_inverse {p : Path a b}
    (e : Derivation₂ p p)
    (hInvNorm : Derivation₃ (normalizeInv e) (.refl p)) :
    Derivation₃ e (.refl p) :=
  let hInv : Derivation₃ (.inv e) (.refl p) :=
    .vcomp
      (to_normal_form_inv₃ e)
      hInvNorm
  .vcomp
    (.inv (.step (.inv_inv e)))
    (.vcomp
      (inv_congr₃ hInv)
      (to_normal_form_inv₃ (.refl p)))

/-- Contract a strict normal loop to the reflexive cell. The number is fuel for the recursion. -/
noncomputable def strict_loop_contract_go {p : Path a b} :
    Nat → (d : Derivation₂ p p) → StrictNormalForm d → Derivation₃ d (.refl p)
  | 0, d, hd =>
      match hst : derivation_to_stepstar? d with
      | some st =>
          forward_strict_loop_contract d hd (st := st) hst
      | none =>
          let invLoop : Derivation₂ p p := normalizeInv d
          let hInvStrict : StrictNormalForm invLoop := normalizeInv_is_strict d
          match hstInv : derivation_to_stepstar? invLoop with
          | some stInv =>
              strict_loop_via_inverse d
                (forward_strict_loop_contract invLoop hInvStrict (st := stInv) hstInv)
          | none =>
              strict_transport₃ (d₁ := d) (d₂ := .refl p)
  | _fuel + 1, d, hd =>
      match d with
      | .refl _ =>
          .refl (.refl p)
      | .step s =>
          atomic_loop_contract s
      | .inv (.step s) =>
          atomic_inv_loop_contract s
      | .vcomp (q := q) (.step s) rest =>
          by
            let fallback : Derivation₃ (.vcomp (.step s) rest) (.refl p) := by
              cases hst : derivation_to_stepstar? rest with
              | none =>
                  let loop : Derivation₂ p p := .vcomp (.step s) rest
                  let invLoop : Derivation₂ p p := normalizeInv loop
                  let hInvStrict : StrictNormalForm invLoop := normalizeInv_is_strict loop
                  cases hstInv : derivation_to_stepstar? invLoop with
                  | some stInv =>
                      exact strict_loop_via_inverse loop
                        (forward_strict_loop_contract invLoop hInvStrict
                          (st := stInv) hstInv)
                  | none =>
                      exact strict_loop_via_inverse loop
                        (strict_loop_contract_go _fuel invLoop hInvStrict)
              | some st =>
                  exact forward_stepstar_loop_contract s (st := st) hst
            cases rest with
            | inv dInner =>
                cases dInner with
                | step s₂ =>
                    exact cancel_step_inv_pair s s₂
                | _ =>
                    exact fallback
            | @vcomp _ r _ dL dR =>
                cases dL with
                | @inv _ _ dInner =>
                    cases dInner with
                    | step s₂ =>
                        by_cases hr : r = p
                        · subst r
                          let htail : StrictNormalForm (.vcomp (.inv (.step s₂)) dR) :=
                            strict_tail_of_cons_step hd
                          let hrest : Derivation₃ dR (.refl p) :=
                            strict_loop_contract_go _fuel dR (strict_tail_of_cons_inv htail)
                          exact step_inv_head_loop_contract s s₂ hrest
                        ·
                          by_cases hself : r = q
                          · subst hself
                            let h_inner : Derivation₃ (.vcomp (.inv (.step s₂)) dR) dR :=
                              absorb_atomic_inv_loop_head s₂ dR
                            let htail : StrictNormalForm (.vcomp (.inv (.step s₂)) dR) :=
                              strict_tail_of_cons_step hd
                            let hD_R : StrictNormalForm dR :=
                              strict_tail_of_cons_inv htail
                            let h_rec : Derivation₃ (.vcomp (.step s) dR) (.refl p) :=
                              strict_loop_contract_go _fuel (.vcomp (.step s) dR)
                                (StrictNormalForm.cons_step s hD_R)
                            exact .vcomp (Derivation₃.whiskerLeft₃ (.step s) h_inner) h_rec
                          ·
                            cases dR with
                            | step s₃ =>
                                exact step_inv_step_triangle_contract s s₂ s₃
                            | @vcomp _ m _ dHead dTail =>
                                cases dHead with
                                | step s₃ =>
                                    by_cases hm : m = p
                                    · subst m
                                      let hD_R : StrictNormalForm (.vcomp (.step s₃) dTail) :=
                                        strict_tail_of_cons_inv (strict_tail_of_cons_step hd)
                                      let hrest : Derivation₃ dTail (.refl p) :=
                                        strict_loop_contract_go _fuel dTail
                                          (strict_tail_of_cons_step hD_R)
                                      exact step_inv_step_triangle_loop_contract s s₂ s₃ hrest
                                    · by_cases hself₃ : m = r
                                      · subst hself₃
                                        let h_inner : Derivation₃ (.vcomp (.step s₃) dTail) dTail :=
                                          absorb_atomic_loop_head s₃ dTail
                                        let hRest : StrictNormalForm
                                            (.vcomp (.inv (.step s₂)) (.vcomp (.step s₃) dTail)) :=
                                          strict_tail_of_cons_step hd
                                        let hDR : StrictNormalForm (.vcomp (.step s₃) dTail) :=
                                          strict_tail_of_cons_inv hRest
                                        let hDTail : StrictNormalForm dTail :=
                                          strict_tail_of_cons_step hDR
                                        let loop' : Derivation₂ p p :=
                                          .vcomp (.step s) (.vcomp (.inv (.step s₂)) dTail)
                                        let hLoop : StrictNormalForm loop' :=
                                          strict_prepend_step s (strict_prepend_inv s₂ hDTail)
                                        let h_rec : Derivation₃ loop' (.refl p) :=
                                          strict_loop_contract_go _fuel loop' hLoop
                                        exact .vcomp
                                          (Derivation₃.whiskerLeft₃ (.step s)
                                            (Derivation₃.whiskerLeft₃ (.inv (.step s₂)) h_inner))
                                          h_rec
                                      · exact fallback
                                | @inv _ _ dInner =>
                                    cases dInner with
                                    | step s₃ =>
                                        by_cases hself₃ : m = r
                                        · subst hself₃
                                          let h_inner :
                                              Derivation₃ (.vcomp (.inv (.step s₃)) dTail) dTail :=
                                            absorb_atomic_inv_loop_head s₃ dTail
                                          let hRest : StrictNormalForm
                                              (.vcomp (.inv (.step s₂))
                                                (.vcomp (.inv (.step s₃)) dTail)) :=
                                            strict_tail_of_cons_step hd
                                          let hDR :
                                            StrictNormalForm (.vcomp (.inv (.step s₃)) dTail) :=
                                            strict_tail_of_cons_inv hRest
                                          let hDTail : StrictNormalForm dTail :=
                                            strict_tail_of_cons_inv hDR
                                          let loop' : Derivation₂ p p :=
                                            .vcomp (.step s) (.vcomp (.inv (.step s₂)) dTail)
                                          let hLoop : StrictNormalForm loop' :=
                                            strict_prepend_step s (strict_prepend_inv s₂ hDTail)
                                          let h_rec : Derivation₃ loop' (.refl p) :=
                                            strict_loop_contract_go _fuel loop' hLoop
                                          exact .vcomp
                                            (Derivation₃.whiskerLeft₃ (.step s)
                                              (Derivation₃.whiskerLeft₃ (.inv (.step s₂)) h_inner))
                                            h_rec
                                        · exact fallback
                                    | _ =>
                                        exact fallback
                                | _ =>
                                    exact fallback
                            | _ =>
                                exact fallback
                    | _ =>
                        exact fallback
                | step s₂ =>
                    by_cases hr : r = p
                    · subst r
                      let htail : StrictNormalForm (.vcomp (.step s₂) dR) :=
                        strict_tail_of_cons_step hd
                      let hrest : Derivation₃ dR (.refl p) :=
                        strict_loop_contract_go _fuel dR (strict_tail_of_cons_step htail)
                      exact
                        .vcomp
                          (.inv (.step (.vcomp_assoc (.step s) (.step s₂) dR)))
                          (.vcomp
                            (Derivation₃.whiskerRight₃
                              (forward_stepstar_loop_contract s (rest := .step s₂)
                                (st := StepStar.single s₂) rfl)
                              dR)
                            (.vcomp
                              (.step (.vcomp_refl_left dR))
                              hrest))
                    ·
                      -- s₂ : Step q r (forward step in rest)
                      -- When q = r (i.e., s₂ : Step q q is a forward self-loop),
                      -- contract (step s₂) → refl, absorb unit, recurse on (step s) · dR.
                      by_cases hself : q = r
                      · subst hself
                        let h_inner : Derivation₃ (.vcomp (.step s₂) dR) dR :=
                          absorb_atomic_loop_head s₂ dR
                        let htail : StrictNormalForm (.vcomp (.step s₂) dR) :=
                          strict_tail_of_cons_step hd
                        let hD_R : StrictNormalForm dR :=
                          strict_tail_of_cons_step htail
                        let h_rec : Derivation₃ (.vcomp (.step s) dR) (.refl p) :=
                          strict_loop_contract_go _fuel (.vcomp (.step s) dR)
                            (StrictNormalForm.cons_step s hD_R)
                        exact .vcomp (Derivation₃.whiskerLeft₃ (.step s) h_inner) h_rec
                      ·
                        cases dR with
                        | @vcomp _ m _ dHead dTail =>
                            cases dHead with
                            | step s₃ =>
                                by_cases hself₃ : m = r
                                · subst hself₃
                                  let h_inner : Derivation₃ (.vcomp (.step s₃) dTail) dTail :=
                                    absorb_atomic_loop_head s₃ dTail
                                  let hRest :
                                    StrictNormalForm (.vcomp (.step s₂)
                                      (.vcomp (.step s₃) dTail)) :=
                                    strict_tail_of_cons_step hd
                                  let hDR : StrictNormalForm (.vcomp (.step s₃) dTail) :=
                                    strict_tail_of_cons_step hRest
                                  let hDTail : StrictNormalForm dTail :=
                                    strict_tail_of_cons_step hDR
                                  let loop' : Derivation₂ p p :=
                                    .vcomp (.step s) (.vcomp (.step s₂) dTail)
                                  let hLoop : StrictNormalForm loop' :=
                                    strict_prepend_step s (strict_prepend_step s₂ hDTail)
                                  let h_rec : Derivation₃ loop' (.refl p) :=
                                    strict_loop_contract_go _fuel loop' hLoop
                                  exact .vcomp
                                    (Derivation₃.whiskerLeft₃ (.step s)
                                      (Derivation₃.whiskerLeft₃ (.step s₂) h_inner))
                                    h_rec
                                · exact fallback
                            | @inv _ _ dInner =>
                                cases dInner with
                                | step s₃ =>
                                    by_cases hself₃ : m = r
                                    · subst hself₃
                                      let h_inner :
                                          Derivation₃ (.vcomp (.inv (.step s₃)) dTail) dTail :=
                                        absorb_atomic_inv_loop_head s₃ dTail
                                      let hRest :
                                        StrictNormalForm (.vcomp (.step s₂)
                                          (.vcomp (.inv (.step s₃)) dTail)) :=
                                        strict_tail_of_cons_step hd
                                      let hDR : StrictNormalForm (.vcomp (.inv (.step s₃)) dTail) :=
                                        strict_tail_of_cons_step hRest
                                      let hDTail : StrictNormalForm dTail :=
                                        strict_tail_of_cons_inv hDR
                                      let loop' : Derivation₂ p p :=
                                        .vcomp (.step s) (.vcomp (.step s₂) dTail)
                                      let hLoop : StrictNormalForm loop' :=
                                        strict_prepend_step s (strict_prepend_step s₂ hDTail)
                                      let h_rec : Derivation₃ loop' (.refl p) :=
                                        strict_loop_contract_go _fuel loop' hLoop
                                      exact .vcomp
                                        (Derivation₃.whiskerLeft₃ (.step s)
                                          (Derivation₃.whiskerLeft₃ (.step s₂) h_inner))
                                        h_rec
                                    · exact fallback
                                | _ =>
                                    exact fallback
                            | _ =>
                                exact fallback
                        | _ =>
                            exact fallback
                | _ =>
                    exact fallback
            | _ =>
                exact fallback
      | .vcomp (q := q) (.inv (.step s)) rest =>
          by
            cases hst : derivation_to_stepstar? rest with
            | some st =>
                exact inv_forward_stepstar_loop_contract s
                  (strict_tail_of_cons_inv hd) (st := st) hst
            | none =>
                let fallback : Derivation₃ (.vcomp (.inv (.step s)) rest) (.refl p) := by
                  let loop : Derivation₂ p p := .vcomp (.inv (.step s)) rest
                  let invLoop : Derivation₂ p p := normalizeInv loop
                  let hInvStrict : StrictNormalForm invLoop := normalizeInv_is_strict loop
                  cases hstInv : derivation_to_stepstar? invLoop with
                  | some stInv =>
                      exact strict_loop_via_inverse loop
                        (forward_strict_loop_contract invLoop hInvStrict
                          (st := stInv) hstInv)
                  | none =>
                      exact strict_loop_via_inverse loop
                        (strict_loop_contract_go _fuel invLoop hInvStrict)
                cases rest with
                | @vcomp _ r _ dL dR =>
                    cases dL with
                    | step s₂ =>
                        by_cases hr : r = p
                        · subst r
                          let htail : StrictNormalForm (.vcomp (.step s₂) dR) :=
                            strict_tail_of_cons_inv hd
                          let hrest : Derivation₃ dR (.refl p) :=
                            strict_loop_contract_go _fuel dR (strict_tail_of_cons_step htail)
                          exact inv_step_head_loop_contract s s₂ hrest
                        ·
                          by_cases hself : q = r
                          · subst hself
                            let h_inner : Derivation₃ (.vcomp (.step s₂) dR) dR :=
                              absorb_atomic_loop_head s₂ dR
                            let htail : StrictNormalForm (.vcomp (.step s₂) dR) :=
                              strict_tail_of_cons_inv hd
                            let hD_R : StrictNormalForm dR :=
                              strict_tail_of_cons_step htail
                            let h_rec : Derivation₃ (.vcomp (.inv (.step s)) dR) (.refl p) :=
                              strict_loop_contract_go _fuel (.vcomp (.inv (.step s)) dR)
                                (StrictNormalForm.cons_inv s hD_R)
                            exact .vcomp
                              (Derivation₃.whiskerLeft₃ (.inv (.step s)) h_inner)
                              h_rec
                          ·
                            cases dR with
                            | @vcomp _ m _ dHead dTail =>
                                cases dHead with
                                | step s₃ =>
                                    by_cases hself₃ : m = r
                                    · subst hself₃
                                      let h_inner : Derivation₃ (.vcomp (.step s₃) dTail) dTail :=
                                        absorb_atomic_loop_head s₃ dTail
                                      let hRest :
                                        StrictNormalForm (.vcomp (.step s₂)
                                          (.vcomp (.step s₃) dTail)) :=
                                        strict_tail_of_cons_inv hd
                                      let hDR : StrictNormalForm (.vcomp (.step s₃) dTail) :=
                                        strict_tail_of_cons_step hRest
                                      let hDTail : StrictNormalForm dTail :=
                                        strict_tail_of_cons_step hDR
                                      let loop' : Derivation₂ p p :=
                                        .vcomp (.inv (.step s)) (.vcomp (.step s₂) dTail)
                                      let hLoop : StrictNormalForm loop' :=
                                        strict_prepend_inv s (strict_prepend_step s₂ hDTail)
                                      let h_rec : Derivation₃ loop' (.refl p) :=
                                        strict_loop_contract_go _fuel loop' hLoop
                                      exact .vcomp
                                        (Derivation₃.whiskerLeft₃ (.inv (.step s))
                                          (Derivation₃.whiskerLeft₃ (.step s₂) h_inner))
                                        h_rec
                                    · exact fallback
                                | @inv _ _ dInner =>
                                    cases dInner with
                                    | step s₃ =>
                                        by_cases hself₃ : m = r
                                        · subst hself₃
                                          let h_inner :
                                              Derivation₃ (.vcomp (.inv (.step s₃)) dTail) dTail :=
                                            absorb_atomic_inv_loop_head s₃ dTail
                                          let hRest :
                                            StrictNormalForm (.vcomp (.step s₂)
                                              (.vcomp (.inv (.step s₃)) dTail)) :=
                                            strict_tail_of_cons_inv hd
                                          let hDR :
                                            StrictNormalForm (.vcomp (.inv (.step s₃)) dTail) :=
                                            strict_tail_of_cons_step hRest
                                          let hDTail : StrictNormalForm dTail :=
                                            strict_tail_of_cons_inv hDR
                                          let loop' : Derivation₂ p p :=
                                            .vcomp (.inv (.step s)) (.vcomp (.step s₂) dTail)
                                          let hLoop : StrictNormalForm loop' :=
                                            strict_prepend_inv s (strict_prepend_step s₂ hDTail)
                                          let h_rec : Derivation₃ loop' (.refl p) :=
                                            strict_loop_contract_go _fuel loop' hLoop
                                          exact .vcomp
                                            (Derivation₃.whiskerLeft₃ (.inv (.step s))
                                              (Derivation₃.whiskerLeft₃ (.step s₂) h_inner))
                                            h_rec
                                        · exact fallback
                                    | _ =>
                                        exact fallback
                                | _ =>
                                    exact fallback
                            | _ =>
                                exact fallback
                    | @inv _ _ dInner =>
                        cases dInner with
                        | step s₂ =>
                            by_cases hr : r = p
                            · subst r
                              let htail : StrictNormalForm (.vcomp (.inv (.step s₂)) dR) :=
                                strict_tail_of_cons_inv hd
                              let hrest : Derivation₃ dR (.refl p) :=
                                strict_loop_contract_go _fuel dR (strict_tail_of_cons_inv htail)
                              let hpair :
                                  Derivation₃ (.vcomp (.inv (.step s)) (.inv (.step s₂)))
                                    (.refl p) :=
                                strict_loop_via_inverse
                                  (.vcomp (.inv (.step s)) (.inv (.step s₂)))
                                  (forward_stepstar_loop_contract s₂ (rest := .step s)
                                    (st := StepStar.single s) rfl)
                              exact
                                .vcomp
                                  (.inv (.step (.vcomp_assoc (.inv (.step s))
                                    (.inv (.step s₂)) dR)))
                                  (.vcomp
                                    (Derivation₃.whiskerRight₃ hpair dR)
                                    (.vcomp
                                      (.step (.vcomp_refl_left dR))
                                      hrest))
                            ·
                              by_cases hself : q = r
                              · subst hself
                                let h_inner : Derivation₃ (.vcomp (.inv (.step s₂)) dR) dR :=
                                  absorb_atomic_inv_loop_head s₂ dR
                                let htail : StrictNormalForm (.vcomp (.inv (.step s₂)) dR) :=
                                  strict_tail_of_cons_inv hd
                                let hD_R : StrictNormalForm dR :=
                                  strict_tail_of_cons_inv htail
                                let h_rec : Derivation₃ (.vcomp (.inv (.step s)) dR) (.refl p) :=
                                  strict_loop_contract_go _fuel (.vcomp (.inv (.step s)) dR)
                                    (StrictNormalForm.cons_inv s hD_R)
                                exact .vcomp
                                  (Derivation₃.whiskerLeft₃ (.inv (.step s)) h_inner)
                                  h_rec
                              ·
                                cases dR with
                                | step s₃ =>
                                    exact inv_inv_step_triangle_contract s s₂ s₃
                                | @vcomp _ m _ dHead dTail =>
                                    cases dHead with
                                    | step s₃ =>
                                        by_cases hm : m = p
                                        · subst m
                                          let hD_R : StrictNormalForm (.vcomp (.step s₃) dTail) :=
                                            strict_tail_of_cons_inv (strict_tail_of_cons_inv hd)
                                          let hrest : Derivation₃ dTail (.refl p) :=
                                            strict_loop_contract_go _fuel dTail
                                              (strict_tail_of_cons_step hD_R)
                                          exact inv_inv_step_triangle_loop_contract s s₂ s₃ hrest
                                        · by_cases hself₃ : m = r
                                          · subst hself₃
                                            let h_inner :
                                              Derivation₃ (.vcomp (.step s₃) dTail) dTail :=
                                              absorb_atomic_loop_head s₃ dTail
                                            let hRest : StrictNormalForm
                                                (.vcomp (.inv (.step s₂))
                                                  (.vcomp (.step s₃) dTail)) :=
                                              strict_tail_of_cons_inv hd
                                            let hDR : StrictNormalForm (.vcomp (.step s₃) dTail) :=
                                              strict_tail_of_cons_inv hRest
                                            let hDTail : StrictNormalForm dTail :=
                                              strict_tail_of_cons_step hDR
                                            let loop' : Derivation₂ p p :=
                                              .vcomp (.inv (.step s))
                                                (.vcomp (.inv (.step s₂)) dTail)
                                            let hLoop : StrictNormalForm loop' :=
                                              strict_prepend_inv s (strict_prepend_inv s₂ hDTail)
                                            let h_rec : Derivation₃ loop' (.refl p) :=
                                              strict_loop_contract_go _fuel loop' hLoop
                                            exact .vcomp
                                              (Derivation₃.whiskerLeft₃ (.inv (.step s))
                                                (Derivation₃.whiskerLeft₃
                                                  (.inv (.step s₂)) h_inner))
                                              h_rec
                                          · exact fallback
                                    | @inv _ _ dInner' =>
                                        cases dInner' with
                                        | step s₃ =>
                                            by_cases hself₃ : m = r
                                            · subst hself₃
                                              let h_inner :
                                                  Derivation₃ (.vcomp (.inv (.step s₃)) dTail)
                                                    dTail :=
                                                absorb_atomic_inv_loop_head s₃ dTail
                                              let hRest : StrictNormalForm
                                                  (.vcomp (.inv (.step s₂))
                                                    (.vcomp (.inv (.step s₃)) dTail)) :=
                                                strict_tail_of_cons_inv hd
                                              let hDR :
                                                StrictNormalForm (.vcomp (.inv (.step s₃)) dTail) :=
                                                strict_tail_of_cons_inv hRest
                                              let hDTail : StrictNormalForm dTail :=
                                                strict_tail_of_cons_inv hDR
                                              let loop' : Derivation₂ p p :=
                                                .vcomp (.inv (.step s))
                                                  (.vcomp (.inv (.step s₂)) dTail)
                                              let hLoop : StrictNormalForm loop' :=
                                                strict_prepend_inv s (strict_prepend_inv s₂ hDTail)
                                              let h_rec : Derivation₃ loop' (.refl p) :=
                                                strict_loop_contract_go _fuel loop' hLoop
                                              exact .vcomp
                                                (Derivation₃.whiskerLeft₃ (.inv (.step s))
                                                  (Derivation₃.whiskerLeft₃
                                                    (.inv (.step s₂)) h_inner))
                                                h_rec
                                            · exact fallback
                                        | _ =>
                                            exact fallback
                                    | _ =>
                                        exact fallback
                                | _ =>
                                    exact fallback
                        | _ =>
                            exact fallback
                    | _ =>
                        exact fallback
                | _ =>
                    exact fallback

/-- Wrapper for the loop-specialized structural contraction. -/
noncomputable def strict_loop_contract {p : Path a b}
    (d : Derivation₂ p p) (h : StrictNormalForm d) :
    Derivation₃ d (.refl p) :=
  strict_loop_contract_go (d.depth + 1) d h

/-- Reduced normal forms for 2-cells: strict shape plus loop rigidity. -/
def ReducedNormalForm {p q : Path a b} (d : Derivation₂ p q) : Prop :=
  StrictNormalForm d ∧ (p = q → HEq d (Derivation₂.refl p))

/-- Reduced loops are structurally the reflexive derivation. -/
theorem reduced_loop_is_refl
    {p : Path a b} {d : Derivation₂ p p}
    (h : ReducedNormalForm d) :
    d = .refl p :=
  eq_of_heq (h.2 rfl)

/-- Structural connector between reduced loops. -/
noncomputable def reduced_loop_connect
    {p : Path a b} {d₁ d₂ : Derivation₂ p p}
    (h₁ : ReducedNormalForm d₁) (h₂ : ReducedNormalForm d₂) :
    Derivation₃ d₁ d₂ := by
  rw [reduced_loop_is_refl h₁, reduced_loop_is_refl h₂]
  exact .refl (.refl p)

/-- Loop-only reduction used by `connect_strict` in the `p = q` branch. -/
noncomputable def reduce_loops {p : Path a b} (_d : Derivation₂ p p) : Derivation₂ p p :=
  .refl p

/-- `reduce_loops` always lands in reduced normal form. -/
theorem reduce_loops_is_reduced
    {p : Path a b} (d : Derivation₂ p p) :
    ReducedNormalForm (reduce_loops d) := by
  constructor
  · simpa [reduce_loops] using (StrictNormalForm.refl p)
  · intro hp
    cases hp
    rfl

/-- Bridge from any loop derivation to its `reduce_loops` representative. -/
noncomputable def to_reduce_loops₃
    {p : Path a b} (d : Derivation₂ p p) :
    Derivation₃ d (reduce_loops d) :=
  .vcomp
    (to_normal_form₃ d)
    (strict_loop_contract (normalizeDeriv d) (normalize_is_strict d))

/-- Loop contraction through `to_reduce_loops₃` (`normalizeDeriv` followed by
`strict_loop_contract`), which can fall back to `strict_transport₃`
(`MetaStep₃.rweq_transport`), matching `Normalizer.loop_contraction_via_connect`.

Once two parallel derivations are rewritten as the inverse loop `d₁ · d₂⁻¹`,
`contractibility₃` reduces the comparison to contracting that loop back to `refl`. -/
noncomputable def loop_contract_via_reduce
    {p : Path a b} (d : Derivation₂ p p) :
    Derivation₃ d (.refl p) := by
  simpa [reduce_loops] using (to_reduce_loops₃ d)

/-- In the non-loop case `p ≠ q`, a strict derivation `Derivation₂ p q` cannot be `refl p`. -/
theorem strict_nonloop_not_refl {p q : Path a b}
    (_hpq : p ≠ q) {d : Derivation₂ p q} (_h : StrictNormalForm d) :
    p ≠ q :=
  _hpq

/-- Non-loop connector: `refl` strict forms are impossible when endpoints differ. -/
noncomputable def connect_strict_nonloop {p q : Path a b}
    (_hpq : p ≠ q)
    {d₁ d₂ : Derivation₂ p q}
    (h₁ : StrictNormalForm d₁) (h₂ : StrictNormalForm d₂) :
    Derivation₃ d₁ d₂ := by
  exact connect_strict_structural d₁ d₂ h₁ h₂

/-- A 3-cell between any two strict normal forms with the same ends. -/
noncomputable def connect_strict {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q}
    (h₁ : StrictNormalForm d₁) (h₂ : StrictNormalForm d₂) :
    Derivation₃ d₁ d₂ := by
  by_cases hpq : p = q
  · cases hpq
    exact .vcomp
      (to_reduce_loops₃ d₁)
      (.vcomp
        (reduced_loop_connect
          (reduce_loops_is_reduced d₁)
          (reduce_loops_is_reduced d₂))
        (.inv (to_reduce_loops₃ d₂)))
  · exact connect_strict_nonloop hpq h₁ h₂

/-- The outputs of `normalize` on two parallel derivations are connected, via
`connect_strict`. -/
noncomputable def connect_normalize {p q : Path a b}
    (d₁ d₂ : Derivation₂ p q) :
    Derivation₃ (normalize d₁).1 (normalize d₂).1 :=
  connect_strict (normalize d₁).2 (normalize d₂).2

/- **Contractibility at Level 3**: any two parallel 2-cells are connected by a 3-cell.

The loop contraction in step 4 can end in the constructor
`MetaStep₃.rweq_transport`, through `strict_transport₃`.

## Mathematical Justification

We now make the comparison route explicit by isolating the inverse loop
`d₁ · d₂⁻¹`:

1. Expand `d₁` by a right unit.
2. Expand that unit into the inverse pair `d₂⁻¹ · d₂`.
3. Reassociate to expose the loop `(d₁ · d₂⁻¹) · d₂`.
4. Contract the loop `d₁ · d₂⁻¹` with `loop_contract_via_reduce`.
5. Absorb the remaining left unit on `d₂`.

This pushes the remaining hard constructivity boundary into the loop
contraction subproblem instead of comparing arbitrary non-loop strict forms
directly in the exported `contractibility₃`. -/
/-- Bridge from any 2-cell to the derivation component of `normalize`. -/
noncomputable def to_core_normal_form₃ {p q : Path a b}
    (d : Derivation₂ p q) : Derivation₃ d (normalize d).1 := by
  simpa [normalize_val] using (to_normal_form₃ d)

/-- A 3-cell between any two parallel 2-cells. -/
noncomputable def contractibility₃ {p q : Path a b}
    (d₁ d₂ : Derivation₂ p q) : Derivation₃ d₁ d₂ := by
  let loop : Derivation₂ p p := .vcomp d₁ (.inv d₂)
  exact
    .vcomp
      (.inv (.step (.vcomp_refl_right d₁)))
      (.vcomp
        (Derivation₃.whiskerLeft₃ d₁
          (.inv (.step (.vcomp_inv_left d₂))))
        (.vcomp
          (.inv (.step (.vcomp_assoc d₁ (.inv d₂) d₂)))
          (.vcomp
            (Derivation₃.whiskerRight₃ (loop_contract_via_reduce loop) d₂)
            (.step (.vcomp_refl_left d₂)))))

/-- Bridge from any 2-cell to its strict normal-form representative. -/
noncomputable def to_strict_normal_form₃ {p q : Path a b}
    (d : Derivation₂ p q) : Derivation₃ d (strict_normalize d) :=
  contractibility₃ d (strict_normalize d)

/-- **Loop contraction**: any derivation `d : Derivation₂ p p` from a path to itself is
joined to `refl p` by a 3-cell.

This is the loop-only branch underlying `contractibility₃`.  It plays no part in the
fundamental group: a quotient of loops only asks whether a derivation between two
loops exists, and by `contractibility₂` one always does. -/
noncomputable def loop_contract {p : Path a b} (d : Derivation₂ p p) :
    Derivation₃ d (.refl p) :=
  loop_contract_via_reduce d

end Contractibility
end OmegaGroupoid
end Path
end ComputationalPaths
