/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Rewrite.DiamondProperties

/-!
# Confluence Variations for Computational Paths

This module develops variations on confluence for an abstract relation: ground
confluence, confluence modulo an equivalence, commutation of two relations, and
deterministic systems.  The reflexive-transitive closure `RTC'`, `Confluent`,
`LocallyConfluent` and `IsNF` come from `Rewrite/DiamondProperties.lean`, which
also has Newman's lemma.

## Main results

- `ground_confluent_of_unique_nf`: a normal form function gives ground confluence
- `confluent_modulo_id_iff`: confluence modulo equality is confluence
- `commute1_strip`, `commute1_imp_strong`: one-step commutation gives many-step
  commutation
- `hindley_rosen`: the union of two confluent relations that commute is confluent
- `det_confluent`: a deterministic system is confluent
- `r_peaks_s_joinable`: peaks of a subrelation of a confluent relation can be joined

## References

- Huet, "Confluent Reductions" (1980)
- Jouannaud & Kirchner, "Completion of a Set of Rules Modulo" (1986)
- Terese, "Term Rewriting Systems" (2003), Chapters 1, 2, 14
-/

namespace ComputationalPaths.Path.Rewrite.ConfluenceVariations

open ComputationalPaths.Path
open ComputationalPaths.Path.Rewrite.DiamondProperties

universe u

/-! ## Ground Confluence -/

section GroundConfluence

variable {α : Type u} {R : α → α → Prop}

/-- Ground confluence: confluence restricted to a subset. -/
noncomputable def GroundConfluent (P : α → Prop) : Prop :=
  ∀ a b c, P a → RTC' R a b → RTC' R a c → ∃ d, RTC' R b d ∧ RTC' R c d

/-- Full confluence implies ground confluence for any predicate. -/
theorem confluent_imp_ground (hC : Confluent R) (P : α → Prop) :
    GroundConfluent (R := R) P :=
  fun a b c _ hab hac => hC a b c hab hac

/-- Ground confluence is monotone. -/
theorem ground_confluent_mono {P Q : α → Prop} (hPQ : ∀ a, Q a → P a)
    (hP : GroundConfluent (R := R) P) : GroundConfluent (R := R) Q :=
  fun a b c hqa => hP a b c (hPQ a hqa)

/-- Ground confluence with a unique normal form function. -/
theorem ground_confluent_of_unique_nf {P : α → Prop}
    (nf : α → α)
    (hnf_reach : ∀ a, P a → RTC' R a (nf a))
    (hnf_preserved : ∀ a b, P a → R a b → P b)
    (hnf_eq : ∀ a b, P a → RTC' R a b → nf a = nf b) :
    GroundConfluent (R := R) P := by
  intro a b c hpa hab hac
  -- Show P is preserved by RTC
  have rtc_pres : ∀ x y, P x → RTC' R x y → P y := by
    intro x y hpx hxy; induction hxy with
    | refl' => exact hpx
    | step s _ ih => exact ih (hnf_preserved _ _ hpx s)
  have hpb := rtc_pres a b hpa hab
  have hpc := rtc_pres a c hpa hac
  have heq : nf b = nf c := by rw [← hnf_eq a b hpa hab, ← hnf_eq a c hpa hac]
  exact ⟨nf b, hnf_reach b hpb, heq ▸ hnf_reach c hpc⟩

end GroundConfluence

/-! ## Confluence Modulo an Equivalence Relation -/

section ConfluenceModulo

variable {α : Type u}

/-- Reflexive-transitive-symmetric closure. -/
inductive EquivClosure (E : α → α → Prop) : α → α → Prop
  | refl_ec (a : α) : EquivClosure E a a
  | step_fwd {a b c : α} : E a b → EquivClosure E b c → EquivClosure E a c
  | step_bwd {a b c : α} : E b a → EquivClosure E b c → EquivClosure E a c

namespace EquivClosure

variable {E : α → α → Prop}

theorem trans_ec {a b c : α} (h₁ : EquivClosure E a b) (h₂ : EquivClosure E b c) :
    EquivClosure E a c := by
  induction h₁ with
  | refl_ec => exact h₂
  | step_fwd s _ ih => exact .step_fwd s (ih h₂)
  | step_bwd s _ ih => exact .step_bwd s (ih h₂)

theorem symm_ec {a b : α} (h : EquivClosure E a b) : EquivClosure E b a := by
  induction h with
  | refl_ec => exact .refl_ec _
  | step_fwd s _ ih => exact ih.trans_ec (.step_bwd s (.refl_ec _))
  | step_bwd s _ ih => exact ih.trans_ec (.step_fwd s (.refl_ec _))

end EquivClosure

variable (R E : α → α → Prop)

/-- Confluence modulo E: peaks can be closed up to E-equivalence. -/
noncomputable def ConfluentModulo : Prop :=
  ∀ a b c, RTC' R a b → RTC' R a c →
    ∃ b' c', RTC' R b b' ∧ RTC' R c c' ∧ EquivClosure E b' c'

/-- Standard confluence implies confluence modulo any E. -/
theorem confluent_imp_confluent_modulo (hC : Confluent R) :
    ConfluentModulo R E := by
  intro a b c hab hac
  obtain ⟨d, hbd, hcd⟩ := hC a b c hab hac
  exact ⟨d, d, hbd, hcd, .refl_ec d⟩

/-- Confluence modulo identity is just confluence. -/
theorem confluent_modulo_id_iff :
    ConfluentModulo R (fun a b => a = b) ↔ Confluent R := by
  constructor
  · intro h a b c hab hac
    obtain ⟨b', c', hbb', hcc', hbc'⟩ := h a b c hab hac
    suffices b' = c' by subst this; exact ⟨b', hbb', hcc'⟩
    clear h hab hac hbb' hcc' a b c
    induction hbc' with
    | refl_ec => rfl
    | step_fwd s _ ih => exact s.trans ih
    | step_bwd s _ ih => exact s.symm.trans ih
  · exact confluent_imp_confluent_modulo R _

/-- Confluence modulo is monotone in E. -/
theorem confluent_modulo_mono {E₁ E₂ : α → α → Prop}
    (hle : ∀ a b, E₁ a b → E₂ a b)
    (h : ConfluentModulo R E₁) : ConfluentModulo R E₂ := by
  intro a b c hab hac
  obtain ⟨b', c', hbb', hcc', hbc'⟩ := h a b c hab hac
  refine ⟨b', c', hbb', hcc', ?_⟩
  clear h hab hac hbb' hcc' a b c
  induction hbc' with
  | refl_ec => exact .refl_ec _
  | step_fwd s _ ih => exact .step_fwd (hle _ _ s) ih
  | step_bwd s _ ih => exact .step_bwd (hle _ _ s) ih

end ConfluenceModulo

/-! ## Deterministic Systems -/

section Deterministic

variable {α : Type u}

/-- A deterministic step function. -/
noncomputable def DetStep (step : α → Option α) (a b : α) : Prop := step a = some b

/-- Deterministic steps are functional. -/
theorem det_functional {step : α → Option α} {a b c : α}
    (hb : DetStep step a b) (hc : DetStep step a c) : b = c := by
  simp [DetStep] at hb hc; rw [hb] at hc; exact Option.some.inj hc

/-- Two one-step reducts of the same element are joined by a computational path. -/
noncomputable def det_functional_path {step : α → Option α} {a b c : α}
    (hb : DetStep step a b) (hc : DetStep step a c) : Path b c :=
  Path.stepChain (det_functional hb hc)

/-- A deterministic relation is confluent. -/
theorem det_confluent (step : α → Option α) : Confluent (DetStep step) := by
  intro a b c hab hac
  induction hab with
  | refl' => exact ⟨c, hac, .refl' c⟩
  | @step a' x b' hax hxb ih =>
    induction hac with
    | refl' => exact ⟨b', .refl' b', .step hax hxb⟩
    | @step _ y _ hay hyc _ =>
      have hxy := det_functional hax hay; subst hxy
      exact ih hyc

/-- A deterministic relation is locally confluent. -/
theorem det_locally_confluent (step : α → Option α) : LocallyConfluent (DetStep step) := by
  intro a b c hb hc
  have := det_functional hb hc; subst this
  exact ⟨b, .refl' b, .refl' b⟩

end Deterministic

/-! ## Commutation of Relations -/

section Commutation

variable {α : Type u} {R S : α → α → Prop}

/-- Single-step commutation. -/
noncomputable def Commute1 : Prop :=
  ∀ a b c, R a b → S a c → ∃ d, S b d ∧ R c d

/-- Multi-step commutation. -/
noncomputable def StrongCommute : Prop :=
  ∀ a b c, RTC' R a b → RTC' S a c → ∃ d, RTC' S b d ∧ RTC' R c d

/-- Strip lemma for commutation: single R-step vs multi S-step. -/
theorem commute1_strip (hC : Commute1 (R := R) (S := S))
    {a b c : α} (hab : R a b) (hac : RTC' S a c) :
    ∃ d, RTC' S b d ∧ R c d := by
  induction hac generalizing b with
  | refl' => exact ⟨b, .refl' b, hab⟩
  | @step _ x _ hax _ ih =>
    obtain ⟨y, hby, hxy⟩ := hC _ _ _ hab hax
    obtain ⟨d, hyd, hcd⟩ := ih hxy
    exact ⟨d, .step hby hyd, hcd⟩

/-- Single-step commutation implies multi-step commutation. -/
theorem commute1_imp_strong (hC : Commute1 (R := R) (S := S)) :
    StrongCommute (R := R) (S := S) := by
  intro a b c hab hac
  induction hab generalizing c with
  | refl' => exact ⟨c, hac, .refl' c⟩
  | @step _ x _ hax _ ih =>
    obtain ⟨d₀, hxd₀, hcd₀⟩ := commute1_strip hC hax hac
    obtain ⟨d₁, hbd₁, hd₀d₁⟩ := ih _ hxd₀
    exact ⟨d₁, hbd₁, (RTC'.single' hcd₀).trans' hd₀d₁⟩

/-- Symmetric commutation. -/
theorem commute1_symm (hC : Commute1 (R := R) (S := S)) :
    Commute1 (R := S) (S := R) := by
  intro a b c hab hac
  obtain ⟨d, hcd, hbd⟩ := hC a c b hac hab
  exact ⟨d, hbd, hcd⟩

end Commutation

/-! ## The Hindley-Rosen lemma -/

section HindleyRosen

variable {α : Type u} {R S : α → α → Prop}

/-- Hindley-Rosen: if `R` and `S` are confluent and commute, their union is confluent. -/
theorem hindley_rosen (hR : Confluent R) (hS : Confluent S)
    (hC : StrongCommute (R := R) (S := S)) :
    Confluent (fun a b => R a b ∨ S a b) := by
  -- Many steps of one relation at a time have the diamond property.
  let T : α → α → Prop := fun a b => RTC' R a b ∨ RTC' S a b
  have hD : Diamond T := by
    rintro a b c (hab | hab) (hac | hac)
    · obtain ⟨d, hbd, hcd⟩ := hR a b c hab hac
      exact ⟨d, .inl hbd, .inl hcd⟩
    · obtain ⟨d, hbd, hcd⟩ := hC a b c hab hac
      exact ⟨d, .inr hbd, .inl hcd⟩
    · obtain ⟨d, hcd, hbd⟩ := hC a c b hac hab
      exact ⟨d, .inl hbd, .inr hcd⟩
    · obtain ⟨d, hbd, hcd⟩ := hS a b c hab hac
      exact ⟨d, .inr hbd, .inr hcd⟩
  have into : ∀ {a b}, RTC' (fun a b => R a b ∨ S a b) a b → RTC' T a b := by
    intro a b h
    induction h with
    | refl' => exact .refl' _
    | step s _ ih => exact .step (s.imp RTC'.single' RTC'.single') ih
  have back : ∀ {a b}, RTC' T a b → RTC' (fun a b => R a b ∨ S a b) a b := by
    intro a b h
    induction h with
    | refl' => exact .refl' _
    | step s _ ih =>
      refine RTC'.trans' ?_ ih
      rcases s with s | s
      · exact RTC'.lift (S := fun a b => R a b ∨ S a b) id (fun _ _ h => Or.inl h) s
      · exact RTC'.lift (S := fun a b => R a b ∨ S a b) id (fun _ _ h => Or.inr h) s
  intro a b c hab hac
  obtain ⟨d, hbd, hcd⟩ := diamond_imp_confluence hD a b c (into hab) (into hac)
  exact ⟨d, back hbd, back hcd⟩

/-- One-step commutation is enough for the commutation hypothesis. -/
theorem hindley_rosen_of_commute1 (hR : Confluent R) (hS : Confluent S)
    (hC : Commute1 (R := R) (S := S)) : Confluent (fun a b => R a b ∨ S a b) :=
  hindley_rosen hR hS (commute1_imp_strong hC)

end HindleyRosen

/-! ## Subset Relations -/

section Subset

variable {α : Type u} {R S : α → α → Prop}

/-- R-peaks are S-joinable when R ⊆ S and S is confluent. -/
theorem r_peaks_s_joinable (hRS : ∀ a b, R a b → S a b)
    (hS : Confluent S) {a b c : α}
    (hab : RTC' R a b) (hac : RTC' R a c) :
    ∃ d, RTC' S b d ∧ RTC' S c d := by
  have liftR : ∀ {x y}, RTC' R x y → RTC' S x y := by
    intro x y h; induction h with
    | refl' => exact .refl' _
    | step s _ ih => exact .step (hRS _ _ s) ih
  exact hS a b c (liftR hab) (liftR hac)

/-- RTC of a subrelation embeds into RTC of the superrelation. -/
theorem rtc_mono {a b : α} (hRS : ∀ x y, R x y → S x y) (h : RTC' R a b) :
    RTC' S a b := by
  induction h with
  | refl' => exact .refl' _
  | step s _ ih => exact .step (hRS _ _ s) ih

end Subset

end ComputationalPaths.Path.Rewrite.ConfluenceVariations
