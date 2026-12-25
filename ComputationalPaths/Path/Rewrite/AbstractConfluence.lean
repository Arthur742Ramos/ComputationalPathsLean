/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.TraceCollapse

/-!
# Abstract confluence: Newman, Diamond, Church-Rosser, Word Problem

The abstract definitions and their specialization to `Step` are in the namespace
`ComputationalPaths.Confluence`. The namespace `ComputationalPaths.Rewriting.AbstractConfluence`
restates Newman's and the diamond lemma and adds the word problem for confluent systems with a
normalisation function.

## Main Results

- `RTC`, `Confluent`, `LocallyConfluent`, `Diamond` — abstract ARS definitions
- `newman_lemma` — Newman's Lemma: WF + local confluence ⟹ confluence
- `diamond_lemma_terminating` — Diamond Lemma for terminating systems
- `church_rosser_rweq` — Church-Rosser: confluence ⟹ RwEq has common reduct
- `eq_closure_same_nf` — Word Problem: equivalent terms have same normal form
- `path_word_problem_toEq` — Path-level: normalisation decides toEq equality
- All proofs use Path / Step / Rw / RwEq. No sorry / admit.
-/

namespace ComputationalPaths
namespace Confluence

open ComputationalPaths
open ComputationalPaths.Path

universe u

/-! ## Abstract confluence infrastructure -/

/-- The reflexive-transitive closure of a relation. -/
inductive RTC {α : Type u} (R : α → α → Prop) : α → α → Prop
  | refl (a : α) : RTC R a a
  | step {a b c : α} : R a b → RTC R b c → RTC R a c

namespace RTC

variable {α : Type u} {R : α → α → Prop}

theorem single {a b : α} (h : R a b) : RTC R a b :=
  RTC.step h (RTC.refl b)

theorem trans {a b c : α} (h₁ : RTC R a b) (h₂ : RTC R b c) : RTC R a c := by
  induction h₁ with
  | refl _ =>
      exact h₂
  | step hab hbc ih =>
      exact RTC.step hab (ih h₂)

theorem snoc {a b c : α} (h₁ : RTC R a b) (h₂ : R b c) : RTC R a c := by
  induction h₁ with
  | refl _ =>
      exact RTC.step h₂ (RTC.refl c)
  | step hab hbc ih =>
      exact RTC.step hab (ih h₂)

theorem cases_head {a b : α} (h : RTC R a b) :
    a = b ∨ ∃ c, R a c ∧ RTC R c b := by
  cases h with
  | refl _ =>
      left
      rfl
  | step hab hbc =>
      right
      exact ⟨_, hab, hbc⟩

end RTC

/-- Every one-step peak can be joined by finitely many steps. -/
noncomputable def LocallyConfluent {α : Type u} (R : α → α → Prop) : Prop :=
  ∀ a b c, R a b → R a c → ∃ d, RTC R b d ∧ RTC R c d

/-- Every peak of finitely many steps can be joined. -/
noncomputable def Confluent {α : Type u} (R : α → α → Prop) : Prop :=
  ∀ a b c, RTC R a b → RTC R a c → ∃ d, RTC R b d ∧ RTC R c d

/-- Every one-step peak can be joined by one step on each side. -/
noncomputable def Diamond {α : Type u} (R : α → α → Prop) : Prop :=
  ∀ a b c, R a b → R a c → ∃ d, R b d ∧ R c d

theorem newman_lemma {α : Type u} {R : α → α → Prop}
    (wf : WellFounded (fun y x => R x y))
    (hLocal : LocallyConfluent R) :
    Confluent R := by
  intro a
  induction a using wf.induction with
  | _ a ih =>
      intro b c hab hac
      rcases RTC.cases_head hab with rfl | ⟨a₁, ha₁, h₁b⟩
      · exact ⟨c, hac, RTC.refl c⟩
      · rcases RTC.cases_head hac with rfl | ⟨a₂, ha₂, h₂c⟩
        · exact ⟨b, RTC.refl b, RTC.step ha₁ h₁b⟩
        · obtain ⟨d₀, h₁d₀, h₂d₀⟩ := hLocal a a₁ a₂ ha₁ ha₂
          obtain ⟨d₁, hbd₁, hd₀d₁⟩ := ih a₁ ha₁ b d₀ h₁b h₁d₀
          obtain ⟨d₂, hcd₂, hd₁d₂⟩ := ih a₂ ha₂ c d₁ h₂c (RTC.trans h₂d₀ hd₀d₁)
          exact ⟨d₂, RTC.trans hbd₁ hd₁d₂, hcd₂⟩

theorem diamond_lemma_terminating {α : Type u} {R : α → α → Prop}
    (wf : WellFounded (fun y x => R x y))
    (hDiamond : Diamond R) :
    Confluent R := by
  have hLocal : LocallyConfluent R := by
    intro a b c hab hac
    obtain ⟨d, hbd, hcd⟩ := hDiamond a b c hab hac
    exact ⟨d, RTC.single hbd, RTC.single hcd⟩
  exact newman_lemma wf hLocal

/-! ## Path-level specialization for computational paths -/

section PathLayer

variable {A : Type u} {a b : A}

/-- One rewrite step between paths, as a relation in `Prop`. -/
abbrev StepRel : Path a b → Path a b → Prop :=
  fun p q => Nonempty (Path.Step p q)

theorem rtc_of_rw {p q : Path a b} (h : Rw p q) :
    RTC (StepRel (A := A) (a := a) (b := b)) p q := by
  induction h with
  | refl =>
      exact RTC.refl _
  | tail _ h₂ ih =>
      exact RTC.snoc ih ⟨h₂⟩

theorem rw_of_rtc {p q : Path a b}
    (h : RTC (StepRel (A := A) (a := a) (b := b)) p q) :
    Rw p q := by
  induction h with
  | refl =>
      exact Rw.refl _
  | step hpq _ ih =>
      rcases hpq with ⟨hpq⟩
      exact rw_trans (Rw.tail (Rw.refl _) hpq) ih

/-- Every peak of two `Step`s can be joined by `Rw`. -/
noncomputable def StepLocallyConfluent : Prop :=
  ∀ p q r : Path a b, StepRel (A := A) (a := a) (b := b) p q →
    StepRel (A := A) (a := a) (b := b) p r → ∃ m, Rw q m ∧ Rw r m

/-- Every peak of two `Rw`s can be joined by `Rw`. -/
noncomputable def StepConfluent : Prop :=
  ∀ p q r : Path a b, Rw p q → Rw p r → ∃ m, Rw q m ∧ Rw r m

/-- Newman's lemma for `Step` on raw paths.  The hypothesis `wf` is false as soon
as a path from `a` to `b` exists, by
`QuotientPathInduction.step_not_wellFounded`, so use this on other relations or
on abstract expressions. -/
theorem step_newman_lemma
    (wf : WellFounded (fun y x : Path a b => Nonempty (Path.Step x y)))
    (hLocal : StepLocallyConfluent (A := A) (a := a) (b := b)) :
    StepConfluent (A := A) (a := a) (b := b) := by
  have hLocalRTC : LocallyConfluent (StepRel (A := A) (a := a) (b := b)) := by
    intro p q r hpq hpr
    rcases hLocal p q r hpq hpr with ⟨m, hqm, hrm⟩
    exact ⟨m, rtc_of_rw hqm, rtc_of_rw hrm⟩
  have hConfRTC :
      Confluent (StepRel (A := A) (a := a) (b := b)) :=
    newman_lemma wf hLocalRTC
  intro p q r hpq hpr
  rcases hConfRTC p q r (rtc_of_rw hpq) (rtc_of_rw hpr) with ⟨m, hqm, hrm⟩
  exact ⟨m, rw_of_rtc hqm, rw_of_rtc hrm⟩

theorem church_rosser_rweq
    (hConf : StepConfluent (A := A) (a := a) (b := b))
    {p q : Path a b} (h : RwEq p q) :
    ∃ m, Rw p m ∧ Rw q m := by
  induction h with
  | refl =>
      exact ⟨_, Rw.refl _, Rw.refl _⟩
  | step hpq =>
      exact ⟨_, Rw.tail (Rw.refl _) hpq, Rw.refl _⟩
  | symm _ ih =>
      rcases ih with ⟨m, hpm, hqm⟩
      exact ⟨m, hqm, hpm⟩
  | trans _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨m₁, hpm₁, hqm₁⟩
      rcases ih₂ with ⟨m₂, hqm₂, hrm₂⟩
      rcases hConf _ _ _ hqm₁ hqm₂ with ⟨m, hm₁m, hm₂m⟩
      exact ⟨m, rw_trans hpm₁ hm₁m, rw_trans hrm₂ hm₂m⟩

end PathLayer

end Confluence
end ComputationalPaths

namespace ComputationalPaths
namespace Rewriting
namespace AbstractConfluence

open ComputationalPaths.Confluence
open ComputationalPaths.Path

universe u

/-! ## Re-export core definitions -/

/-- Newman's Lemma (re-export): well-founded + locally confluent ⟹ confluent -/
theorem newmans_lemma {α : Type u} {R : α → α → Prop}
    (wf : WellFounded (fun y x => R x y))
    (hlc : LocallyConfluent R) :
    Confluent R :=
  newman_lemma wf hlc

/-- Diamond Lemma (re-export): well-founded + diamond ⟹ confluent -/
theorem diamond_lemma {α : Type u} {R : α → α → Prop}
    (wf : WellFounded (fun y x => R x y))
    (hd : Diamond R) :
    Confluent R :=
  diamond_lemma_terminating wf hd

/-! ## Word Problem decidability for terminating confluent systems -/

/-- A normalisation function: given a term, computes its normal form
    together with a proof of reduction. -/
structure NormalisationFn {α : Type u} (R : α → α → Prop) where
  nf : α → α
  reduces : ∀ a, RTC R a (nf a)
  is_nf : ∀ a b, ¬ R (nf a) b

/-- The symmetric-transitive closure (equational theory). -/
inductive EqClosure {α : Type u} (R : α → α → Prop) : α → α → Prop
  | fwd {a b} : R a b → EqClosure R a b
  | bwd {a b} : R b a → EqClosure R a b
  | refl (a) : EqClosure R a a
  | trans {a b c} : EqClosure R a b → EqClosure R b c → EqClosure R a c

private theorem rtc_nf_eq {α : Type u} {R : α → α → Prop}
    (conf : Confluent R) (norm : NormalisationFn R)
    (a b : α) (hab : RTC R a b) :
    norm.nf a = norm.nf b := by
  obtain ⟨d, hd1, hd2⟩ := conf a (norm.nf a) (norm.nf b)
    (norm.reduces a) (RTC.trans hab (norm.reduces b))
  rcases RTC.cases_head hd1 with h1 | ⟨c, hc, _⟩
  · rcases RTC.cases_head hd2 with h2 | ⟨c, hc, _⟩
    · exact h2.symm ▸ h1
    · exact absurd hc (norm.is_nf b c)
  · exact absurd hc (norm.is_nf a c)

/-- **Word Problem**: equivalent terms in a confluent system have the same
    normal form. Combined with decidable equality on normal forms, this
    decides the equational theory. -/
theorem eq_closure_same_nf {α : Type u} {R : α → α → Prop}
    (conf : Confluent R) (norm : NormalisationFn R)
    {a b : α} (h : EqClosure R a b) :
    norm.nf a = norm.nf b := by
  induction h with
  | fwd hr => exact rtc_nf_eq conf norm _ _ (RTC.single hr)
  | bwd hr => exact (rtc_nf_eq conf norm _ _ (RTC.single hr)).symm
  | refl _ => rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Word Problem (complete characterisation)**: two terms are in the
    equational theory of R iff they have the same normal form. -/
theorem word_problem_iff {α : Type u} {R : α → α → Prop}
    (conf : Confluent R) (norm : NormalisationFn R)
    (a b : α) :
    EqClosure R a b ↔ norm.nf a = norm.nf b := by
  constructor
  · exact eq_closure_same_nf conf norm
  · intro h
    have rtc_to_eqcl : ∀ x y, RTC R x y → EqClosure R x y := by
      intro x y hxy
      induction hxy with
      | refl _ => exact EqClosure.refl _
      | step hr _ ih => exact EqClosure.trans (EqClosure.fwd hr) ih
    have rtc_to_eqcl_sym : ∀ x y, RTC R x y → EqClosure R y x := by
      intro x y hxy
      induction hxy with
      | refl _ => exact EqClosure.refl _
      | step hr _ ih => exact EqClosure.trans ih (EqClosure.bwd hr)
    have ha := rtc_to_eqcl _ _ (norm.reduces a)
    have hb_sym := rtc_to_eqcl_sym _ _ (norm.reduces b)
    have key : EqClosure R (norm.nf a) (norm.nf b) := by
      rw [h]; exact EqClosure.refl _
    exact EqClosure.trans ha (EqClosure.trans key hb_sym)

/-! ## Path-level Word Problem (via toEq) -/

section PathWordProblem

variable {A : Type u} {a b : A}

/-- Path-level normalisation function for Step.

The `is_nf` field cannot hold when a path from `a` to `b` exists, because every raw
path has a `Step` to itself (`PathNormFn.false_of_path`).  Normal forms exist for
abstract expressions: see `GroupoidConfluence`. -/
structure PathNormFn (a b : A) where
  nf : ComputationalPaths.Path a b → ComputationalPaths.Path a b
  reduces : ∀ p : ComputationalPaths.Path a b, ComputationalPaths.Path.Rw p (nf p)
  is_nf : ∀ (p q : ComputationalPaths.Path a b), ¬ Nonempty (ComputationalPaths.Path.Step (nf p) q)

/-- There is no normalisation function between two points joined by a path. -/
theorem PathNormFn.false_of_path (norm : PathNormFn a b)
    (p : ComputationalPaths.Path a b) : False :=
  norm.is_nf p (norm.nf p)
    ⟨ComputationalPaths.Path.QuotientPathInduction.stepSelf (norm.nf p)⟩

/-- **Path Word Problem (toEq version)**: normalisation preserves toEq,
    so two paths have equal toEq iff their normal forms do. -/
theorem path_word_problem_toEq
    (norm : PathNormFn a b)
    (p q : ComputationalPaths.Path a b) :
    (norm.nf p).toEq = (norm.nf q).toEq ↔
      p.toEq = q.toEq := by
  constructor
  · intro h
    have hp := ComputationalPaths.Path.rw_toEq (norm.reduces p)
    have hq := ComputationalPaths.Path.rw_toEq (norm.reduces q)
    calc p.toEq = (norm.nf p).toEq := hp
      _ = (norm.nf q).toEq := h
      _ = q.toEq := hq.symm
  · intro h
    have hp := ComputationalPaths.Path.rw_toEq (norm.reduces p)
    have hq := ComputationalPaths.Path.rw_toEq (norm.reduces q)
    calc (norm.nf p).toEq = p.toEq := hp.symm
      _ = q.toEq := h
      _ = (norm.nf q).toEq := hq

end PathWordProblem

end AbstractConfluence
end Rewriting
end ComputationalPaths
