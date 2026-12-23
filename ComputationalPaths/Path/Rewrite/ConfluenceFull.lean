import ComputationalPaths.Path.Basic.Core
/-
# Soundness, `Path.normalize` and a confluence report

This module collects facts about two different things.

For raw paths: steps keep the underlying equality, transport doesn't depend on the
trace, and `Path.normalize` sends any two parallel paths to the same one-step trace.
`IsNormal p` says that `p` is this trace.  It doesn't say that no step applies: every raw
path has a `Step` to itself, so `Step` doesn't terminate on raw paths, and `Rw` relates
any two parallel ones (`TraceCollapse.lean`).

For abstract expressions: the completed groupoid rules `CStep` terminate and are
confluent.  `standardReport` records this together with their 48 families of critical
pairs.

## Main Results

- `ConfluenceData`: normal forms in the sense of `IsNormal`, and soundness of `RwEq`
- `ConfluenceReport`, `standardReport`: critical pairs, termination and confluence of
  the groupoid rules on expressions
- Soundness: Step/Rw/RwEq all preserve `toEq`
- Existence, uniqueness, and idempotence of `Path.normalize`
- Transport invariance under Rw/RwEq
- Congruence closure for RwEq

## References

- de Queiroz et al., "Propositional equality, identity types, and direct
  computational paths" (2016)
- Ramos et al., "Explicit Computational Paths" (2018)
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.Rw
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.Confluence
import ComputationalPaths.Path.Rewrite.Normalization
import ComputationalPaths.Path.Rewrite.CriticalPairEnum

namespace ComputationalPaths
namespace Path
namespace Rewrite
namespace ConfluenceFull

universe u v

variable {A : Type u} {a b c : A}

/-! ## Confluence Data Package -/

/-- Facts about `IsNormal` and `RwEq` for given endpoints.  Confluence of a rewrite relation
is not among them. -/
structure ConfluenceData (A : Type u) (a b : A) where
  /-- Every path normalizes. -/
  has_normal_form : ∀ (p : Path a b), ∃ (nf : Path a b), IsNormal nf ∧ p.toEq = nf.toEq
  /-- Normal forms are unique. -/
  normal_form_unique : ∀ (nf₁ nf₂ : Path a b), IsNormal nf₁ → IsNormal nf₂ → nf₁ = nf₂
  /-- RwEq preserves toEq. -/
  rweq_sound : ∀ (p q : Path a b), RwEq p q → p.toEq = q.toEq

/-- These facts hold for all endpoints. -/
noncomputable def confluenceData (A : Type u) (a b : A) : ConfluenceData A a b where
  has_normal_form := fun p =>
    ⟨Path.normalize p, normalize_isNormal p, by simp⟩
  normal_form_unique := fun nf₁ nf₂ h₁ h₂ => by
    unfold IsNormal at h₁ h₂; rw [h₁, h₂]
  rweq_sound := fun _ _ h => rweq_toEq h

/-! ## Soundness: Step/Rw/RwEq all preserve toEq -/

/-- Step is sound. -/
def step_sound {p q : Path a b} (h : Step p q) : p.toEq = q.toEq :=
  step_toEq h

/-- Rw is sound. -/
theorem rw_sound {p q : Path a b} (h : Rw p q) : p.toEq = q.toEq :=
  rw_toEq h

/-- RwEq is sound. -/
noncomputable def rweq_sound' {p q : Path a b} (h : RwEq p q) : p.toEq = q.toEq :=
  rweq_toEq h

/-- Soundness implies equal transport. -/
theorem sound_implies_transport_eq {D : A → Sort v} {p q : Path a b}
    (h : p.toEq = q.toEq) (x : D a) :
    Path.transport (D := D) p x = Path.transport (D := D) q x := by
  cases p with | mk s₁ pr₁ => cases q with | mk s₂ pr₂ =>
    cases pr₁; cases pr₂; rfl

/-! ## Normal Form Properties -/

/-- Every path has a normal form. -/
theorem exists_normal_form (p : Path a b) :
    ∃ nf : Path a b, IsNormal nf :=
  ⟨Path.normalize p, normalize_isNormal p⟩

/-- The normal form of a path has the same toEq. -/
theorem normal_form_toEq (p : Path a b) :
    (Path.normalize p).toEq = p.toEq := by simp

/-- Two normal forms between the same endpoints are equal. -/
theorem normal_forms_unique (nf₁ nf₂ : Path a b)
    (h₁ : IsNormal nf₁) (h₂ : IsNormal nf₂) :
    nf₁ = nf₂ := by
  unfold IsNormal at h₁ h₂; rw [h₁, h₂]

/-- Normalization is idempotent. -/
theorem normalize_idempotent (p : Path a b) :
    Path.normalize (Path.normalize p) = Path.normalize p := by simp

/-- Any two parallel paths have the same normal form, related by rewriting or not. -/
theorem normalize_confluent (p q : Path a b) :
    Path.normalize p = Path.normalize q := by simp

/-- Normalization of trans. -/
theorem normalize_trans (p : Path a b) (q : Path b c) :
    Path.normalize (Path.trans p q) =
      Path.normalize (Path.trans (Path.normalize p) (Path.normalize q)) := by
  simp

/-- Normalization of symm. -/
theorem normalize_symm (p : Path a b) :
    Path.normalize (Path.symm p) =
      Path.normalize (Path.symm (Path.normalize p)) := by
  simp

/-- Normal form of refl is ofEq rfl. -/
theorem normalize_refl (x : A) :
    Path.normalize (Path.refl x) = Path.stepChain (rfl : x = x) := by
  simp

/-! ## Characterization of Rw -/

/-- Rw preserves toEq (backward direction). -/
theorem rw_preserves_toEq {p q : Path a b} (h : Rw p q) :
    q.toEq = p.toEq :=
  (rw_toEq h).symm

/-- Rw is reflexive. -/
theorem rw_refl' (p : Path a b) : Rw p p := Rw.refl p

/-- Rw is transitive. -/
theorem rw_trans' {p q r : Path a b} (h₁ : Rw p q) (h₂ : Rw q r) :
    Rw p r := rw_trans h₁ h₂

/-- A step lifts to Rw. -/
def rw_of_step' {p q : Path a b} (h : Step p q) : Rw p q :=
  rw_of_step h

/-! ## Coherence: RwEq Paths Share Normal Forms -/

/-- RwEq-related paths have the same normal form. -/
noncomputable def rweq_normalize_eq {p q : Path a b} (_h : RwEq p q) :
    Path.normalize p = Path.normalize q := by simp

/-- Rw-related paths have the same normal form. -/
theorem rw_normalize_eq {p q : Path a b} (_h : Rw p q) :
    Path.normalize p = Path.normalize q := by simp

/-- An Rw-reachable normal form equals the canonical normalization. -/
theorem rw_to_normal_is_normalize {p q : Path a b}
    (_h : Rw p q) (hn : IsNormal q) :
    q = Path.normalize p := by
  unfold IsNormal at hn; rw [hn]; simp

/-! ## Confluence Report -/

open GroupoidTRS (Expr)
open GroupoidConfluence (CStep CRTC CStepProp)
open CriticalPairEnum (CPFamily CriticalPeak)

/-- The statements that a confluence check of a rewrite system makes.  A report is only a
list of claims; they are proved separately. -/
structure ConfluenceReport where
  /-- The number of families of critical pairs. -/
  criticalPairs : Nat
  /-- Every critical pair can be joined. -/
  allClose : Prop
  /-- The relation terminates. -/
  terminates : Prop
  /-- The relation is confluent. -/
  confluent : Prop

/-- The report for the completed groupoid rules `CStep` on abstract expressions.  For
`Step` on raw paths the claim of termination would be false
(`QuotientPathInduction.step_not_wellFounded`). -/
def standardReport : ConfluenceReport where
  criticalPairs := CPFamily.all.length
  allClose := ∀ (f : CPFamily) (a b c : Expr) (s : CStep a b) (t : CStep a c),
    CriticalPeak f s t → ∃ d, CRTC b d ∧ CRTC c d
  terminates := WellFounded fun q p : Expr => CStepProp p q
  confluent := ∀ a b c : Expr, CRTC a b → CRTC a c → ∃ d, CRTC b d ∧ CRTC c d

/-- There are 48 families, listed without repetition. -/
theorem standardReport_criticalPairs :
    standardReport.criticalPairs = 48 ∧ CPFamily.all.Nodup ∧ ∀ f, f ∈ CPFamily.all :=
  CriticalPairEnum.critical_pair_family_count

/-- The completed groupoid rules are confluent. -/
theorem standardReport_confluent : standardReport.confluent :=
  GroupoidConfluence.confluence

/-- The completed groupoid rules terminate. -/
theorem standardReport_terminates : standardReport.terminates :=
  GroupoidConfluence.cstep_termination

/-- Every critical pair of the completed groupoid rules can be joined. -/
theorem standardReport_allClose : standardReport.allClose :=
  fun _ _ _ _ _ _ k => CriticalPairEnum.all_critical_pairs_joinable k

/-! ## Transport along related paths -/

/-- Transport along Rw-related paths gives the same result. -/
theorem transport_rw_eq {D : A → Sort v} {p q : Path a b}
    (_h : Rw p q) (x : D a) :
    Path.transport (D := D) p x = Path.transport (D := D) q x := by
  cases p with | mk s₁ pr₁ => cases q with | mk s₂ pr₂ =>
    cases pr₁; cases pr₂; rfl

/-- Transport along RwEq-related paths gives the same result. -/
noncomputable def transport_diamond_filler {D : A → Sort v} {p q : Path a b}
    (_h : RwEq p q) (x : D a) :
    Path.transport (D := D) p x = Path.transport (D := D) q x := by
  cases p with | mk s₁ pr₁ => cases q with | mk s₂ pr₂ =>
    cases pr₁; cases pr₂; rfl

/-- Substitution along Rw-related paths. -/
theorem subst_rw_eq {D : A → Sort v} {p q : Path a b}
    (_h : Rw p q) (x : D a) :
    Path.subst (D := D) x p = Path.subst (D := D) x q := by
  cases p with | mk s₁ pr₁ => cases q with | mk s₂ pr₂ =>
    cases pr₁; cases pr₂; rfl

/-- Substitution along RwEq-related paths. -/
noncomputable def subst_diamond_filler {D : A → Sort v} {p q : Path a b}
    (_h : RwEq p q) (x : D a) :
    Path.subst (D := D) x p = Path.subst (D := D) x q := by
  cases p with | mk s₁ pr₁ => cases q with | mk s₂ pr₂ =>
    cases pr₁; cases pr₂; rfl

/-! ## CongrArg Congruence -/

/-- CongrArg preserves Rw. -/
theorem rw_congrArg {B : Type u} (f : A → B) {p q : Path a b}
    (h : Rw p q) :
    Rw (Path.congrArg f p) (Path.congrArg f q) := by
  induction h with
  | refl => exact Rw.refl _
  | tail _ hstep ih =>
    exact rw_trans ih (rw_of_step (Step.context_congr ⟨f⟩ hstep))

/-- CongrArg preserves RwEq. -/
noncomputable def rweq_congrArg {B : Type u} (f : A → B) {p q : Path a b}
    (h : RwEq p q) :
    RwEq (Path.congrArg f p) (Path.congrArg f q) := by
  induction h with
  | refl => exact RwEq.refl _
  | step hs => exact rweq_of_step (Step.context_congr ⟨f⟩ hs)
  | symm _ ih => exact rweq_symm ih
  | trans _ _ ih₁ ih₂ => exact rweq_trans ih₁ ih₂

/-! ## Congruence Closure -/

/-- Symm preserves RwEq. -/
noncomputable def rweq_symm_congr' {p q : Path a b}
    (h : RwEq p q) :
    RwEq (Path.symm p) (Path.symm q) :=
  rweq_symm_congr h

/-- Trans preserves RwEq in the left argument. -/
noncomputable def rweq_trans_congr_left' {p₁ p₂ : Path a b} (q : Path b c)
    (h : RwEq p₁ p₂) :
    RwEq (Path.trans p₁ q) (Path.trans p₂ q) :=
  rweq_trans_congr_left q h

/-- Trans preserves RwEq in the right argument. -/
noncomputable def rweq_trans_congr_right' (p : Path a b) {q₁ q₂ : Path b c}
    (h : RwEq q₁ q₂) :
    RwEq (Path.trans p q₁) (Path.trans p q₂) :=
  rweq_trans_congr_right p h

/-- Trans preserves RwEq in both arguments simultaneously. -/
noncomputable def rweq_trans_congr_both {p₁ p₂ : Path a b} {q₁ q₂ : Path b c}
    (hp : RwEq p₁ p₂) (hq : RwEq q₁ q₂) :
    RwEq (Path.trans p₁ q₁) (Path.trans p₂ q₂) :=
  rweq_trans (rweq_trans_congr_left q₁ hp) (rweq_trans_congr_right p₂ hq)

/-! ## Summary -/

/-- Steps on raw paths are sound, and between two points there is exactly one path with
`IsNormal`, if there is a path at all.  Confluence is `standardReport_confluent`, for
expressions. -/
theorem confluence_summary :
    (∀ {p q : Path a b}, Step p q → p.toEq = q.toEq) ∧
    (∀ (_ : Path a b), ∃ nf : Path a b, IsNormal nf) ∧
    (∀ (nf₁ nf₂ : Path a b), IsNormal nf₁ → IsNormal nf₂ → nf₁ = nf₂) :=
  ⟨fun h => step_toEq h,
   fun p => ⟨Path.normalize p, normalize_isNormal p⟩,
   fun nf₁ nf₂ h₁ h₂ => by unfold IsNormal at h₁ h₂; rw [h₁, h₂]⟩

end ConfluenceFull
end Rewrite
end Path
end ComputationalPaths
