/-
# Concurrent Rewriting via Computational Paths

Rules applied in parallel to the entries of a list, rules that don't overlap, the
diamond and Church-Rosser properties of a relation, and the two orders in which paths on
the two components of a pair can be composed.
-/

import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.CompPath.AbstractReductionSystems

namespace ComputationalPaths
namespace Path
namespace Computation
namespace ConcurrencyPaths

universe u

/-! ## Parallel Rewriting Infrastructure -/

/-- A rewrite rule between equal elements: `lhs` is replaced by `rhs`. -/
structure RewriteRule (A : Type u) where
  lhs : A
  rhs : A
  eq  : lhs = rhs

/-- A parallel rewrite step on a list of elements: one rule for each entry, all applied
at once. -/
structure ParStep (A : Type u) where
  src : List A
  tgt : List A
  rules : List (RewriteRule A)
  src_eq : src = rules.map RewriteRule.lhs
  tgt_eq : tgt = rules.map RewriteRule.rhs

/-- Rules relate equal elements, so a parallel step does too. -/
theorem ParStep.eq {A : Type u} (s : ParStep A) : s.src = s.tgt := by
  rw [s.src_eq, s.tgt_eq]
  exact List.map_congr_left fun r _ => r.eq

/-- A parallel step uses as many rules as its source has entries. -/
theorem ParStep.length_rules {A : Type u} (s : ParStep A) :
    s.rules.length = s.src.length := by
  rw [s.src_eq, List.length_map]

/-- Two rewrite rules are independent if they don't overlap.  Elements of `A` have no
subterms here, so two rules overlap exactly if they have the same left side. -/
structure Independent (A : Type u) (r₁ r₂ : RewriteRule A) : Prop where
  lhs_ne : r₁.lhs ≠ r₂.lhs

/-- At most one of two independent rules applies to an element. -/
theorem Independent.not_both {A : Type u} {r₁ r₂ : RewriteRule A}
    (h : Independent A r₁ r₂) (x : A) : ¬ (x = r₁.lhs ∧ x = r₂.lhs) :=
  fun ⟨h₁, h₂⟩ => h.lhs_ne (h₁.symm.trans h₂)

/-- A rule overlaps with itself. -/
theorem not_independent_self {A : Type u} (r : RewriteRule A) : ¬ Independent A r r :=
  fun h => h.lhs_ne rfl

/-- Two steps, with no condition that links them. -/
structure ParRewrite (A : Type u) where
  step1 : ComputationalPaths.Step A
  step2 : ComputationalPaths.Step A

/-- Concurrent configuration: pair of states. -/
structure ConcState (A : Type u) where
  fst : A
  snd : A

/-- Path between concurrent states from component paths. -/
noncomputable def concPath {A : Type u} {a₁ a₂ b₁ b₂ : A}
    (p : Path a₁ a₂) (q : Path b₁ b₂) :
    Path (ConcState.mk a₁ b₁) (ConcState.mk a₂ b₂) :=
  (Path.congrArg (fun x => ConcState.mk x b₁) p).trans
    (Path.congrArg (fun y => ConcState.mk a₂ y) q)

/-! ## Diamond and Confluence -/

/-- 1. Concurrent path from reflexive components is reflexive. -/
theorem concPath_refl {A : Type u} (a b : A) :
    concPath (Path.refl a) (Path.refl b) = Path.refl (ConcState.mk a b) := by
  simp [concPath]

/-- 2. Concurrent path respects transitivity. -/
theorem concPath_trans {A : Type u} {a₁ a₂ a₃ b₁ b₂ b₃ : A}
    (p₁ : Path a₁ a₂) (p₂ : Path a₂ a₃)
    (q₁ : Path b₁ b₂) (q₂ : Path b₂ b₃) :
    ((concPath p₁ q₁).trans (concPath p₂ q₂)).toEq =
      (concPath (p₁.trans p₂) (q₁.trans q₂)).toEq := by
  cases p₁ with | mk sp ep => cases p₂ with | mk sp2 ep2 =>
  cases q₁ with | mk sq eq1 => cases q₂ with | mk sq2 eq2 =>
  cases ep; cases ep2; cases eq1; cases eq2; rfl

/-- 3. Concurrent path respects symmetry. -/
theorem concPath_symm {A : Type u} {a₁ a₂ b₁ b₂ : A}
    (p : Path a₁ a₂) (q : Path b₁ b₂) :
    (concPath p q).symm.toEq = (concPath p.symm q.symm).toEq := by
  cases p with | mk sp ep => cases q with | mk sq eq1 =>
  cases ep; cases eq1; rfl

/-- Diamond property: if a reduces to b and c, then b and c reduce to a common d. -/
structure Diamond (A : Type u) (R : A → A → Prop) : Prop where
  diamond : ∀ a b c, R a b → R a c → ∃ d, R b d ∧ R c d

/-- 4. Path-equality relation always has the diamond property. -/
theorem path_eq_diamond (A : Type u) :
    Diamond A (fun a b => a = b) := by
  constructor
  intro a b c hab hac
  exact ⟨c, by subst hab; exact hac, rfl⟩

/-- Church-Rosser: two elements that are linked by a chain of steps in either direction
reduce, in many steps, to a common element (Baader and Nipkow, Definition 2.1.3). -/
structure ChurchRosser (A : Type u) (R : A → A → Prop) : Prop where
  cr : ∀ a b, CompPath.ARS.Conv R a b →
    ∃ c, CompPath.ARS.Star R a c ∧ CompPath.ARS.Star R b c

/-- The diamond property gives the Church-Rosser property. -/
theorem Diamond.churchRosser {A : Type u} {R : A → A → Prop} (h : Diamond A R) :
    ChurchRosser A R :=
  ⟨fun _ _ => CompPath.ARS.diamond_church_rosser fun hab hac => h.diamond _ _ _ hab hac⟩

/-- 5. Equality is Church-Rosser. -/
theorem eq_church_rosser (A : Type u) :
    ChurchRosser A (fun a b => a = b) :=
  (path_eq_diamond A).churchRosser

/-- The relation with the steps `0 → 1` and `0 → 2` isn't Church-Rosser. -/
theorem not_churchRosser_fork :
    ¬ ChurchRosser Nat (fun a b => a = 0 ∧ (b = 1 ∨ b = 2)) := by
  intro h
  obtain ⟨c, h₁, h₂⟩ := h.cr 1 2
    (.bwd (b := 0) ⟨rfl, .inl rfl⟩ (.fwd ⟨rfl, .inr rfl⟩ .refl))
  cases h₁ with
  | refl =>
    cases h₂ with
    | cons s _ => exact absurd s.1 (by decide)
  | cons s _ => exact absurd s.1 (by decide)

/-! ## Serialization -/

/-- 6. Two paths with the same endpoints carry the same equality, by proof irrelevance.
Nothing here is about `Independent` rules; for steps on the two components of a pair, in
either order, see `serialize_agree`. -/
theorem independent_commute {A : Type u} {a b : A}
    (p : Path a b) (q : Path a b) :
    p.toEq = q.toEq := by
  cases p with | mk sp ep => cases q with | mk sq eq1 =>
  cases ep; cases eq1; rfl

/-- 7. Serialization: a concurrent path can be decomposed into sequential paths. -/
noncomputable def serialize_left {A : Type u} {a₁ a₂ b₁ b₂ : A}
    (p : Path a₁ a₂) (q : Path b₁ b₂) :
    Path (ConcState.mk a₁ b₁) (ConcState.mk a₂ b₂) :=
  (Path.congrArg (fun x => ConcState.mk x b₁) p).trans
    (Path.congrArg (fun y => ConcState.mk a₂ y) q)

/-- 8. Serialization: right-first ordering. -/
noncomputable def serialize_right {A : Type u} {a₁ a₂ b₁ b₂ : A}
    (p : Path a₁ a₂) (q : Path b₁ b₂) :
    Path (ConcState.mk a₁ b₁) (ConcState.mk a₂ b₂) :=
  (Path.congrArg (fun y => ConcState.mk a₁ y) q).trans
    (Path.congrArg (fun x => ConcState.mk x b₂) p)

/-- 9. Both serializations yield the same equality. -/
theorem serialize_agree {A : Type u} {a₁ a₂ b₁ b₂ : A}
    (p : Path a₁ a₂) (q : Path b₁ b₂) :
    (serialize_left p q).toEq = (serialize_right p q).toEq := by
  cases p with | mk sp ep => cases q with | mk sq eq1 =>
  cases ep; cases eq1; rfl

/-- 10. Left serialization equals concPath. -/
theorem serialize_left_eq_concPath {A : Type u} {a₁ a₂ b₁ b₂ : A}
    (p : Path a₁ a₂) (q : Path b₁ b₂) :
    (serialize_left p q).toEq = (concPath p q).toEq := by
  cases p with | mk sp ep => cases q with | mk sq eq1 =>
  cases ep; cases eq1; rfl

/-! ## Confluence Properties -/

/-- 11. The reflexive path.  The second argument isn't used. -/
noncomputable def confluence_refl {A : Type u} (a : A) (_p : Path a a) :
    Path a a :=
  Path.refl a

/-- 12. Transport through concurrent state path. -/
theorem concPath_transport {A : Type u} (D : ConcState A → Type u)
    {a₁ a₂ b₁ b₂ : A}
    (p : Path a₁ a₂) (q : Path b₁ b₂)
    (x : D (ConcState.mk a₁ b₁)) :
    Path.transport (D := D) (concPath p q) x =
      Path.transport (D := D)
        (Path.congrArg (fun y => ConcState.mk a₂ y) q)
        (Path.transport (D := D)
          (Path.congrArg (fun x => ConcState.mk x b₁) p) x) := by
  cases p with | mk sp ep => cases q with | mk sq eq1 =>
  cases ep; cases eq1; rfl

/-- 13. Projection path from concurrent state (first component). -/
noncomputable def concFst {A : Type u} {a₁ a₂ b₁ b₂ : A}
    (p : Path (ConcState.mk a₁ b₁) (ConcState.mk a₂ b₂)) :
    Path a₁ a₂ :=
  Path.congrArg ConcState.fst p

/-- 14. Projection path from concurrent state (second component). -/
noncomputable def concSnd {A : Type u} {a₁ a₂ b₁ b₂ : A}
    (p : Path (ConcState.mk a₁ b₁) (ConcState.mk a₂ b₂)) :
    Path b₁ b₂ :=
  Path.congrArg ConcState.snd p

/-- 15. Projecting concPath gives back the component. -/
theorem concFst_concPath {A : Type u} {a₁ a₂ b₁ b₂ : A}
    (p : Path a₁ a₂) (q : Path b₁ b₂) :
    (concFst (concPath p q)).toEq = p.toEq := by
  cases p with | mk sp ep => cases q with | mk sq eq1 =>
  cases ep; cases eq1; rfl

/-- 16. Projecting concPath on second component. -/
theorem concSnd_concPath {A : Type u} {a₁ a₂ b₁ b₂ : A}
    (p : Path a₁ a₂) (q : Path b₁ b₂) :
    (concSnd (concPath p q)).toEq = q.toEq := by
  cases p with | mk sp ep => cases q with | mk sq eq1 =>
  cases ep; cases eq1; rfl

/-! ## Parallel Composition Laws -/

/-- 17. Congruence of a binary operation along two paths. -/
noncomputable def congr₂ {A B C : Type u} (f : A → B → C)
    {a₁ a₂ : A} {b₁ b₂ : B}
    (p : Path a₁ a₂) (q : Path b₁ b₂) :
    Path (f a₁ b₁) (f a₂ b₂) :=
  (Path.congrArg (fun a => f a b₁) p).trans
    (Path.congrArg (fun b => f a₂ b) q)

/-- 18. Binary congruence with refl gives unary congruence (left). -/
theorem congr₂_refl_right {A B C : Type u} (f : A → B → C)
    {a₁ a₂ : A} (b : B) (p : Path a₁ a₂) :
    (congr₂ f p (Path.refl b)).toEq =
      (Path.congrArg (fun a => f a b) p).toEq := by
  cases p with | mk sp ep => cases ep; rfl

/-- 19. Binary congruence with refl gives unary congruence (right). -/
theorem congr₂_refl_left {A B C : Type u} (f : A → B → C)
    (a : A) {b₁ b₂ : B} (q : Path b₁ b₂) :
    (congr₂ f (Path.refl a) q).toEq =
      (Path.congrArg (fun b => f a b) q).toEq := by
  cases q with | mk sq eq1 => cases eq1; rfl

/-- 20. Binary congruence preserves transitivity. -/
theorem congr₂_trans {A B C : Type u} (f : A → B → C)
    {a₁ a₂ a₃ : A} {b₁ b₂ b₃ : B}
    (p₁ : Path a₁ a₂) (p₂ : Path a₂ a₃)
    (q₁ : Path b₁ b₂) (q₂ : Path b₂ b₃) :
    ((congr₂ f p₁ q₁).trans (congr₂ f p₂ q₂)).toEq =
      (congr₂ f (p₁.trans p₂) (q₁.trans q₂)).toEq := by
  cases p₁ with | mk sp1 ep1 => cases p₂ with | mk sp2 ep2 =>
  cases q₁ with | mk sq1 eq1 => cases q₂ with | mk sq2 eq2 =>
  cases ep1; cases ep2; cases eq1; cases eq2; rfl

/-- 21. Concurrent state congruence from function. -/
noncomputable def concMap {A B : Type u} (f : A → B) :
    ConcState A → ConcState B :=
  fun s => ConcState.mk (f s.fst) (f s.snd)

/-- 22. concMap preserves paths. -/
noncomputable def concMap_path {A B : Type u} (f : A → B)
    {s₁ s₂ : ConcState A} (p : Path s₁ s₂) :
    Path (concMap f s₁) (concMap f s₂) :=
  Path.congrArg (concMap f) p

/-- 23. concMap commutes with concPath. -/
theorem concMap_concPath {A B : Type u} (f : A → B)
    {a₁ a₂ b₁ b₂ : A}
    (p : Path a₁ a₂) (q : Path b₁ b₂) :
    (concMap_path f (concPath p q)).toEq =
      (concPath (Path.congrArg f p) (Path.congrArg f q)).toEq := by
  cases p with | mk sp ep => cases q with | mk sq eq1 =>
  cases ep; cases eq1; rfl

/-- 24. Identity concMap is identity. -/
noncomputable def concMap_id {A : Type u} (s : ConcState A) :
    Path (concMap id s) s := by
  cases s; exact Path.refl _

/-- 25. Composition of concMaps. -/
noncomputable def concMap_comp {A B C : Type u} (f : A → B) (g : B → C)
    (s : ConcState A) :
    Path (concMap g (concMap f s)) (concMap (g ∘ f) s) := by
  cases s; exact Path.refl _

end ConcurrencyPaths
end Computation
end Path
end ComputationalPaths
