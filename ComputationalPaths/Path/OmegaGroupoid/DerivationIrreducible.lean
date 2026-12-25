/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid.DerivationNormalForm

/-!
# Irreducible derivations

Which rewrites are left in a normal form, and the proof that the outputs of `strict_normalize` are
irreducible.
-/

namespace ComputationalPaths
namespace Path
namespace OmegaGroupoid

universe u
variable {A : Type u}

section Contractibility

variable {a b : A}

/-! ### Irreducible derivations

`CoreIrreducible d` says that no core step applies anywhere in `d`.  It can fail, and
it does fail for some outputs of `normalizeDeriv`, which never cancels a step against
its inverse.  Such a cancellation is the only rewrite left there.  The outputs of
`strict_normalize`, which does cancel, are irreducible.

Irreducible is weaker than reduced.  For a step `s` from a path to itself,
`s · (s⁻¹ · s⁻¹)` has no core rewrite, because `s · s⁻¹` is not a subterm, but
`strict_normalize` turns it into `s⁻¹`.  So `strict_normalize` is not a sequence of core
rewrites: it computes on the word of signed steps.  Its stronger guarantee is
`strict_normalize_spec` with `reduce_signed_reduced`: the output spells the reduced word
of the derivation. -/

/-- One core step applied anywhere inside a derivation: the closure of `CoreStep`
under inverses and both sides of a composite. -/
inductive CoreRewrite : {p q : Path a b} → Derivation₂ p q → Derivation₂ p q →
    Type (u + 2) where
  | core {p q : Path a b} {d d' : Derivation₂ p q} (s : CoreStep d d') : CoreRewrite d d'
  | inv_congr {p q : Path a b} {d d' : Derivation₂ p q} (s : CoreRewrite d d') :
      CoreRewrite (.inv d) (.inv d')
  | vcomp_left {p q r : Path a b} {d d' : Derivation₂ p q} (s : CoreRewrite d d')
      (e : Derivation₂ q r) : CoreRewrite (.vcomp d e) (.vcomp d' e)
  | vcomp_right {p q r : Path a b} (e : Derivation₂ p q) {d d' : Derivation₂ q r}
      (s : CoreRewrite d d') : CoreRewrite (.vcomp e d) (.vcomp e d')

/-- Core rewrites decrease the measure in any context, so there is no infinite chain
of them. -/
theorem coreRewrite_decreases {p q : Path a b} {d d' : Derivation₂ p q}
    (h : CoreRewrite d d') :
    (kboWeight d' < kboWeight d) ∨
      (kboWeight d' = kboWeight d ∧ redexCount d' < redexCount d) := by
  induction h with
  | core s => exact core_step_decreases s
  | inv_congr _ ih => simp only [kboWeight, redexCount]; omega
  | vcomp_left _ _ ih => simp only [kboWeight, redexCount]; omega
  | vcomp_right _ _ ih => simp only [kboWeight, redexCount]; omega

/-- A derivation is irreducible when no core step applies anywhere inside it. -/
def CoreIrreducible {p q : Path a b} (d : Derivation₂ p q) : Prop :=
  ∀ ⦃d' : Derivation₂ p q⦄, CoreRewrite d d' → False

/-- A single step is irreducible. -/
theorem coreIrreducible_step {p q : Path a b} (s : Step p q) :
    CoreIrreducible (.step s) := by
  intro d' h
  cases h with
  | core h => cases h

/-- A step followed by its inverse is not irreducible. -/
theorem not_coreIrreducible_cancel {p q : Path a b} (s : Step p q) :
    ¬ CoreIrreducible (.vcomp (.step s) (.inv (.step s))) :=
  fun h => h (.core (.vcomp_inv_right (.step s)))

/-- `normalizeDeriv` leaves a step followed by its inverse unchanged. -/
theorem normalizeDeriv_cancel {p q : Path a b} (s : Step p q) :
    normalizeDeriv (.vcomp (.step s) (.inv (.step s))) =
      .vcomp (.step s) (.inv (.step s)) := by
  simp [normalizeDeriv, normalizeInv, normalize_vcomp]

/-- **The output of `normalizeDeriv` is not always irreducible.**  At every
path there is a loop whose normalization still admits a core rewrite. -/
theorem normalizeDeriv_not_coreIrreducible (p : Path a b) :
    ∃ d : Derivation₂ p p, ¬ CoreIrreducible (normalizeDeriv d) := by
  have s : Step p p := by
    simpa using (Step.trans_refl_right p)
  refine ⟨.vcomp (.step s) (.inv (.step s)), ?_⟩
  rw [normalizeDeriv_cancel]
  exact not_coreIrreducible_cancel s

/-- The core rewrites that cancel a derivation against its inverse. -/
def CoreRewrite.IsCancellation {p q : Path a b} {d d' : Derivation₂ p q} :
    CoreRewrite d d' → Prop
  | .core (.vcomp_inv_left _) => True
  | .core (.vcomp_inv_right _) => True
  | .core _ => False
  | .inv_congr s => s.IsCancellation
  | .vcomp_left s _ => s.IsCancellation
  | .vcomp_right _ s => s.IsCancellation

/-- Right-associated chains of signed steps with no unit at all. -/
inductive UnitFreeChain : {p q : Path a b} → Derivation₂ p q → Prop where
  | step {p q : Path a b} (s : Step p q) : UnitFreeChain (.step s)
  | inv {p q : Path a b} (s : Step p q) : UnitFreeChain (.inv (.step s))
  | cons_step {p q r : Path a b} (s : Step p q) {d : Derivation₂ q r} :
      UnitFreeChain d → UnitFreeChain (.vcomp (.step s) d)
  | cons_inv {p q r : Path a b} (s : Step p q) {d : Derivation₂ p r} :
      UnitFreeChain d → UnitFreeChain (.vcomp (.inv (.step s)) d)

/-- The reflexive derivation, or a chain of signed steps with no unit. -/
inductive UnitFreeNormalForm : {p q : Path a b} → Derivation₂ p q → Prop where
  | refl (p : Path a b) : UnitFreeNormalForm (.refl p)
  | chain {p q : Path a b} {d : Derivation₂ p q} : UnitFreeChain d → UnitFreeNormalForm d

/-- Composing a unit-free chain with a unit-free normal form gives a unit-free chain. -/
theorem UnitFreeChain.normalize_vcomp {p q r : Path a b} {d : Derivation₂ p q}
    (hd : UnitFreeChain d) : ∀ {e : Derivation₂ q r}, UnitFreeNormalForm e →
      UnitFreeChain (OmegaGroupoid.normalize_vcomp d e) := by
  induction hd with
  | step s =>
      intro e he
      cases he with
      | refl => simpa [OmegaGroupoid.normalize_vcomp] using UnitFreeChain.step s
      | chain he =>
          cases e with
          | refl _ => cases he
          | _ => simpa [OmegaGroupoid.normalize_vcomp] using UnitFreeChain.cons_step s he
  | inv s =>
      intro e he
      cases he with
      | refl => simpa [OmegaGroupoid.normalize_vcomp] using UnitFreeChain.inv s
      | chain he =>
          cases e with
          | refl _ => cases he
          | _ => simpa [OmegaGroupoid.normalize_vcomp] using UnitFreeChain.cons_inv s he
  | cons_step s hd ih =>
      intro e he
      cases e with
      | refl _ =>
          simpa [OmegaGroupoid.normalize_vcomp] using UnitFreeChain.cons_step s hd
      | _ =>
          have h := ih he
          simp only [OmegaGroupoid.normalize_vcomp]
          generalize OmegaGroupoid.normalize_vcomp _ _ = f at h ⊢
          cases f with
          | refl _ => cases h
          | _ => simpa [OmegaGroupoid.normalize_vcomp] using UnitFreeChain.cons_step s h
  | cons_inv s hd ih =>
      intro e he
      cases e with
      | refl _ =>
          simpa [OmegaGroupoid.normalize_vcomp] using UnitFreeChain.cons_inv s hd
      | _ =>
          have h := ih he
          simp only [OmegaGroupoid.normalize_vcomp]
          generalize OmegaGroupoid.normalize_vcomp _ _ = f at h ⊢
          cases f with
          | refl _ => cases h
          | _ => simpa [OmegaGroupoid.normalize_vcomp] using UnitFreeChain.cons_inv s h

/-- `normalize_vcomp` preserves unit-free normal forms. -/
theorem UnitFreeNormalForm.normalize_vcomp {p q r : Path a b} {d : Derivation₂ p q}
    {e : Derivation₂ q r} (hd : UnitFreeNormalForm d) (he : UnitFreeNormalForm e) :
    UnitFreeNormalForm (OmegaGroupoid.normalize_vcomp d e) := by
  cases hd with
  | refl => simpa [OmegaGroupoid.normalize_vcomp] using he
  | chain hd => exact .chain (hd.normalize_vcomp he)

/-- Both normalizers produce unit-free normal forms. -/
theorem normalize_pair_unitFree {p q : Path a b} (d : Derivation₂ p q) :
    UnitFreeNormalForm (normalizeDeriv d) ∧ UnitFreeNormalForm (normalizeInv d) := by
  induction d with
  | refl p => simp only [normalizeDeriv, normalizeInv]; exact ⟨.refl p, .refl p⟩
  | step s =>
      simp only [normalizeDeriv, normalizeInv]
      exact ⟨.chain (.step s), .chain (.inv s)⟩
  | inv d ih => simp only [normalizeDeriv, normalizeInv]; exact ⟨ih.2, ih.1⟩
  | vcomp d₁ d₂ ih₁ ih₂ =>
      simp only [normalizeDeriv, normalizeInv]
      exact ⟨ih₁.1.normalize_vcomp ih₂.1, ih₂.2.normalize_vcomp ih₁.2⟩

/-- The only core rewrites out of a unit-free chain are cancellations. -/
theorem UnitFreeChain.isCancellation {p q : Path a b} {d : Derivation₂ p q}
    (hd : UnitFreeChain d) : ∀ {d' : Derivation₂ p q} (h : CoreRewrite d d'),
      h.IsCancellation := by
  induction hd with
  | step s => intro d' h; cases h with | core h => cases h
  | inv s =>
      intro d' h
      cases h with
      | core h => cases h
      | inv_congr h => cases h with | core h => cases h
  | cons_step s hd ih =>
      intro d' h
      cases h with
      | core h =>
          cases h with
          | vcomp_refl_right _ => cases hd
          | vcomp_inv_right _ => trivial
      | vcomp_left h _ => cases h with | core h => cases h
      | vcomp_right _ h => exact ih h
  | cons_inv s hd ih =>
      intro d' h
      cases h with
      | core h =>
          cases h with
          | vcomp_refl_right _ => cases hd
          | vcomp_inv_left _ => trivial
          | vcomp_inv_right _ => cases hd
      | vcomp_left h _ =>
          cases h with
          | core h => cases h
          | inv_congr h => cases h with | core h => cases h
      | vcomp_right _ h => exact ih h

/-- **What is left after `normalizeDeriv`.**  Every core rewrite out of
`normalizeDeriv d` cancels a derivation against its inverse; the unit,
associativity and inverse-distribution steps are used up. -/
theorem normalizeDeriv_rewrite_isCancellation {p q : Path a b} (d : Derivation₂ p q)
    {d' : Derivation₂ p q} (h : CoreRewrite (normalizeDeriv d) d') : h.IsCancellation := by
  have hd := (normalize_pair_unitFree d).1
  revert h
  generalize normalizeDeriv d = e at hd
  intro h
  cases hd with
  | refl => cases h with | core h => cases h
  | chain hd => exact hd.isCancellation h

/-- The output of `normalizeDeriv` is a unit-free normal form. -/
theorem normalizeDeriv_unitFree {p q : Path a b} (d : Derivation₂ p q) :
    UnitFreeNormalForm (normalizeDeriv d) :=
  (normalize_pair_unitFree d).1

/-- Unit-free chains satisfy the recursive predicate `IsNormalChain`. -/
theorem UnitFreeChain.isNormalChain {p q : Path a b} {d : Derivation₂ p q}
    (hd : UnitFreeChain d) : IsNormalChain d := by
  induction hd with
  | step s => simp [IsNormalChain]
  | inv s => simp [IsNormalChain]
  | cons_step s _ ih => simpa [IsNormalChain, IsNormalAtom] using ih
  | cons_inv s _ ih => simpa [IsNormalChain, IsNormalAtom] using ih

/-- Unit-free normal forms satisfy the recursive predicate `IsNormalForm`. -/
theorem UnitFreeNormalForm.isNormalForm {p q : Path a b} {d : Derivation₂ p q}
    (hd : UnitFreeNormalForm d) : IsNormalForm d := by
  cases hd with
  | refl => simp [IsNormalForm]
  | chain hd =>
      cases d with
      | refl _ => cases hd
      | _ => simpa [IsNormalForm] using hd.isNormalChain

/-- `IsSignedWord p xs q`: the signed steps `xs` compose to a route from `p` to `q`. -/
inductive IsSignedWord :
    Path a b → List (SignedStep (A := A) (a := a) (b := b)) → Path a b → Prop where
  | nil (p : Path a b) : IsSignedWord p [] p
  | pos {p q r : Path a b} (s : Step p q) {xs} :
      IsSignedWord q xs r → IsSignedWord p (.pos s :: xs) r
  | neg {p q r : Path a b} (s : Step p q) {xs} :
      IsSignedWord p xs r → IsSignedWord q (.neg s :: xs) r

/-- Composable words concatenate. -/
theorem IsSignedWord.append {p q r : Path a b} {xs ys} (h : IsSignedWord p xs q)
    (h' : IsSignedWord q ys r) :
    IsSignedWord p (xs ++ ys) r := by
  induction h with
  | nil _ => exact h'
  | pos s _ ih => exact .pos s (ih h')
  | neg s _ ih => exact .neg s (ih h')

/-- A composable concatenation splits at an intermediate path. -/
theorem IsSignedWord.split {xs ys} : ∀ {p r : Path a b}, IsSignedWord p (xs ++ ys) r →
    ∃ q, IsSignedWord p xs q ∧ IsSignedWord q ys r := by
  induction xs with
  | nil => intro p r h; exact ⟨p, .nil p, h⟩
  | cons x xs ih =>
      intro p r h
      cases h with
      | pos s h => obtain ⟨q, h₁, h₂⟩ := ih h; exact ⟨q, .pos s h₁, h₂⟩
      | neg s h => obtain ⟨q, h₁, h₂⟩ := ih h; exact ⟨q, .neg s h₁, h₂⟩

/-- Reversing a composable word and flipping its signs reverses its ends. -/
theorem IsSignedWord.reverse_flip {p q : Path a b} {xs} (h : IsSignedWord p xs q) :
    IsSignedWord q (xs.reverse.map SignedStep.flip) p := by
  induction h with
  | nil _ => exact .nil _
  | pos s _ ih => simpa [SignedStep.flip] using ih.append (.neg s (.nil _))
  | neg s _ ih => simpa [SignedStep.flip] using ih.append (.pos s (.nil _))

/-- `flatten d` is a composable word between the ends of `d`. -/
theorem flatten_isSignedWord {p q : Path a b} (d : Derivation₂ p q) :
    IsSignedWord p (flatten d) q := by
  induction d with
  | refl p => exact .nil p
  | step s => exact .pos s (.nil _)
  | inv d ih => exact ih.reverse_flip
  | vcomp d₁ d₂ ih₁ ih₂ => exact ih₁.append ih₂

/-- The Boolean test decides whether the second signed step is the flip of the first. -/
theorem is_adjacent_inverse_iff (x y : SignedStep (A := A) (a := a) (b := b)) :
    is_adjacent_inverse x y = true ↔ x.flip = y := by
  classical
  simp [is_adjacent_inverse]

/-- Cancelling a signed step against its flip keeps the ends of a word. -/
theorem IsSignedWord.cancel {p q : Path a b} {x : SignedStep (A := A) (a := a) (b := b)} {xs}
    (h : IsSignedWord p (x :: x.flip :: xs) q) : IsSignedWord p xs q := by
  cases h with
  | pos s h => simp only [SignedStep.flip] at h; cases h with | neg _ h => exact h
  | neg s h => simp only [SignedStep.flip] at h; cases h with | pos _ h => exact h

/-- The stack reducer keeps the ends of a word. -/
theorem reduce_signed_aux_isSignedWord (xs : List (SignedStep (A := A) (a := a) (b := b))) :
    ∀ (acc : List (SignedStep (A := A) (a := a) (b := b))) {p q : Path a b},
      IsSignedWord p (acc.reverse ++ xs) q → IsSignedWord p (reduce_signed_aux acc xs) q := by
  induction xs with
  | nil => intro acc p q h; cases acc <;> simpa [reduce_signed_aux] using h
  | cons x xs ih =>
      intro acc p q h
      cases acc with
      | nil => exact ih [x] (by simpa using h)
      | cons y ys =>
          simp only [reduce_signed_aux]
          split
          · rename_i hyx
            have hyx := (is_adjacent_inverse_iff y x).1 hyx
            subst hyx
            apply ih ys
            rw [List.reverse_cons, List.append_assoc] at h
            obtain ⟨m, h₁, h₂⟩ := h.split
            exact h₁.append (IsSignedWord.cancel (by simpa using h₂))
          · exact ih (x :: y :: ys) (by simpa using h)

/-- Flipping twice gives the signed step back. -/
theorem SignedStep.flip_flip (x : SignedStep (A := A) (a := a) (b := b)) : x.flip.flip = x := by
  cases x <;> rfl

/-- The tail of a reduced word is reduced. -/
theorem reduced_tail {x : SignedStep (A := A) (a := a) (b := b)} {xs}
    (h : reduced (x :: xs)) : reduced xs := by
  cases xs with
  | nil => trivial
  | cons _ _ => exact h.2

/-- Reducedness can be checked on two pieces that share one letter. -/
theorem reduced_append (xs : List (SignedStep (A := A) (a := a) (b := b))) (x)
    (ys : List (SignedStep (A := A) (a := a) (b := b))) :
    reduced (xs ++ x :: ys) ↔ reduced (xs ++ [x]) ∧ reduced (x :: ys) := by
  induction xs with
  | nil => simp [reduced]
  | cons z xs ih =>
      cases xs with
      | nil => simp [reduced]
      | cons w ws =>
          simp only [List.cons_append, reduced] at ih ⊢
          rw [ih, and_assoc]

/-- The reverse of a reduced word is reduced. -/
theorem reduced_reverse {xs : List (SignedStep (A := A) (a := a) (b := b))}
    (h : reduced xs) : reduced xs.reverse := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
      cases xs with
      | nil => trivial
      | cons y ys =>
          have h' := ih h.2
          rw [List.reverse_cons] at h'
          rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
          refine (reduced_append _ y [x]).2 ⟨h', ?_, trivial⟩
          rw [← Bool.not_eq_true, is_adjacent_inverse_iff]
          intro hyx
          have : is_adjacent_inverse x y = true :=
            (is_adjacent_inverse_iff x y).2 (by rw [← hyx, SignedStep.flip_flip])
          rw [h.1] at this
          exact Bool.noConfusion this

/-- The stack reducer outputs a reduced word when its stack is reduced. -/
theorem reduce_signed_aux_reduced (xs : List (SignedStep (A := A) (a := a) (b := b))) :
    ∀ acc : List (SignedStep (A := A) (a := a) (b := b)), reduced acc →
      reduced (reduce_signed_aux acc xs) := by
  induction xs with
  | nil => intro acc h; cases acc <;> simpa [reduce_signed_aux] using reduced_reverse h
  | cons x xs ih =>
      intro acc h
      cases acc with
      | nil => exact ih [x] (by simp [reduced])
      | cons y ys =>
          simp only [reduce_signed_aux]
          split
          · apply ih ys
            exact reduced_tail h
          · rename_i hyx
            refine ih (x :: y :: ys) ⟨?_, h⟩
            rw [← Bool.not_eq_true, is_adjacent_inverse_iff]
            intro hxy
            exact hyx ((is_adjacent_inverse_iff y x).2 (by rw [← hxy, SignedStep.flip_flip]))

/-- `reduce_signed` outputs a word with no adjacent inverse pair. -/
theorem reduce_signed_reduced (xs : List (SignedStep (A := A) (a := a) (b := b))) :
    reduced (reduce_signed xs) :=
  reduce_signed_aux_reduced xs [] trivial

/-- One step of `rebuild_from` at a positive letter. -/
theorem rebuild_from_pos_cons {p q : Path a b} (s : Step p q)
    (y : SignedStep (A := A) (a := a) (b := b)) (ys : List SignedStep) :
    rebuild_from p (.pos s :: y :: ys) =
      ⟨(rebuild_from q (y :: ys)).1,
        ⟨.vcomp (.step s) (rebuild_from q (y :: ys)).2.1,
          .cons_step s (rebuild_from q (y :: ys)).2.2⟩⟩ := by
  simp [rebuild_from]

/-- One step of `rebuild_from` at a negative letter. -/
theorem rebuild_from_neg_cons {p q : Path a b} (s : Step p q)
    (y : SignedStep (A := A) (a := a) (b := b)) (ys : List SignedStep) :
    rebuild_from q (.neg s :: y :: ys) =
      ⟨(rebuild_from p (y :: ys)).1,
        ⟨.vcomp (.inv (.step s)) (rebuild_from p (y :: ys)).2.1,
          .cons_inv s (rebuild_from p (y :: ys)).2.2⟩⟩ := by
  simp [rebuild_from]

/-- Rebuilding a composable word reaches its end, flattens back to the word, and has
no unit factors. -/
theorem rebuild_from_isSignedWord {p q : Path a b}
    {xs : List (SignedStep (A := A) (a := a) (b := b))} (h : IsSignedWord p xs q) :
    ∃ (d : Derivation₂ p q) (hd : StrictNormalForm d),
      rebuild_from p xs = ⟨q, ⟨d, hd⟩⟩ ∧ flatten d = xs ∧ UnitFreeNormalForm d := by
  induction h with
  | nil p => exact ⟨.refl p, .refl p, rfl, rfl, .refl p⟩
  | @pos p q r s xs h ih =>
      cases xs with
      | nil =>
          cases h
          exact ⟨.step s, .single_step s, by simp [rebuild_from], rfl, .chain (.step s)⟩
      | cons y ys =>
          obtain ⟨d, hd, h₁, h₂, h₃⟩ := ih
          refine ⟨.vcomp (.step s) d, .cons_step s hd, ?_,
            by simp [flatten, h₂], ?_⟩
          · rw [rebuild_from_pos_cons, h₁]
          cases h₃ with
          | refl => simp [flatten] at h₂
          | chain h₃ => exact .chain (.cons_step s h₃)
  | @neg p q r s xs h ih =>
      cases xs with
      | nil =>
          cases h
          exact ⟨.inv (.step s), .single_inv s, by simp [rebuild_from], rfl, .chain (.inv s)⟩
      | cons y ys =>
          obtain ⟨d, hd, h₁, h₂, h₃⟩ := ih
          refine ⟨.vcomp (.inv (.step s)) d, .cons_inv s hd, ?_,
            by simp [flatten, h₂, SignedStep.flip], ?_⟩
          · rw [rebuild_from_neg_cons, h₁]
          cases h₃ with
          | refl => simp [flatten] at h₂
          | chain h₃ => exact .chain (.cons_inv s h₃)

/-- `strict_normalize d` spells exactly the reduced word of `d`, with no unit factors.
The proof shows that the rebuilt word always ends at `q`, so the fallback to
`normalizeDeriv` is never used. -/
theorem strict_normalize_spec {p q : Path a b} (d : Derivation₂ p q) :
    flatten (strict_normalize d) = reduce_signed (flatten d) ∧
      UnitFreeNormalForm (strict_normalize d) := by
  have hw : IsSignedWord p (reduce_signed (flatten d)) q :=
    reduce_signed_aux_isSignedWord _ [] (by simpa using flatten_isSignedWord d)
  obtain ⟨e, he, h₁, h₂, h₃⟩ := rebuild_from_isSignedWord hw
  have : strict_normalize d = e := by
    unfold strict_normalize rebuild
    generalize rebuild_from _ _ = z at h₁ ⊢
    subst h₁
    simp
  rw [this]
  exact ⟨h₂, h₃⟩

/-- A unit-free chain whose word is reduced is irreducible. -/
theorem UnitFreeChain.irreducible_of_reduced {p q : Path a b} {d : Derivation₂ p q}
    (hd : UnitFreeChain d) (hr : reduced (flatten d)) : CoreIrreducible d := by
  induction hd with
  | step s => exact coreIrreducible_step s
  | inv s =>
      intro d' h
      cases h with
      | core h => cases h
      | inv_congr h => exact coreIrreducible_step s h
  | cons_step s hd ih =>
      intro d' h
      cases h with
      | core h =>
          cases h with
          | vcomp_refl_right _ => cases hd
          | vcomp_inv_right _ => simp [flatten, SignedStep.flip, reduced, is_adjacent_inverse] at hr
      | vcomp_left h _ => exact coreIrreducible_step s h
      | vcomp_right _ h => exact ih (reduced_tail hr) h
  | cons_inv s hd ih =>
      intro d' h
      cases h with
      | core h =>
          cases h with
          | vcomp_refl_right _ => cases hd
          | vcomp_inv_left _ => simp [flatten, SignedStep.flip, reduced, is_adjacent_inverse] at hr
          | vcomp_inv_right _ => cases hd
      | vcomp_left h _ =>
          cases h with
          | core h => cases h
          | inv_congr h => exact coreIrreducible_step s h
      | vcomp_right _ h => exact ih (reduced_tail hr) h

/-- **The output of `strict_normalize` is irreducible**: no core step applies anywhere in
it.  This does not say that core rewrites lead from `d` to the output. -/
theorem strict_normalize_coreIrreducible {p q : Path a b} (d : Derivation₂ p q) :
    CoreIrreducible (strict_normalize d) := by
  obtain ⟨h₁, h₂⟩ := strict_normalize_spec d
  have hr : reduced (flatten (strict_normalize d)) := h₁ ▸ reduce_signed_reduced _
  revert hr h₂
  generalize strict_normalize d = e
  intro h₂ hr
  cases h₂ with
  | refl =>
      intro d' h
      cases h with
      | core h => cases h
  | chain h₂ => exact h₂.irreducible_of_reduced hr

/-- The output of `strict_normalize`, with the proof that it is irreducible. -/
noncomputable def normalizeIrreducible {p q : Path a b} (d : Derivation₂ p q) :
    { d' : Derivation₂ p q // CoreIrreducible d' } :=
  ⟨strict_normalize d, strict_normalize_coreIrreducible d⟩

end Contractibility
end OmegaGroupoid
end Path
end ComputationalPaths
