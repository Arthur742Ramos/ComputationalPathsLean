/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic

/-!
# Regular expressions and their languages

Regular expressions over an alphabet, the languages they match, and the laws of
union, concatenation and star on languages.

- The language of a union, concatenation or star of expressions is the union,
  concatenation or star of the languages.
- Languages satisfy the laws of a Kleene algebra: concatenation is associative
  and distributes over union, `L* = ε ∪ L·L*`, `L** = L*`, and the two
  induction rules.
- The derivative of an expression by a letter, and the decision procedure for
  matching that it gives.

## References

- Kozen, "A completeness theorem for Kleene algebras"
- Brzozowski, "Derivatives of regular expressions"
- Sipser, "Introduction to the Theory of Computation"
-/

namespace ComputationalPaths
namespace Path
namespace Computation
namespace RegularPaths

universe u

/-! ## Regular Expression Definition -/

/-- Regular expressions over alphabet Alpha. -/
inductive Regex (Alpha : Type u) : Type u
  | empty : Regex Alpha
  | epsilon : Regex Alpha
  | char : Alpha → Regex Alpha
  | union : Regex Alpha → Regex Alpha → Regex Alpha
  | concat : Regex Alpha → Regex Alpha → Regex Alpha
  | star : Regex Alpha → Regex Alpha

/-- Language of a regex: set of words matched. -/
inductive regexMatch {Alpha : Type u} : Regex Alpha → List Alpha → Prop
  | epsilon : regexMatch .epsilon []
  | char (a : Alpha) : regexMatch (.char a) [a]
  | unionL {r₁ r₂ : Regex Alpha} {w : List Alpha}
      (h : regexMatch r₁ w) : regexMatch (.union r₁ r₂) w
  | unionR {r₁ r₂ : Regex Alpha} {w : List Alpha}
      (h : regexMatch r₂ w) : regexMatch (.union r₁ r₂) w
  | concat {r₁ r₂ : Regex Alpha} {w₁ w₂ : List Alpha}
      (h₁ : regexMatch r₁ w₁) (h₂ : regexMatch r₂ w₂) :
      regexMatch (.concat r₁ r₂) (w₁ ++ w₂)
  | starEmpty {r : Regex Alpha} : regexMatch (.star r) []
  | starStep {r : Regex Alpha} {w₁ w₂ : List Alpha}
      (h₁ : regexMatch r w₁) (h₂ : regexMatch (.star r) w₂) :
      regexMatch (.star r) (w₁ ++ w₂)

/-! ## Languages -/

/-- A language is a set of words (lists over Alpha). -/
def PathLang (Alpha : Type u) := List Alpha → Prop

/-- Language of a regex as a PathLang. -/
def regexLang {Alpha : Type u} (r : Regex Alpha) : PathLang Alpha :=
  fun w => regexMatch r w

/-- Empty language. -/
def emptyLang (Alpha : Type u) : PathLang Alpha := fun _ => False

/-- Epsilon language (contains only the empty word). -/
def epsilonLang (Alpha : Type u) : PathLang Alpha := fun w => w = []

/-- Singleton language. -/
def singletonLang {Alpha : Type u} (a : Alpha) : PathLang Alpha := fun w => w = [a]

/-- Union of two languages. -/
def langUnion {Alpha : Type u} (L₁ L₂ : PathLang Alpha) : PathLang Alpha :=
  fun w => L₁ w ∨ L₂ w

/-- Concatenation of two languages. -/
def langConcat {Alpha : Type u} (L₁ L₂ : PathLang Alpha) : PathLang Alpha :=
  fun w => ∃ w₁ w₂, L₁ w₁ ∧ L₂ w₂ ∧ w = w₁ ++ w₂

/-- Kleene star of a language. -/
inductive langStar {Alpha : Type u} (L : PathLang Alpha) : List Alpha → Prop
  | nil : langStar L []
  | cons {w₁ w₂ : List Alpha} (h₁ : L w₁) (h₂ : langStar L w₂) :
      langStar L (w₁ ++ w₂)

/-! ## Basic facts -/

/-- Empty regex matches nothing. -/
theorem empty_matches_nothing {Alpha : Type u} (w : List Alpha) :
    ¬ regexMatch (Regex.empty : Regex Alpha) w := by
  intro h; cases h

/-- Union is commutative in terms of language membership. -/
theorem union_comm {Alpha : Type u} (L₁ L₂ : PathLang Alpha) (w : List Alpha) :
    langUnion L₁ L₂ w ↔ langUnion L₂ L₁ w := by
  constructor <;> intro h <;> cases h with
  | inl h => exact Or.inr h
  | inr h => exact Or.inl h

/-- Union is associative. -/
theorem union_assoc {Alpha : Type u} (L₁ L₂ L₃ : PathLang Alpha) (w : List Alpha) :
    langUnion (langUnion L₁ L₂) L₃ w ↔ langUnion L₁ (langUnion L₂ L₃) w := by
  constructor <;> intro h
  · cases h with
    | inl h => cases h with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr (Or.inl h)
    | inr h => exact Or.inr (Or.inr h)
  · cases h with
    | inl h => exact Or.inl (Or.inl h)
    | inr h => cases h with
      | inl h => exact Or.inl (Or.inr h)
      | inr h => exact Or.inr h

/-- Union with empty is identity. -/
theorem union_empty_left {Alpha : Type u} (L : PathLang Alpha) (w : List Alpha) :
    langUnion (emptyLang Alpha) L w ↔ L w := by
  constructor
  · intro h; cases h with
    | inl h => exact absurd h (by intro hf; exact hf)
    | inr h => exact h
  · intro h; exact Or.inr h

/-- Concatenation with epsilon on left. -/
theorem concat_epsilon_left {Alpha : Type u} (L : PathLang Alpha) (w : List Alpha) :
    langConcat (epsilonLang Alpha) L w ↔ L w := by
  constructor
  · intro ⟨w₁, w₂, hw₁, hw₂, heq⟩
    simp [epsilonLang] at hw₁
    subst hw₁; simp at heq; subst heq; exact hw₂
  · intro h; exact ⟨[], w, rfl, h, by simp⟩

/-- Concatenation with epsilon on right. -/
theorem concat_epsilon_right {Alpha : Type u} (L : PathLang Alpha) (w : List Alpha) :
    langConcat L (epsilonLang Alpha) w ↔ L w := by
  constructor
  · intro ⟨w₁, w₂, hw₁, hw₂, heq⟩
    simp [epsilonLang] at hw₂
    subst hw₂; simp at heq; subst heq; exact hw₁
  · intro h; exact ⟨w, [], h, rfl, by simp⟩

/-- Star includes the base language. -/
theorem star_includes_base {Alpha : Type u} (L : PathLang Alpha) (w : List Alpha)
    (h : L w) : langStar L w := by
  have := langStar.cons h (langStar.nil)
  simp at this; exact this

/-- Regex size for structural arguments. -/
def regexSize {Alpha : Type u} : Regex Alpha → Nat
  | .empty => 1
  | .epsilon => 1
  | .char _ => 1
  | .union r₁ r₂ => 1 + regexSize r₁ + regexSize r₂
  | .concat r₁ r₂ => 1 + regexSize r₁ + regexSize r₂
  | .star r => 1 + regexSize r

/-- Regex size is always positive. -/
theorem regexSize_pos {Alpha : Type u} (r : Regex Alpha) : 0 < regexSize r := by
  cases r <;> simp [regexSize] <;> omega

/-- The union of r with itself is equivalent. -/
theorem union_idempotent {Alpha : Type u} (r : Regex Alpha) (w : List Alpha) :
    regexMatch (.union r r) w ↔ regexMatch r w := by
  constructor
  · intro h; cases h with
    | unionL h => exact h
    | unionR h => exact h
  · intro h; exact regexMatch.unionL h

/-- Concatenation with empty annihilates. -/
theorem concat_empty_left {Alpha : Type u} (r : Regex Alpha) (w : List Alpha) :
    ¬ regexMatch (.concat .empty r) w := by
  intro h; cases h with
  | concat h₁ _ => cases h₁

/-- Concatenation with empty on right annihilates. -/
theorem concat_empty_right {Alpha : Type u} (r : Regex Alpha) (w : List Alpha) :
    ¬ regexMatch (.concat r .empty) w := by
  intro h; cases h with
  | concat _ h₂ => cases h₂

/-- The language of a union is the union of the languages. -/
theorem regex_union_lang {Alpha : Type u} (r₁ r₂ : Regex Alpha) (w : List Alpha) :
    regexLang (.union r₁ r₂) w ↔ langUnion (regexLang r₁) (regexLang r₂) w := by
  constructor
  · intro h; cases h with
    | unionL h => exact Or.inl h
    | unionR h => exact Or.inr h
  · intro h; cases h with
    | inl h => exact regexMatch.unionL h
    | inr h => exact regexMatch.unionR h

/-- Language star is monotone: if L₁ ⊆ L₂ then L₁* ⊆ L₂*. -/
theorem langStar_mono {Alpha : Type u} (L₁ L₂ : PathLang Alpha)
    (hsub : ∀ w, L₁ w → L₂ w) (w : List Alpha) (h : langStar L₁ w) :
    langStar L₂ w := by
  induction h with
  | nil => exact langStar.nil
  | cons h₁ _ ih => exact langStar.cons (hsub _ h₁) ih

/-- Concatenation of two star words is in star. -/
theorem star_concat_star {Alpha : Type u} (L : PathLang Alpha)
    (u₁ u₂ : List Alpha) (h₁ : langStar L u₁) (h₂ : langStar L u₂) :
    langStar L (u₁ ++ u₂) := by
  induction h₁ generalizing u₂ with
  | nil => simpa
  | @cons v₁ v₂ hv _ ihv =>
    rw [show v₁ ++ v₂ ++ u₂ = v₁ ++ (v₂ ++ u₂) from List.append_assoc v₁ v₂ u₂]
    exact langStar.cons hv (ihv u₂ h₂)

/-- Star of star is star (one direction): langStar (langStar L) ⊆ langStar L. -/
theorem star_star_sub {Alpha : Type u} (L : PathLang Alpha) (w : List Alpha)
    (h : langStar (langStar L) w) : langStar L w := by
  induction h with
  | nil => exact langStar.nil
  | @cons w₁ w₂ h₁ _ ih => exact star_concat_star L w₁ w₂ h₁ ih

/-! ## The languages of compound expressions -/

/-- The language of a concatenation is the concatenation of the languages. -/
theorem regex_concat_lang {Alpha : Type u} (r₁ r₂ : Regex Alpha) (w : List Alpha) :
    regexLang (.concat r₁ r₂) w ↔ langConcat (regexLang r₁) (regexLang r₂) w := by
  constructor
  · intro h; cases h with
    | concat h₁ h₂ => exact ⟨_, _, h₁, h₂, rfl⟩
  · rintro ⟨w₁, w₂, h₁, h₂, rfl⟩
    exact regexMatch.concat h₁ h₂

/-- The language of a star is the star of the language. -/
theorem regex_star_lang {Alpha : Type u} (r : Regex Alpha) (w : List Alpha) :
    regexLang (.star r) w ↔ langStar (regexLang r) w := by
  constructor
  · intro h
    change regexMatch (.star r) w at h
    generalize e : Regex.star r = s at h
    induction h with
    | starEmpty => exact langStar.nil
    | starStep h₁ _ _ ih =>
      cases e
      exact langStar.cons h₁ (ih rfl)
    | _ => cases e
  · intro h
    induction h with
    | nil => exact regexMatch.starEmpty
    | cons h₁ _ ih => exact regexMatch.starStep h₁ ih

/-- The star of the empty expression matches exactly the empty word. -/
theorem star_empty_nil {Alpha : Type u} (w : List Alpha) :
    regexMatch (.star (Regex.empty : Regex Alpha)) w ↔ w = [] := by
  constructor
  · intro h
    cases h with
    | starEmpty => rfl
    | starStep h₁ _ => cases h₁
  · rintro rfl
    exact regexMatch.starEmpty

/-! ## Kleene algebra laws -/

/-- Concatenation is associative. -/
theorem concat_assoc {Alpha : Type u} (L₁ L₂ L₃ : PathLang Alpha) (w : List Alpha) :
    langConcat (langConcat L₁ L₂) L₃ w ↔ langConcat L₁ (langConcat L₂ L₃) w := by
  constructor
  · rintro ⟨_, c, ⟨a, b, ha, hb, rfl⟩, hc, rfl⟩
    exact ⟨a, b ++ c, ha, ⟨b, c, hb, hc, rfl⟩, List.append_assoc a b c⟩
  · rintro ⟨a, _, ha, ⟨b, c, hb, hc, rfl⟩, rfl⟩
    exact ⟨a ++ b, c, ⟨a, b, ha, hb, rfl⟩, hc, (List.append_assoc a b c).symm⟩

/-- Concatenation distributes over union on the left. -/
theorem concat_union_distrib_left {Alpha : Type u} (L₁ L₂ L₃ : PathLang Alpha)
    (w : List Alpha) :
    langConcat L₁ (langUnion L₂ L₃) w ↔
      langUnion (langConcat L₁ L₂) (langConcat L₁ L₃) w := by
  constructor
  · rintro ⟨a, b, ha, hb | hb, e⟩
    · exact Or.inl ⟨a, b, ha, hb, e⟩
    · exact Or.inr ⟨a, b, ha, hb, e⟩
  · rintro (⟨a, b, ha, hb, e⟩ | ⟨a, b, ha, hb, e⟩)
    · exact ⟨a, b, ha, Or.inl hb, e⟩
    · exact ⟨a, b, ha, Or.inr hb, e⟩

/-- Concatenation distributes over union on the right. -/
theorem concat_union_distrib_right {Alpha : Type u} (L₁ L₂ L₃ : PathLang Alpha)
    (w : List Alpha) :
    langConcat (langUnion L₁ L₂) L₃ w ↔
      langUnion (langConcat L₁ L₃) (langConcat L₂ L₃) w := by
  constructor
  · rintro ⟨a, b, ha | ha, hb, e⟩
    · exact Or.inl ⟨a, b, ha, hb, e⟩
    · exact Or.inr ⟨a, b, ha, hb, e⟩
  · rintro (⟨a, b, ha, hb, e⟩ | ⟨a, b, ha, hb, e⟩)
    · exact ⟨a, b, Or.inl ha, hb, e⟩
    · exact ⟨a, b, Or.inr ha, hb, e⟩

/-- `L* = ε ∪ L·L*`. -/
theorem star_unfold {Alpha : Type u} (L : PathLang Alpha) (w : List Alpha) :
    langStar L w ↔ langUnion (epsilonLang Alpha) (langConcat L (langStar L)) w := by
  constructor
  · intro h
    cases h with
    | nil => exact Or.inl rfl
    | cons h₁ h₂ => exact Or.inr ⟨_, _, h₁, h₂, rfl⟩
  · rintro (h | ⟨a, b, ha, hb, rfl⟩)
    · change w = [] at h
      subst h
      exact langStar.nil
    · exact langStar.cons ha hb

/-- `L·X ⊆ X` implies `L*·X ⊆ X`. -/
theorem star_induction_left {Alpha : Type u} (L X : PathLang Alpha)
    (hX : ∀ w, langConcat L X w → X w) (w : List Alpha)
    (h : langConcat (langStar L) X w) : X w := by
  obtain ⟨u, v, hu, hv, rfl⟩ := h
  induction hu with
  | nil => exact hv
  | @cons w₁ w₂ h₁ _ ih =>
    exact hX _ ⟨w₁, w₂ ++ v, h₁, ih, List.append_assoc w₁ w₂ v⟩

/-- `X·L ⊆ X` implies `X·L* ⊆ X`. -/
theorem star_induction_right {Alpha : Type u} (L X : PathLang Alpha)
    (hX : ∀ w, langConcat X L w → X w) (w : List Alpha)
    (h : langConcat X (langStar L) w) : X w := by
  obtain ⟨u, v, hu, hv, rfl⟩ := h
  induction hv generalizing u with
  | nil => rwa [List.append_nil]
  | @cons w₁ w₂ h₁ _ ih =>
    rw [← List.append_assoc]
    exact ih _ (hX _ ⟨u, w₁, hu, h₁, rfl⟩)

/-- `L** = L*`. -/
theorem star_star {Alpha : Type u} (L : PathLang Alpha) (w : List Alpha) :
    langStar (langStar L) w ↔ langStar L w :=
  ⟨star_star_sub L w, star_includes_base (langStar L) w⟩

/-! ## The laws as computational paths between languages -/

/-- The language of a concatenation, as a path between languages. -/
noncomputable def regexLang_concat_path {Alpha : Type u} (r₁ r₂ : Regex Alpha) :
    Path (regexLang (.concat r₁ r₂)) (langConcat (regexLang r₁) (regexLang r₂)) :=
  Path.stepChain (funext fun w => propext (regex_concat_lang r₁ r₂ w))

/-- The language of a star, as a path between languages. -/
noncomputable def regexLang_star_path {Alpha : Type u} (r : Regex Alpha) :
    Path (regexLang (.star r)) (langStar (regexLang r)) :=
  Path.stepChain (funext fun w => propext (regex_star_lang r w))

/-- `L** = L*`, as a path between languages. -/
noncomputable def star_star_path {Alpha : Type u} (L : PathLang Alpha) :
    Path (A := List Alpha → Prop) (langStar (langStar L)) (langStar L) :=
  Path.stepChain (funext fun w => propext (star_star L w))

/-! ## Derivatives -/

/-- Whether an expression matches the empty word. -/
def nullable {Alpha : Type u} : Regex Alpha → Bool
  | .empty => false
  | .epsilon => true
  | .char _ => false
  | .union r₁ r₂ => nullable r₁ || nullable r₂
  | .concat r₁ r₂ => nullable r₁ && nullable r₂
  | .star _ => true

/-- The Brzozowski derivative of an expression by a letter.  The result is not
simplified, so repeated derivatives can grow exponentially: the decision procedure
below is not an efficient matcher. -/
def regexDeriv {Alpha : Type u} [DecidableEq Alpha] (a : Alpha) :
    Regex Alpha → Regex Alpha
  | .empty => .empty
  | .epsilon => .empty
  | .char b => if a = b then .epsilon else .empty
  | .union r₁ r₂ => .union (regexDeriv a r₁) (regexDeriv a r₂)
  | .concat r₁ r₂ =>
      if nullable r₁ then
        .union (.concat (regexDeriv a r₁) r₂) (regexDeriv a r₂)
      else .concat (regexDeriv a r₁) r₂
  | .star r => .concat (regexDeriv a r) (.star r)

theorem nullable_iff {Alpha : Type u} (r : Regex Alpha) :
    nullable r = true ↔ regexMatch r [] := by
  induction r with
  | empty => exact ⟨fun h => (Bool.false_ne_true h).elim,
      fun h => (empty_matches_nothing _ h).elim⟩
  | epsilon => exact ⟨fun _ => regexMatch.epsilon, fun _ => rfl⟩
  | char a => exact ⟨fun h => (Bool.false_ne_true h).elim, fun h => by cases h⟩
  | union r₁ r₂ ih₁ ih₂ =>
    rw [nullable, Bool.or_eq_true, ih₁, ih₂]
    exact (regex_union_lang r₁ r₂ []).symm
  | concat r₁ r₂ ih₁ ih₂ =>
    rw [nullable, Bool.and_eq_true, ih₁, ih₂]
    refine Iff.trans ?_ (regex_concat_lang r₁ r₂ []).symm
    constructor
    · intro h
      exact ⟨[], [], h.1, h.2, rfl⟩
    · rintro ⟨w₁, w₂, h₁, h₂, e⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e.symm
      exact ⟨h₁, h₂⟩
  | star r _ => exact ⟨fun _ => regexMatch.starEmpty, fun _ => rfl⟩

/-- A nonempty word of `L*` begins with a nonempty word of `L`. -/
theorem langStar_cons_split {Alpha : Type u} (L : PathLang Alpha) (a : Alpha)
    (w : List Alpha) (h : langStar L (a :: w)) :
    ∃ w₁ w₂, L (a :: w₁) ∧ langStar L w₂ ∧ w = w₁ ++ w₂ := by
  generalize e : a :: w = v at h
  induction h generalizing w with
  | nil => cases e
  | @cons v₁ v₂ h₁ h₂ ih =>
    cases v₁ with
    | nil => exact ih w e
    | cons b t =>
      injection e with e₁ e₂
      subst e₁
      exact ⟨t, v₂, h₁, h₂, e₂⟩

/-- The derivative by `a` matches `w` exactly when the expression matches
`a :: w`. -/
theorem regexDeriv_iff {Alpha : Type u} [DecidableEq Alpha] (a : Alpha)
    (r : Regex Alpha) (w : List Alpha) :
    regexMatch (regexDeriv a r) w ↔ regexMatch r (a :: w) := by
  induction r generalizing w with
  | empty => exact ⟨fun h => (empty_matches_nothing _ h).elim,
      fun h => (empty_matches_nothing _ h).elim⟩
  | epsilon => exact ⟨fun h => (empty_matches_nothing _ h).elim, fun h => by cases h⟩
  | char b =>
    simp only [regexDeriv]
    split
    next e =>
      subst e
      constructor
      · intro h; cases h; exact regexMatch.char a
      · intro h; cases h; exact regexMatch.epsilon
    next e =>
      constructor
      · intro h; exact (empty_matches_nothing _ h).elim
      · intro h; cases h; exact (e rfl).elim
  | union r₁ r₂ ih₁ ih₂ =>
    refine (regex_union_lang _ _ w).trans
      (Iff.trans ?_ (regex_union_lang r₁ r₂ (a :: w)).symm)
    exact or_congr (ih₁ w) (ih₂ w)
  | concat r₁ r₂ ih₁ ih₂ =>
    have split : regexMatch (.concat r₁ r₂) (a :: w) ↔
        regexMatch (.concat (regexDeriv a r₁) r₂) w ∨
          (nullable r₁ = true ∧ regexMatch (regexDeriv a r₂) w) := by
      constructor
      · intro h
        obtain ⟨w₁, w₂, h₁, h₂, e⟩ := (regex_concat_lang r₁ r₂ _).mp h
        cases w₁ with
        | nil =>
          rw [List.nil_append] at e
          subst e
          exact Or.inr ⟨(nullable_iff r₁).mpr h₁, (ih₂ w).mpr h₂⟩
        | cons b t =>
          injection e with e₁ e₂
          subst e₁ e₂
          exact Or.inl (regexMatch.concat ((ih₁ t).mpr h₁) h₂)
      · rintro (h | ⟨hn, h⟩)
        · obtain ⟨w₁, w₂, h₁, h₂, e⟩ := (regex_concat_lang _ r₂ w).mp h
          subst e
          exact regexMatch.concat ((ih₁ w₁).mp h₁) h₂
        · exact regexMatch.concat ((nullable_iff r₁).mp hn) ((ih₂ w).mp h)
    rw [split, regexDeriv]
    split
    next hn =>
      refine (regex_union_lang _ _ w).trans ?_
      exact or_congr Iff.rfl ⟨fun h => ⟨hn, h⟩, fun h => h.2⟩
    next hn =>
      exact ⟨Or.inl, fun h => h.elim id fun k => (hn k.1).elim⟩
  | star r ih =>
    constructor
    · intro h
      obtain ⟨w₁, w₂, h₁, h₂, e⟩ := (regex_concat_lang _ _ w).mp h
      subst e
      exact regexMatch.starStep ((ih w₁).mp h₁) h₂
    · intro h
      obtain ⟨w₁, w₂, h₁, h₂, e⟩ :=
        langStar_cons_split (regexLang r) a w ((regex_star_lang r _).mp h)
      subst e
      exact regexMatch.concat ((ih w₁).mpr h₁) ((regex_star_lang r w₂).mpr h₂)

/-- Matching by taking derivatives letter by letter. -/
def regexAccepts {Alpha : Type u} [DecidableEq Alpha] (r : Regex Alpha) :
    List Alpha → Bool
  | [] => nullable r
  | a :: w => regexAccepts (regexDeriv a r) w

/-- The procedure is correct, so matching is decidable. -/
theorem regexAccepts_iff {Alpha : Type u} [DecidableEq Alpha] (r : Regex Alpha)
    (w : List Alpha) : regexAccepts r w = true ↔ regexMatch r w := by
  induction w generalizing r with
  | nil => exact nullable_iff r
  | cons a w ih => exact (ih _).trans (regexDeriv_iff a r w)

instance {Alpha : Type u} [DecidableEq Alpha] (r : Regex Alpha) (w : List Alpha) :
    Decidable (regexMatch r w) :=
  decidable_of_iff _ (regexAccepts_iff r w)

/-- `(01)*` over the letters `false`, `true`. -/
def alternating : Regex Bool :=
  .star (.concat (.char false) (.char true))

example : regexMatch alternating [false, true, false, true] := by decide

example : ¬ regexMatch alternating [false, true, false] := by decide

end RegularPaths
end Computation
end Path
end ComputationalPaths
