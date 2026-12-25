/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid.Derivation

/-!
# Normal forms of derivations

The normalization of 2-cells: `normalizeDeriv` for the groupoid laws, and `strict_normalize`,
which also cancels a step against its inverse.
-/

namespace ComputationalPaths
namespace Path
namespace OmegaGroupoid

universe u
variable {A : Type u}

/-! ## Contractibility at Level 3

Contractibility is obtained by composing normalization bridges with an explicit
diamond filler between normalized representatives.
-/

section Contractibility

variable {a b : A}

/-- Strict normal forms for `Derivation₂`: refl or right-associated signed atomic steps.

A trailing unit is allowed, as in `.vcomp (.step s) (.refl _)`, and so are adjacent
inverse steps.  `UnitFreeNormalForm` excludes the first, and `CoreIrreducible` says
that no core rewrite applies. -/
inductive StrictNormalForm : {p q : Path a b} → Derivation₂ p q → Prop where
  | refl (p : Path a b) : StrictNormalForm (.refl p)
  | single_step {p q : Path a b} (s : Step p q) : StrictNormalForm (.step s)
  | single_inv {p q : Path a b} (s : Step p q) : StrictNormalForm (.inv (.step s))
  | cons_step {p q r : Path a b} (s : Step p q) {rest : Derivation₂ q r} :
      StrictNormalForm rest → StrictNormalForm (.vcomp (.step s) rest)
  | cons_inv {p q r : Path a b} (s : Step p q) {rest : Derivation₂ p r} :
      StrictNormalForm rest → StrictNormalForm (.vcomp (.inv (.step s)) rest)

/-- Extract the tail witness from a strict `cons_step` normal form. -/
theorem strict_tail_of_cons_step {p q r : Path a b} {s : Step p q}
    {rest : Derivation₂ q r}
    (h : StrictNormalForm (.vcomp (.step s) rest)) :
    StrictNormalForm rest := by
  cases h with
  | cons_step _ hrest => exact hrest

/-- Extract the tail witness from a strict `cons_inv` normal form. -/
theorem strict_tail_of_cons_inv {p q r : Path a b} {s : Step p q}
    {rest : Derivation₂ p r}
    (h : StrictNormalForm (.vcomp (.inv (.step s)) rest)) :
    StrictNormalForm rest := by
  cases h with
  | cons_inv _ hrest => exact hrest

/-- Prepending a positive atomic step preserves strict normal form. -/
theorem strict_prepend_step {p q r : Path a b} (s : Step p q)
    {d : Derivation₂ q r} (hd : StrictNormalForm d) :
    StrictNormalForm (.vcomp (.step s) d) :=
  StrictNormalForm.cons_step s hd

/-- Prepending a negative atomic step preserves strict normal form. -/
theorem strict_prepend_inv {p q r : Path a b} (s : Step p q)
    {d : Derivation₂ p r} (hd : StrictNormalForm d) :
    StrictNormalForm (.vcomp (.inv (.step s)) d) :=
  StrictNormalForm.cons_inv s hd

/-- Core normalization steps (groupoid fragment only), at the root of a derivation.
`CoreRewrite` below applies them anywhere inside it. -/
inductive CoreStep : {p q : Path a b} → Derivation₂ p q → Derivation₂ p q → Type (u + 2) where
  | vcomp_refl_left {p q : Path a b} (d : Derivation₂ p q) :
      CoreStep (.vcomp (.refl p) d) d
  | vcomp_refl_right {p q : Path a b} (d : Derivation₂ p q) :
      CoreStep (.vcomp d (.refl q)) d
  | vcomp_assoc {p q r s : Path a b}
      (d₁ : Derivation₂ p q) (d₂ : Derivation₂ q r) (d₃ : Derivation₂ r s) :
      CoreStep (.vcomp (.vcomp d₁ d₂) d₃) (.vcomp d₁ (.vcomp d₂ d₃))
  | inv_inv {p q : Path a b} (d : Derivation₂ p q) :
      CoreStep (.inv (.inv d)) d
  | vcomp_inv_left {p q : Path a b} (d : Derivation₂ p q) :
      CoreStep (.vcomp (.inv d) d) (.refl q)
  | vcomp_inv_right {p q : Path a b} (d : Derivation₂ p q) :
      CoreStep (.vcomp d (.inv d)) (.refl p)
  | inv_vcomp {p q r : Path a b} (d₁ : Derivation₂ p q) (d₂ : Derivation₂ q r) :
      CoreStep (.inv (.vcomp d₁ d₂)) (.vcomp (.inv d₂) (.inv d₁))
  | inv_refl {p : Path a b} :
      CoreStep (.inv (.refl p)) (.refl p)

/-- KBO-style weight used to orient `CoreStep`. -/
@[simp] noncomputable def kboWeight {p q : Path a b} : Derivation₂ p q → Nat
  | .refl _ => 1
  | .step _ => 1
  | .inv d => 2 * kboWeight d + 1
  | .vcomp d₁ d₂ => kboWeight d₁ + kboWeight d₂ + 2

/-- Secondary complexity component for lexicographic decrease. -/
@[simp] noncomputable def redexCount {p q : Path a b} : Derivation₂ p q → Nat
  | .refl _ => 0
  | .step _ => 0
  | .inv d => redexCount d
  | .vcomp d₁ d₂ => redexCount d₁ + redexCount d₂ + kboWeight d₁

theorem kboWeight_pos {p q : Path a b} (d : Derivation₂ p q) : 0 < kboWeight d := by
  induction d with
  | refl _ => simp [kboWeight]
  | step _ => simp [kboWeight]
  | inv _ _ => simp [kboWeight]
  | vcomp _ _ _ _ => simp [kboWeight]

/-- Every core step decreases the lexicographic measure `(kboWeight, redexCount)`. -/
theorem core_step_decreases {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (h : CoreStep d₁ d₂) :
    (kboWeight d₂ < kboWeight d₁) ∨
      (kboWeight d₂ = kboWeight d₁ ∧ redexCount d₂ < redexCount d₁) := by
  cases h with
  | vcomp_refl_left d =>
      left
      simp [kboWeight]
      omega
  | vcomp_refl_right d =>
      left
      simp [kboWeight]
      omega
  | vcomp_assoc d₁ d₂ d₃ =>
      right
      constructor
      · simp [kboWeight]
        omega
      · simp [redexCount, kboWeight]
        omega
  | inv_inv d =>
      left
      simp [kboWeight]
      omega
  | vcomp_inv_left d =>
      left
      simp [kboWeight]
  | vcomp_inv_right d =>
      left
      simp [kboWeight]
  | inv_vcomp d₁ d₂ =>
      left
      simp [kboWeight]
      omega
  | inv_refl =>
      left
      simp [kboWeight]

/-- Core steps are acyclic: no pair of opposite one-step rewrites exists. -/
theorem no_bidirectional_core_step {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (h₁₂ : CoreStep d₁ d₂) (h₂₁ : CoreStep d₂ d₁) : False := by
  have dec₁₂ := core_step_decreases h₁₂
  have dec₂₁ := core_step_decreases h₂₁
  rcases dec₁₂ with hlt₁₂ | ⟨heq₁₂, hred₁₂⟩
  · rcases dec₂₁ with hlt₂₁ | ⟨heq₂₁, _hred₂₁⟩
    · exact Nat.lt_asymm hlt₁₂ hlt₂₁
    · exact (Nat.ne_of_lt hlt₁₂) heq₂₁.symm
  · rcases dec₂₁ with hlt₂₁ | ⟨heq₂₁, hred₂₁⟩
    · exact (Nat.ne_of_lt hlt₂₁) heq₁₂.symm
    · exact Nat.lt_asymm hred₁₂ hred₂₁

/-- Signed atomic rewrite steps, used to linearize `Derivation₂` trees. -/
inductive SignedStep : Type (u + 2) where
  | pos {p q : Path a b} : Step p q → SignedStep
  | neg {p q : Path a b} : Step p q → SignedStep

namespace SignedStep

/-- Flip orientation of a signed step. -/
noncomputable def flip :
    SignedStep (A := A) (a := a) (b := b) →
    SignedStep (A := A) (a := a) (b := b)
  | .pos s => .neg s
  | .neg s => .pos s

end SignedStep

/-- Flatten a `Derivation₂` into a linear signed-step word. -/
noncomputable def flatten {p q : Path a b} :
    Derivation₂ p q → List (SignedStep (A := A) (a := a) (b := b))
  | .refl _ => []
  | .step s => [.pos s]
  | .inv d => (flatten d).reverse.map SignedStep.flip
  | .vcomp d₁ d₂ => flatten d₁ ++ flatten d₂

/-- Detect whether two adjacent signed steps are inverse pairs. -/
noncomputable def is_adjacent_inverse :
    SignedStep (A := A) (a := a) (b := b) →
    SignedStep (A := A) (a := a) (b := b) → Bool
  | x, y =>
      by
        classical
        exact if SignedStep.flip x = y then true else false

/-- Stack-style reducer that cancels adjacent inverse signed-step pairs. -/
noncomputable def reduce_signed_aux :
    List (SignedStep (A := A) (a := a) (b := b)) →
    List (SignedStep (A := A) (a := a) (b := b)) →
    List (SignedStep (A := A) (a := a) (b := b))
  | acc, [] => acc.reverse
  | [], x :: xs => reduce_signed_aux [x] xs
  | y :: ys, x :: xs =>
      if is_adjacent_inverse y x then
        reduce_signed_aux ys xs
      else
        reduce_signed_aux (x :: y :: ys) xs

/-- Reduce signed-step words by cancelling adjacent inverse pairs. -/
noncomputable def reduce_signed
    (xs : List (SignedStep (A := A) (a := a) (b := b))) :
    List (SignedStep (A := A) (a := a) (b := b)) :=
  reduce_signed_aux [] xs

/-- Interpret one signed step as an atomic `Derivation₂`. -/
noncomputable def signed_to_derivation :
    SignedStep (A := A) (a := a) (b := b) →
    Σ p q : Path a b, Derivation₂ p q
  | .pos s => ⟨_, _, .step s⟩
  | .neg s => ⟨_, _, .inv (.step s)⟩

/-- Rebuild a right-associated derivation from a signed-step word, anchored at `start`. -/
noncomputable def rebuild_from (start : Path a b) :
    List (SignedStep (A := A) (a := a) (b := b)) →
    Σ finish : Path a b, { d : Derivation₂ start finish // StrictNormalForm d }
  | [] => ⟨start, ⟨.refl start, .refl start⟩⟩
  | (.pos (p := p₀) (q := q₀) s) :: xs =>
      by
        classical
        by_cases hs : p₀ = start
        · cases hs
          cases xs with
          | nil =>
              exact ⟨q₀, ⟨.step s, .single_step s⟩⟩
          | cons y ys =>
              rcases rebuild_from q₀ (y :: ys) with ⟨finish, rest⟩
              exact ⟨finish, ⟨.vcomp (.step s) rest.1, .cons_step s rest.2⟩⟩
        · exact ⟨start, ⟨.refl start, .refl start⟩⟩
  | (.neg (p := p₀) (q := q₀) s) :: xs =>
      by
        classical
        by_cases hs : q₀ = start
        · cases hs
          cases xs with
          | nil =>
              exact ⟨p₀, ⟨.inv (.step s), .single_inv s⟩⟩
          | cons y ys =>
              rcases rebuild_from p₀ (y :: ys) with ⟨finish, rest⟩
              exact ⟨finish, ⟨.vcomp (.inv (.step s)) rest.1, .cons_inv s rest.2⟩⟩
        · exact ⟨start, ⟨.refl start, .refl start⟩⟩

/-- Rebuild at fixed endpoints, using `fallback` if endpoint recovery fails. -/
noncomputable def rebuild {p q : Path a b}
    (fallback : Derivation₂ p q)
    (xs : List (SignedStep (A := A) (a := a) (b := b))) : Derivation₂ p q := by
  rcases rebuild_from (start := p) xs with ⟨q', d'⟩
  classical
  by_cases hq : q' = q
  · cases hq
    exact d'.1
  · exact fallback

/-- Reduced signed-step words contain no adjacent inverse pair. -/
def reduced (xs : List (SignedStep (A := A) (a := a) (b := b))) : Prop :=
  match xs with
  | x :: y :: ys => is_adjacent_inverse x y = false ∧ reduced (y :: ys)
  | _ => True

/-- Rebuilding from a signed-step word always yields a strict normal form. -/
theorem rebuild_from_is_strict
    (start : Path a b)
    (xs : List (SignedStep (A := A) (a := a) (b := b))) :
    StrictNormalForm (rebuild_from (start := start) xs).2.1 :=
  (rebuild_from (start := start) xs).2.2

/-- If fallback is strict, rebuilding at fixed endpoints is strict. -/
theorem rebuild_reduced_is_strict
    {p q : Path a b}
    (fallback : Derivation₂ p q)
    (hfb : StrictNormalForm fallback)
    {xs : List (SignedStep (A := A) (a := a) (b := b))} :
    reduced xs → StrictNormalForm (rebuild (fallback := fallback) xs) := by
  intro _hred
  unfold rebuild
  rcases h : rebuild_from (start := p) xs with ⟨q', d'⟩
  by_cases hq : q' = q
  · cases hq
    simpa [h] using d'.2
  · simpa [h, hq] using hfb

/-- Boolean checker for whether a signed-step list still has adjacent inverse pairs. -/
noncomputable def has_adjacent_inverse :
    List (SignedStep (A := A) (a := a) (b := b)) → Bool
  | x :: y :: xs => is_adjacent_inverse x y || has_adjacent_inverse (y :: xs)
  | _ => false

section SignedStepReducerChecks

variable {p q r : Path a b}

example (s : Step p q) :
    reduce_signed [SignedStep.pos s, SignedStep.neg s] = [] := by
  classical
  simp [reduce_signed, reduce_signed_aux, is_adjacent_inverse, SignedStep.flip]

example (s : Step p q) :
    has_adjacent_inverse (reduce_signed [SignedStep.pos s, SignedStep.neg s]) = false := by
  classical
  simp [reduce_signed, reduce_signed_aux, has_adjacent_inverse, is_adjacent_inverse,
    SignedStep.flip]

example (s : Step p q) (t : Step q r) :
    reduce_signed [SignedStep.pos s, SignedStep.pos t, SignedStep.neg t] = [SignedStep.pos s] := by
  classical
  simp [reduce_signed, reduce_signed_aux, is_adjacent_inverse, SignedStep.flip]

example (s : Step p q) (t : Step q r) :
    has_adjacent_inverse (reduce_signed [SignedStep.pos s, SignedStep.pos t, SignedStep.neg t]) =
    false := by
  classical
  simp [reduce_signed, reduce_signed_aux, has_adjacent_inverse, is_adjacent_inverse,
    SignedStep.flip]

end SignedStepReducerChecks

/-- Atomic normal-form fragments: one step, possibly inverted. -/
noncomputable def IsNormalAtom {p q : Path a b} : Derivation₂ p q → Prop
  | .step _ => True
  | .inv (.step _) => True
  | _ => False

/-- Right-associated chains of atomic fragments, with no unit factors. -/
noncomputable def IsNormalChain {p q : Path a b} : Derivation₂ p q → Prop
  | .step _ => True
  | .inv (.step _) => True
  | .vcomp d₁ d₂ => IsNormalAtom d₁ ∧ IsNormalChain d₂
  | _ => False

/-- Normal forms are either `refl` or a right-associated atomic chain. -/
noncomputable def IsNormalForm {p q : Path a b} (d : Derivation₂ p q) : Prop :=
  match d with
  | .refl _ => True
  | d' => IsNormalChain d'

/-- Packaged normal-form witness. -/
abbrev NormalDerivation₂ {p q : Path a b} := { d : Derivation₂ p q // IsNormalForm d }

/-- Normalize vertical composition by removing units and right-associating. -/
noncomputable def normalize_vcomp {p q r : Path a b} :
    Derivation₂ p q → Derivation₂ q r → Derivation₂ p r
  | .refl _, d => d
  | d, .refl _ => d
  | .vcomp d₁ d₂, d₃ => normalize_vcomp d₁ (normalize_vcomp d₂ d₃)
  | d₁, d₂ => .vcomp d₁ d₂

mutual
  /-- Recursive normalizer for `Derivation₂`.
  Criteria: right-assoc, no `inv (inv _)`, no unit factors, inverse distributed. -/
  noncomputable def normalizeDeriv {p q : Path a b} : Derivation₂ p q → Derivation₂ p q
    | .refl p => .refl p
    | .step s => .step s
    | .inv d => normalizeInv d
    | .vcomp d₁ d₂ => normalize_vcomp (normalizeDeriv d₁) (normalizeDeriv d₂)

  /-- Normalizer for inverse forms, distributing `inv` recursively. -/
  noncomputable def normalizeInv {p q : Path a b} : Derivation₂ p q → Derivation₂ q p
    | .refl p => .refl p
    | .step s => .inv (.step s)
    | .inv d => normalizeDeriv d
    | .vcomp d₁ d₂ => normalize_vcomp (normalizeInv d₂) (normalizeInv d₁)
end

/-- Left-prepending a positive atomic step preserves strict normal form under `normalize_vcomp`. -/
theorem normalize_vcomp_step_left_is_strict
    {p q r : Path a b}
    (s : Step p q) {d : Derivation₂ q r}
    (hd : StrictNormalForm d) :
    StrictNormalForm (normalize_vcomp (.step s) d) := by
  cases hd with
  | refl _ =>
      simpa [normalize_vcomp] using (StrictNormalForm.single_step s)
  | single_step t =>
      simpa [normalize_vcomp] using
        (StrictNormalForm.cons_step (s := s) (StrictNormalForm.single_step t))
  | single_inv t =>
      simpa [normalize_vcomp] using
        (StrictNormalForm.cons_step (s := s) (StrictNormalForm.single_inv t))
  | cons_step t hrest =>
      simpa [normalize_vcomp] using
        (StrictNormalForm.cons_step (s := s) (StrictNormalForm.cons_step (s := t) hrest))
  | cons_inv t hrest =>
      simpa [normalize_vcomp] using
        (StrictNormalForm.cons_step (s := s) (StrictNormalForm.cons_inv (s := t) hrest))

/-- Left-prepending a negative atomic step preserves strict normal form under `normalize_vcomp`. -/
theorem normalize_vcomp_inv_left_is_strict
    {p q r : Path a b}
    (s : Step p q) {d : Derivation₂ p r}
    (hd : StrictNormalForm d) :
    StrictNormalForm (normalize_vcomp (.inv (.step s)) d) := by
  cases hd with
  | refl _ =>
      simpa [normalize_vcomp] using (StrictNormalForm.single_inv s)
  | single_step t =>
      simpa [normalize_vcomp] using
        (StrictNormalForm.cons_inv (s := s) (StrictNormalForm.single_step t))
  | single_inv t =>
      simpa [normalize_vcomp] using
        (StrictNormalForm.cons_inv (s := s) (StrictNormalForm.single_inv t))
  | cons_step t hrest =>
      simpa [normalize_vcomp] using
        (StrictNormalForm.cons_inv (s := s) (StrictNormalForm.cons_step (s := t) hrest))
  | cons_inv t hrest =>
      simpa [normalize_vcomp] using
        (StrictNormalForm.cons_inv (s := s) (StrictNormalForm.cons_inv (s := t) hrest))

/-- `normalize_vcomp` preserves strict normal forms. -/
theorem normalize_vcomp_is_strict
    {p q r : Path a b}
    {d₁ : Derivation₂ p q} {d₂ : Derivation₂ q r}
    (h₁ : StrictNormalForm d₁) (h₂ : StrictNormalForm d₂) :
    StrictNormalForm (normalize_vcomp d₁ d₂) := by
  induction d₁ with
  | refl p =>
      simpa [normalize_vcomp] using h₂
  | step s =>
      exact normalize_vcomp_step_left_is_strict s h₂
  | inv d ih =>
      cases h₁ with
      | single_inv s =>
          simpa using normalize_vcomp_inv_left_is_strict s h₂
  | vcomp dL dR ihL ihR =>
      cases h₁ with
      | cons_step s hrest =>
          cases d₂ with
          | refl _ =>
              simpa [normalize_vcomp] using
                (StrictNormalForm.cons_step (s := s) hrest)
          | step t =>
              have hmid : StrictNormalForm (normalize_vcomp dR (.step t)) := ihR hrest h₂
              simpa [normalize_vcomp] using
                (normalize_vcomp_step_left_is_strict (s := s) hmid)
          | inv e =>
              have hmid : StrictNormalForm (normalize_vcomp dR (.inv e)) := ihR hrest h₂
              simpa [normalize_vcomp] using
                (normalize_vcomp_step_left_is_strict (s := s) hmid)
          | vcomp e₁ e₂ =>
              have hmid : StrictNormalForm (normalize_vcomp dR (.vcomp e₁ e₂)) := ihR hrest h₂
              simpa [normalize_vcomp] using
                (normalize_vcomp_step_left_is_strict (s := s) hmid)
      | cons_inv s hrest =>
          cases d₂ with
          | refl _ =>
              simpa [normalize_vcomp] using
                (StrictNormalForm.cons_inv (s := s) hrest)
          | step t =>
              have hmid : StrictNormalForm (normalize_vcomp dR (.step t)) := ihR hrest h₂
              simpa [normalize_vcomp] using
                (normalize_vcomp_inv_left_is_strict (s := s) hmid)
          | inv e =>
              have hmid : StrictNormalForm (normalize_vcomp dR (.inv e)) := ihR hrest h₂
              simpa [normalize_vcomp] using
                (normalize_vcomp_inv_left_is_strict (s := s) hmid)
          | vcomp e₁ e₂ =>
              have hmid : StrictNormalForm (normalize_vcomp dR (.vcomp e₁ e₂)) := ihR hrest h₂
              simpa [normalize_vcomp] using
                (normalize_vcomp_inv_left_is_strict (s := s) hmid)

/-- Existing normalizers yield strict normal forms (both direct and inverse variants). -/
theorem normalize_pair_is_strict
    {p q : Path a b} (d : Derivation₂ p q) :
    StrictNormalForm (normalizeDeriv d) ∧ StrictNormalForm (normalizeInv d) := by
  induction d with
  | refl p =>
      constructor
      · simpa [normalizeDeriv] using (StrictNormalForm.refl p)
      · simpa [normalizeInv] using (StrictNormalForm.refl p)
  | step s =>
      constructor
      · simpa [normalizeDeriv] using (StrictNormalForm.single_step s)
      · simpa [normalizeInv] using (StrictNormalForm.single_inv s)
  | inv d ih =>
      rcases ih with ⟨hNorm, hInv⟩
      constructor
      · simpa [normalizeDeriv] using hInv
      · simpa [normalizeInv] using hNorm
  | vcomp d₁ d₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨h₁, h₁inv⟩
      rcases ih₂ with ⟨h₂, h₂inv⟩
      constructor
      · simpa [normalizeDeriv] using normalize_vcomp_is_strict h₁ h₂
      · simpa [normalizeInv] using normalize_vcomp_is_strict h₂inv h₁inv

/-- Existing normalizer yields strict normal forms. -/
theorem normalizeDeriv_is_strict
    {p q : Path a b} (d : Derivation₂ p q) :
    StrictNormalForm (normalizeDeriv d) :=
  (normalize_pair_is_strict d).1

/-- Existing inverse normalizer yields strict normal forms. -/
theorem normalizeInv_is_strict
    {p q : Path a b} (d : Derivation₂ p q) :
    StrictNormalForm (normalizeInv d) :=
  (normalize_pair_is_strict d).2

/-- `normalizeDeriv d` together with the proof that it is a strict normal form.  A core
rewrite may still apply to it (`normalizeDeriv_not_coreIrreducible`);
`normalizeIrreducible` packages an irreducible output instead. -/
noncomputable def normalize {p q : Path a b} (d : Derivation₂ p q) :
    { d' : Derivation₂ p q // StrictNormalForm d' } :=
  ⟨normalizeDeriv d, normalizeDeriv_is_strict d⟩

/-- The derivation component of `normalize` is definitionally `normalizeDeriv`. -/
@[simp] theorem normalize_val
    {p q : Path a b} (d : Derivation₂ p q) :
    (normalize d).1 = normalizeDeriv d := rfl

/-- Unpackaged strict normal-form witness for `normalizeDeriv`. -/
theorem normalize_is_strict
    {p q : Path a b} (d : Derivation₂ p q) :
    StrictNormalForm (normalizeDeriv d) :=
  normalizeDeriv_is_strict d

/-- Backwards-compatible alias exposing the same sigma payload as `normalize`. -/
noncomputable def normalize_core {p q : Path a b} (d : Derivation₂ p q) :
    { d' : Derivation₂ p q // StrictNormalForm d' } :=
  normalize d

/-- Strict normalization via flatten → reduce adjacent inverses → rebuild. -/
noncomputable def strict_normalize {p q : Path a b} (d : Derivation₂ p q) : Derivation₂ p q :=
  rebuild (fallback := (normalize d).1) (reduce_signed (flatten d))

/-- Strict normalizer always returns a strict normal form. -/
theorem strict_normalize_is_normal
    {p q : Path a b} (d : Derivation₂ p q) :
    StrictNormalForm (strict_normalize d) := by
  unfold strict_normalize rebuild
  rcases h : rebuild_from (start := p) (reduce_signed (flatten d)) with ⟨q', d'⟩
  by_cases hq : q' = q
  · cases hq
    simpa [h] using d'.2
  · simpa [h, hq] using (normalize_is_strict d)

end Contractibility
end OmegaGroupoid
end Path
end ComputationalPaths
