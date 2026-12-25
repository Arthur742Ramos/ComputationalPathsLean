/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.Step
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Rewrite.TraceCollapse
import ComputationalPaths.Path.Rewrite.Rw
import ComputationalPaths.Path.OmegaGroupoid.MonoidalCoherenceLaws

/-!
# Derivations between paths

The 2-cells `Derivation₂` and the 3-cells `Derivation₃` of the tower, with whiskering and the
bridge to `RwEq`.
-/

namespace ComputationalPaths
namespace Path
namespace OmegaGroupoid

universe u

variable {A : Type u}

/-! ## Contractibility at Higher Dimensions

The key coherence for weak ω-groupoids is **contractibility**: at dimension k ≥ 3,
any two parallel (k-1)-cells are connected by a k-cell.  The definition of a weak
ω-groupoid asks for nothing at dimension 2, but here dimension 2 is contractible
too.

### Contractibility Inventory

1. **Level 2**: `contractibility₂` for parallel paths
2. **Level 3**: `contractibility₃` for parallel `Derivation₂`
3. **Level 4**: `contractibility₄` for parallel `Derivation₃`
4. **Level 5**: `contractibilityHigh` for parallel `Derivation₄`

The groupoid laws (unit, associativity, inverses), pentagon, triangle, and interchange
coherences are represented as constructors of `MetaStep₃`. The pentagon and triangle
constructors correspond to critical pairs in the rewrite system:
- **Pentagon**: Critical pair when two `trans_assoc` rules overlap on `((f·g)·h)·k`
- **Triangle**: Critical pair when `trans_assoc` and `trans_refl_right` overlap on `(f·refl)·g`

These could alternatively be derived via `contractibility₃` (which uses
normalization and the constructor `MetaStep₃.rweq_transport`), but having them
as explicit generators makes the categorical structure clearer and mirrors the classical
bicategorical axioms.

### What this means for fundamental groups

The genuine quotient of loops, `PathRwQuot X x x`, identifies loops that have a
derivation between them.  By `contractibility₂` all of them do, for *every*
carrier, so this quotient has one element.  No choice of carrier changes that
without first changing the rewrite rules.  Level 3 plays no part in it: a 3-cell
compares two derivations that already exist.

### Metatheory

This formalization is carried out in Lean 4, which corresponds to intensional MLTT
with proof-irrelevant `Prop` and a universe hierarchy.
-/

/-! ## Level 2: Derivations (2-cells between paths) -/

/-- 2-cells: Rewrite derivations between paths -/
inductive Derivation₂ {a b : A} : Path a b → Path a b → Type (u + 2) where
  | refl (p : Path a b) : Derivation₂ p p
  | step {p q : Path a b} : Step p q → Derivation₂ p q
  | inv {p q : Path a b} : Derivation₂ p q → Derivation₂ q p
  | vcomp {p q r : Path a b} : Derivation₂ p q → Derivation₂ q r → Derivation₂ p r

namespace Derivation₂

/-- The number of constructors in a 2-cell, not counting reflexivity. -/
noncomputable def depth {p q : Path a b} : Derivation₂ p q → Nat
  | .refl _ => 0
  | .step _ => 1
  | .inv d => d.depth + 1
  | .vcomp d₁ d₂ => d₁.depth + d₂.depth + 1

/-- Convert a `Derivation₂` to the Type-valued `RwEq` rewrite certificate.

This lemma establishes that whenever `Derivation₂ p q` is inhabited, `RwEq p q` holds.
The converse `ofRwEq` shows the other direction. Together they establish:

> `Derivation₂ p q` is inhabited if and only if `RwEq p q`.

The Prop-valued quotient relation is
`RwEqProp p q := Nonempty (RwEq p q)`. -/
noncomputable def toRwEq {p q : Path a b} : Derivation₂ p q → RwEq p q
  | .refl _ => RwEq.refl _
  | .step s => RwEq.step s
  | .inv d => RwEq.symm (toRwEq d)
  | .vcomp d₁ d₂ => RwEq.trans (toRwEq d₁) (toRwEq d₂)

/-- Reify an `RwEq` witness as an explicit level-2 derivation. -/
noncomputable def ofRwEq {p q : Path a b} : RwEq p q → Derivation₂ p q
  | .refl p => .refl p
  | .step s => .step s
  | .symm h => .inv (ofRwEq h)
  | .trans h₁ h₂ => .vcomp (ofRwEq h₁) (ofRwEq h₂)

@[simp] theorem ofRwEq_toRwEq {p q : Path a b} (d : Derivation₂ p q) :
    ofRwEq d.toRwEq = d := by
  induction d with
  | refl p =>
      rfl
  | step s =>
      rfl
  | inv d ih =>
      simp [Derivation₂.toRwEq, ofRwEq, ih]
  | vcomp d₁ d₂ ih₁ ih₂ =>
      simp [Derivation₂.toRwEq, ofRwEq, ih₁, ih₂]

/-- Reifying a rewrite certificate and reading it back gives the same certificate. -/
theorem toRwEq_ofRwEq {p q : Path a b} (h : RwEq p q) : (ofRwEq h).toRwEq = h := by
  induction h with
  | refl _ => rfl
  | step _ => rfl
  | symm _ ih => exact _root_.congrArg RwEq.symm ih
  | trans _ _ ih₁ ih₂ =>
      exact (_root_.congrArg (fun d => RwEq.trans d _) ih₁).trans
        (_root_.congrArg (fun d => RwEq.trans _ d) ih₂)

end Derivation₂

/-! ## Bridging Lemma: Derivation₂ ↔ RwEq

The Type-valued 2-cells `Derivation₂` track explicit rewrite derivations.
Every derivation gives an `RwEq` witness, and `ofRwEq` above gives the converse.
Both exist for every pair of parallel raw paths, by `contractibility₂`. -/

/-- **Contractibility at level 2**: any two parallel paths have a derivation
between them.  In particular the circle's loop and its double do. -/
noncomputable def contractibility₂ (p q : Path a b) : Derivation₂ p q :=
  Derivation₂.ofRwEq (QuotientPathInduction.rweqAny p q)

/-- A derivation gives an `RwEq` witness; `Derivation₂.ofRwEq` is the converse. -/
noncomputable def derivation₂_to_rweq {p q : Path a b} : Derivation₂ p q → RwEq p q :=
  Derivation₂.toRwEq

/-- Lift a `StepStar` (reflexive-transitive closure of `Step`) into `Derivation₂`. -/
def derivation₂_of_stepstar {p q : Path a b} :
    StepStar p q → Derivation₂ p q
  | .refl _ => .refl _
  | .tail st s => .vcomp (derivation₂_of_stepstar st) (.step s)

/-! ## Horizontal Composition (Whiskering) -/

/-- Compose a 2-cell with a path on the left. -/
noncomputable def whiskerLeft {a b c : A} (f : Path a b) {p q : Path b c}
    (α : Derivation₂ p q) : Derivation₂ (Path.trans f p) (Path.trans f q) :=
  match α with
  | .refl _ => .refl _
  | .step s => .step (Step.trans_congr_right f s)
  | .inv d => .inv (whiskerLeft f d)
  | .vcomp d₁ d₂ => .vcomp (whiskerLeft f d₁) (whiskerLeft f d₂)

/-- Compose a 2-cell with a path on the right. -/
noncomputable def whiskerRight {a b c : A} {p q : Path a b}
    (α : Derivation₂ p q) (g : Path b c) : Derivation₂ (Path.trans p g) (Path.trans q g) :=
  match α with
  | .refl _ => .refl _
  | .step s => .step (Step.trans_congr_left g s)
  | .inv d => .inv (whiskerRight d g)
  | .vcomp d₁ d₂ => .vcomp (whiskerRight d₁ g) (whiskerRight d₂ g)

/-- Horizontal composition of 2-cells: whisker `α` on the right, then `β` on the left. -/
noncomputable def hcomp {a b c : A} {p p' : Path a b} {q q' : Path b c}
    (α : Derivation₂ p p') (β : Derivation₂ q q') :
    Derivation₂ (Path.trans p q) (Path.trans p' q') :=
  .vcomp (whiskerRight α q) (whiskerLeft p' β)

/-! ## Level 3: Meta-derivations (3-cells between 2-cells)

3-cells connect 2-cells. The meta-steps encode groupoid laws and coherences.
-/

/-- Meta-steps at level 3: primitive 3-cells encoding groupoid laws and coherences -/
inductive MetaStep₃ : {a b : A} → {p q : Path a b} →
    Derivation₂ p q → Derivation₂ p q → Type (u + 2) where
  -- Groupoid laws
  | vcomp_refl_left {a b : A} {p q : Path a b} (d : Derivation₂ p q) :
      MetaStep₃ (.vcomp (.refl p) d) d
  | vcomp_refl_right {a b : A} {p q : Path a b} (d : Derivation₂ p q) :
      MetaStep₃ (.vcomp d (.refl q)) d
  | vcomp_assoc {a b : A} {p q r s : Path a b}
      (d₁ : Derivation₂ p q) (d₂ : Derivation₂ q r) (d₃ : Derivation₂ r s) :
      MetaStep₃ (.vcomp (.vcomp d₁ d₂) d₃) (.vcomp d₁ (.vcomp d₂ d₃))
  | inv_inv {a b : A} {p q : Path a b} (d : Derivation₂ p q) :
      MetaStep₃ (.inv (.inv d)) d
  | vcomp_inv_left {a b : A} {p q : Path a b} (d : Derivation₂ p q) :
      MetaStep₃ (.vcomp (.inv d) d) (.refl q)
  | vcomp_inv_right {a b : A} {p q : Path a b} (d : Derivation₂ p q) :
      MetaStep₃ (.vcomp d (.inv d)) (.refl p)
  -- Inverse distributes over composition (anti-homomorphism)
  | inv_vcomp {a b : A} {p q r : Path a b}
      (d₁ : Derivation₂ p q) (d₂ : Derivation₂ q r) :
      MetaStep₃ (.inv (.vcomp d₁ d₂)) (.vcomp (.inv d₂) (.inv d₁))
  /-- Step coherence: `Step p q` is proof-irrelevant (propositional).

  We regard `Step p q` as a proposition (0-truncated): whenever two witnesses
  `s₁, s₂ : Step p q` exist, they are identified by a canonical 3-cell `step_eq s₁ s₂`.
  This reflects the fact that the rewrite relation itself doesn't distinguish between
  different "reasons" for the same rewrite step. -/
  | step_eq {a b : A} {p q : Path a b} (s₁ s₂ : Step p q) :
      MetaStep₃ (.step s₁) (.step s₂)
  /-- Squier-style diamond filler connecting parallel 2-cells arising from
      confluence diamonds. Given two diverging steps s₁ : p → q and s₂ : p → r
      that join at m via step chains j₁ : q →* m and j₂ : r →* m, this provides
      the 3-cell witnessing the commutativity of the diamond. -/
  | diamond_filler {a b : A} {p q r m : Path a b}
      (s₁ : Step p q) (s₂ : Step p r)
      (j₁ : StepStar q m) (j₂ : StepStar r m) :
      MetaStep₃
        (.vcomp (.step s₁) (derivation₂_of_stepstar j₁))
        (.vcomp (.step s₂) (derivation₂_of_stepstar j₂))
  /-- Prop-level transport: parallel 2-cells induce equal `toEq` witnesses
      in `Prop`, which can be lifted as a canonical 3-cell. -/
  | rweq_transport {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      (h : rweq_toEq d₁.toRwEq = rweq_toEq d₂.toRwEq) :
      MetaStep₃ d₁ d₂
  -- Pentagon coherence
  | pentagon {a b c d e : A} (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e) :
      MetaStep₃
        (.vcomp (.step (Step.trans_assoc (Path.trans f g) h k))
                (.step (Step.trans_assoc f g (Path.trans h k))))
        (.vcomp (.vcomp (.step (Step.trans_congr_left k (Step.trans_assoc f g h)))
                        (.step (Step.trans_assoc f (Path.trans g h) k)))
                (.step (Step.trans_congr_right f (Step.trans_assoc g h k))))
  -- Triangle coherence
  | triangle {a b c : A} (f : Path a b) (g : Path b c) :
      MetaStep₃
        (.vcomp (.step (Step.trans_assoc f (Path.refl b) g))
                (.step (Step.trans_congr_right f (Step.trans_refl_left g))))
        (.step (Step.trans_congr_left g (Step.trans_refl_right f)))
  -- Interchange
  | interchange {a b c : A} {f f' : Path a b} {g g' : Path b c}
      (α : Derivation₂ f f') (β : Derivation₂ g g') :
      MetaStep₃
        (.vcomp (whiskerRight α g) (whiskerLeft f' β))
        (.vcomp (whiskerLeft f β) (whiskerRight α g'))
  -- Whiskering at level 3 (functoriality of vcomp)
  | whisker_left₃ {a b : A} {p q r : Path a b} (c : Derivation₂ r p)
      {d₁ d₂ : Derivation₂ p q} (s : MetaStep₃ d₁ d₂) :
      MetaStep₃ (.vcomp c d₁) (.vcomp c d₂)
  | whisker_right₃ {a b : A} {p q r : Path a b}
      {d₁ d₂ : Derivation₂ p q} (s : MetaStep₃ d₁ d₂) (c : Derivation₂ q r) :
      MetaStep₃ (.vcomp d₁ c) (.vcomp d₂ c)
  | vcomp_congr₃_left {a b : A} {p q r : Path a b}
      {d₁ d₁' : Derivation₂ p q} {e : Derivation₂ q r}
      (s : MetaStep₃ d₁ d₁') :
      MetaStep₃ (.vcomp d₁ e) (.vcomp d₁' e)
  | vcomp_congr₃_right {a b : A} {p q r : Path a b}
      {e : Derivation₂ p q} {d₂ d₂' : Derivation₂ q r}
      (s : MetaStep₃ d₂ d₂') :
      MetaStep₃ (.vcomp e d₂) (.vcomp e d₂')
  | whisker_inv₃ {a b : A} {p q : Path a b}
      {d₁ d₂ : Derivation₂ p q} (s : MetaStep₃ d₁ d₂) :
      MetaStep₃ (.inv d₁) (.inv d₂)

/-- Build a level-3 diamond filler from explicit local-confluence witness data. -/
noncomputable def meta_diamond_from_data
    {a b : A} {p q r : Path a b}
    (s₁ : Step p q) (s₂ : Step p r)
    (j : Step.JoinableData q r) :
    MetaStep₃
      (.vcomp (.step s₁) (derivation₂_of_stepstar j.left))
      (.vcomp (.step s₂) (derivation₂_of_stepstar j.right)) :=
  MetaStep₃.diamond_filler s₁ s₂ j.left j.right

/-- Build a level-3 diamond filler from Prop-level joinability by extracting
explicit `StepStar` witnesses. -/
noncomputable def meta_diamond_from_joinable
    {a b : A} {p q r : Path a b}
    (s₁ : Step p q) (s₂ : Step p r)
    (h : Step.Joinable q r) :
    MetaStep₃
      (.vcomp (.step s₁)
        (derivation₂_of_stepstar (Step.local_confluence_data s₁ s₂ h).left))
      (.vcomp (.step s₂)
        (derivation₂_of_stepstar (Step.local_confluence_data s₁ s₂ h).right)) := by
  let j := Step.local_confluence_data s₁ s₂ h
  exact MetaStep₃.diamond_filler s₁ s₂ j.left j.right

/-- 3-cells: Meta-derivations between 2-cells -/
inductive Derivation₃ {a b : A} {p q : Path a b} :
    Derivation₂ p q → Derivation₂ p q → Type (u + 2) where
  | refl (d : Derivation₂ p q) : Derivation₃ d d
  | step {d₁ d₂ : Derivation₂ p q} : MetaStep₃ d₁ d₂ → Derivation₃ d₁ d₂
  | inv {d₁ d₂ : Derivation₂ p q} : Derivation₃ d₁ d₂ → Derivation₃ d₂ d₁
  | vcomp {d₁ d₂ d₃ : Derivation₂ p q} :
      Derivation₃ d₁ d₂ → Derivation₃ d₂ d₃ → Derivation₃ d₁ d₃

namespace Derivation₃

/-- The number of constructors in a 3-cell, not counting reflexivity. -/
noncomputable def depth {p q : Path a b} {d₁ d₂ : Derivation₂ p q} : Derivation₃ d₁ d₂ → Nat
  | .refl _ => 0
  | .step _ => 1
  | .inv m => m.depth + 1
  | .vcomp m₁ m₂ => m₁.depth + m₂.depth + 1

/-- Prop-level projection: any 3-cell yields the same equality proof between
    the induced `RwEq` witnesses of the endpoints. -/
theorem toRwEqEq {p q : Path a b} {d₁ d₂ : Derivation₂ p q} (_ : Derivation₃ d₁ d₂) :
    rweq_toEq d₁.toRwEq = rweq_toEq d₂.toRwEq :=
  rfl

/-- Left whiskering for 3-cells: c · _ applied to both sides -/
noncomputable def whiskerLeft₃ {a b : A} {p q r : Path a b} (c : Derivation₂ r p)
    {d₁ d₂ : Derivation₂ p q} (α : Derivation₃ d₁ d₂) :
    Derivation₃ (Derivation₂.vcomp c d₁) (Derivation₂.vcomp c d₂) :=
  match α with
  | .refl _ => .refl _
  | .step s => .step (.vcomp_congr₃_right (e := c) s)
  | .inv α => .inv (whiskerLeft₃ c α)
  | .vcomp α β => .vcomp (whiskerLeft₃ c α) (whiskerLeft₃ c β)

/-- Right whiskering for 3-cells: _ · c applied to both sides -/
noncomputable def whiskerRight₃ {a b : A} {p q r : Path a b}
    {d₁ d₂ : Derivation₂ p q} (α : Derivation₃ d₁ d₂) (c : Derivation₂ q r) :
    Derivation₃ (Derivation₂.vcomp d₁ c) (Derivation₂.vcomp d₂ c) :=
  match α with
  | .refl _ => .refl _
  | .step s => .step (.vcomp_congr₃_left (e := c) s)
  | .inv α => .inv (whiskerRight₃ α c)
  | .vcomp α β => .vcomp (whiskerRight₃ α c) (whiskerRight₃ β c)

/-- Vertical composition congruence on the left for 3-cells. -/
noncomputable def vcomp_congr_left₃ {a b : A} {p q r : Path a b}
    {d₁ d₁' : Derivation₂ p q} {d₂ : Derivation₂ q r}
    (h : Derivation₃ d₁ d₁') :
    Derivation₃ (.vcomp d₁ d₂) (.vcomp d₁' d₂) :=
  whiskerRight₃ h d₂

/-- Vertical composition congruence on the right for 3-cells. -/
noncomputable def vcomp_congr_right₃ {a b : A} {p q r : Path a b}
    {d₁ : Derivation₂ p q} {d₂ d₂' : Derivation₂ q r}
    (h : Derivation₃ d₂ d₂') :
    Derivation₃ (.vcomp d₁ d₂) (.vcomp d₁ d₂') :=
  whiskerLeft₃ d₁ h

/-- Inverse congruence for 3-cells: maps `d₁ ⟶ d₂` to `d₁⁻¹ ⟶ d₂⁻¹`. -/
noncomputable def inv_congr₃ {a b : A} {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} (h : Derivation₃ d₁ d₂) :
    Derivation₃ (.inv d₁) (.inv d₂) :=
  match h with
  | .refl d => .refl (.inv d)
  | .step s => .step (.whisker_inv₃ s)
  | .inv h' => .inv (inv_congr₃ h')
  | .vcomp h₁ h₂ => .vcomp (inv_congr₃ h₁) (inv_congr₃ h₂)

end Derivation₃

/-- Inverse congruence for 3-cells. -/
noncomputable def inv_congr₃ {a b : A} {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} (h : Derivation₃ d₁ d₂) :
    Derivation₃ (.inv d₁) (.inv d₂) :=
  Derivation₃.inv_congr₃ h

/-- Reify an `RwEq` witness as an explicit level-2 derivation. -/
noncomputable abbrev derivation₂_of_rweq {a b : A} {p q : Path a b} (h : RwEq p q) :
    Derivation₂ p q :=
  Derivation₂.ofRwEq h

/-- Proof-relevant 3-cells between parallel `RwEq` witnesses. -/
abbrev RwEq₃ {a b : A} {p q : Path a b} (α β : RwEq p q) : Type (u + 2) :=
  Derivation₃ (derivation₂_of_rweq α) (derivation₂_of_rweq β)

end OmegaGroupoid
end Path
end ComputationalPaths
