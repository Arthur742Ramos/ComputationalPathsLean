/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid.DerivationContractibility

/-!
# Cells of dimension four and five

The 4-cells `Derivation₄` and the 5-cells `DerivationHigh`, with their contractibility.
-/

namespace ComputationalPaths
namespace Path
namespace OmegaGroupoid

universe u
variable {A : Type u}

/-! ## Level 4: 4-cells between 3-cells

At level 4, the "canonical" 3-cell is given by `contractibility₃` itself, which we derived
at level 3. We represent level-4 contractibility explicitly with a primitive
diamond filler connecting any parallel pair of 3-cells.
-/

/-- Meta-steps at level 4: primitive 4-cells encoding groupoid laws and coherences.
    Contractibility is witnessed by an explicit filler for parallel 3-cells. -/
inductive MetaStep₄ : {a b : A} → {p q : Path a b} → {d₁ d₂ : Derivation₂ p q} →
    Derivation₃ d₁ d₂ → Derivation₃ d₁ d₂ → Type (u + 2) where
  -- Groupoid laws for 3-cells
  | vcomp_refl_left {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      (m : Derivation₃ d₁ d₂) :
      MetaStep₄ (.vcomp (.refl d₁) m) m
  | vcomp_refl_right {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      (m : Derivation₃ d₁ d₂) :
      MetaStep₄ (.vcomp m (.refl d₂)) m
  | vcomp_assoc {a b : A} {p q : Path a b} {d₁ d₂ d₃ d₄ : Derivation₂ p q}
      (m₁ : Derivation₃ d₁ d₂) (m₂ : Derivation₃ d₂ d₃) (m₃ : Derivation₃ d₃ d₄) :
      MetaStep₄ (.vcomp (.vcomp m₁ m₂) m₃) (.vcomp m₁ (.vcomp m₂ m₃))
  | inv_inv {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      (m : Derivation₃ d₁ d₂) :
      MetaStep₄ (.inv (.inv m)) m
  | vcomp_inv_left {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      (m : Derivation₃ d₁ d₂) :
      MetaStep₄ (.vcomp (.inv m) m) (.refl d₂)
  | vcomp_inv_right {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      (m : Derivation₃ d₁ d₂) :
      MetaStep₄ (.vcomp m (.inv m)) (.refl d₁)
  -- Inverse distributes over composition (anti-homomorphism)
  | inv_vcomp {a b : A} {p q : Path a b} {d₁ d₂ d₃ : Derivation₂ p q}
      (m₁ : Derivation₃ d₁ d₂) (m₂ : Derivation₃ d₂ d₃) :
      MetaStep₄ (.inv (.vcomp m₁ m₂)) (.vcomp (.inv m₂) (.inv m₁))
  -- Step coherence for 3-cells (MetaStep₃ is in Type, so we need full coherence)
  | step_eq {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      (s₁ s₂ : MetaStep₃ d₁ d₂) :
      MetaStep₄ (.step s₁) (.step s₂)
  /-- Squier-style diamond filler connecting any parallel 3-cells. -/
  | diamond_filler {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      (m₁ m₂ : Derivation₃ d₁ d₂) :
      MetaStep₄ m₁ m₂
  -- Whiskering at level 4 (functoriality of vcomp)
  | whisker_left₄ {a b : A} {p q : Path a b} {d₁ d₂ d₃ : Derivation₂ p q}
      (c : Derivation₃ d₃ d₁) {m₁ m₂ : Derivation₃ d₁ d₂} (s : MetaStep₄ m₁ m₂) :
      MetaStep₄ (.vcomp c m₁) (.vcomp c m₂)
  | whisker_right₄ {a b : A} {p q : Path a b} {d₁ d₂ d₃ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} (s : MetaStep₄ m₁ m₂) (c : Derivation₃ d₂ d₃) :
      MetaStep₄ (.vcomp m₁ c) (.vcomp m₂ c)

/-- 4-cells: connections between 3-cells -/
inductive Derivation₄ : {a b : A} → {p q : Path a b} → {d₁ d₂ : Derivation₂ p q} →
    Derivation₃ d₁ d₂ → Derivation₃ d₁ d₂ → Type (u + 2) where
  | refl {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      (m : Derivation₃ d₁ d₂) : Derivation₄ m m
  | step {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} : MetaStep₄ m₁ m₂ → Derivation₄ m₁ m₂
  | inv {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} : Derivation₄ m₁ m₂ → Derivation₄ m₂ m₁
  | vcomp {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ m₃ : Derivation₃ d₁ d₂} :
      Derivation₄ m₁ m₂ → Derivation₄ m₂ m₃ → Derivation₄ m₁ m₃

namespace Derivation₄

/-- Left whiskering for 4-cells: c · _ applied to both sides -/
noncomputable def whiskerLeft₄ {a b : A} {p q : Path a b} {d₁ d₂ d₃ : Derivation₂ p q}
    (c : Derivation₃ d₃ d₁) {m₁ m₂ : Derivation₃ d₁ d₂} (α : Derivation₄ m₁ m₂) :
    Derivation₄ (Derivation₃.vcomp c m₁) (Derivation₃.vcomp c m₂) :=
  match α with
  | .refl _ => .refl _
  | .step s => .step (.whisker_left₄ c s)
  | .inv α => .inv (whiskerLeft₄ c α)
  | .vcomp α β => .vcomp (whiskerLeft₄ c α) (whiskerLeft₄ c β)

/-- Right whiskering for 4-cells: _ · c applied to both sides -/
noncomputable def whiskerRight₄ {a b : A} {p q : Path a b} {d₁ d₂ d₃ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂} (α : Derivation₄ m₁ m₂) (c : Derivation₃ d₂ d₃) :
    Derivation₄ (Derivation₃.vcomp m₁ c) (Derivation₃.vcomp m₂ c) :=
  match α with
  | .refl _ => .refl _
  | .step s => .step (.whisker_right₄ s c)
  | .inv α => .inv (whiskerRight₄ α c)
  | .vcomp α β => .vcomp (whiskerRight₄ α c) (whiskerRight₄ β c)

/-- The number of constructors in a 4-cell, not counting reflexivity. -/
noncomputable def depth {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂} : Derivation₄ m₁ m₂ → Nat
  | .refl _ => 0
  | .step _ => 1
  | .inv c => c.depth + 1
  | .vcomp c₁ c₂ => c₁.depth + c₂.depth + 1

/-- Prop-level projection: any 4-cell yields the same equality proof between
    the induced `RwEq` witnesses of the endpoints. -/
theorem toRwEqEq {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂} (_ : Derivation₄ m₁ m₂) :
    Derivation₃.toRwEqEq (d₁ := d₁) (d₂ := d₂) m₁ =
      Derivation₃.toRwEqEq (d₁ := d₁) (d₂ := d₂) m₂ :=
  rfl

end Derivation₄

/-- Normal form representative for a 3-cell. -/
noncomputable def normalize₃ {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m : Derivation₃ d₁ d₂) : Derivation₃ d₁ d₂ :=
  m

/-- Bridge from a 3-cell to its normal form representative. -/
noncomputable def normalize₃_bridge {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m : Derivation₃ d₁ d₂) : Derivation₄ m (normalize₃ m) :=
  .refl m

/-- Contractibility at Level 4: any two parallel 3-cells are connected by a 4-cell.
This is the constructor `MetaStep₄.diamond_filler`, which takes any parallel pair. -/
noncomputable def contractibility₄ {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m₁ m₂ : Derivation₃ d₁ d₂) : Derivation₄ m₁ m₂ :=
  .vcomp (normalize₃_bridge m₁)
    (.vcomp (.step (.diamond_filler (normalize₃ m₁) (normalize₃ m₂)))
      (.inv (normalize₃_bridge m₂)))

/-- Loop contraction at level 4: Any loop m : Derivation₃ d d contracts to .refl d. -/
noncomputable def loop_contract₄ {a b : A} {p q : Path a b} {d : Derivation₂ p q}
    (m : Derivation₃ d d) : Derivation₄ m (.refl d) :=
  contractibility₄ m (.refl d)

/-! ## Level 5: 5-cells between 4-cells

The tower ends here.  The types below carry a number `n`, but every one of them
joins two 4-cells, whatever `n` is, and `n` appears in no constructor's conditions.
There are no cells between 5-cells in this module.  For cells in every dimension use
`OmegaFoundations.NativeTower.Cell` in `OmegaGroupoid/NativeGlobularTower.lean`.
-/

/-- Meta-steps at level 5, between two parallel 4-cells: groupoid laws, whiskering, and
    a filler for any parallel pair.  The number `n` is an unused label. -/
inductive MetaStepHigh : (n : Nat) → {a b : A} → {p q : Path a b} →
    {d₁ d₂ : Derivation₂ p q} → {m₁ m₂ : Derivation₃ d₁ d₂} →
    Derivation₄ m₁ m₂ → Derivation₄ m₁ m₂ → Type (u + 2) where
  | vcomp_refl_left {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} (c : Derivation₄ m₁ m₂) :
      MetaStepHigh n (.vcomp (.refl m₁) c) c
  | vcomp_refl_right {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} (c : Derivation₄ m₁ m₂) :
      MetaStepHigh n (.vcomp c (.refl m₂)) c
  | vcomp_assoc {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ m₃ m₄ : Derivation₃ d₁ d₂}
      (c₁ : Derivation₄ m₁ m₂) (c₂ : Derivation₄ m₂ m₃) (c₃ : Derivation₄ m₃ m₄) :
      MetaStepHigh n (.vcomp (.vcomp c₁ c₂) c₃) (.vcomp c₁ (.vcomp c₂ c₃))
  | inv_inv {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} (c : Derivation₄ m₁ m₂) :
      MetaStepHigh n (.inv (.inv c)) c
  | vcomp_inv_left {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} (c : Derivation₄ m₁ m₂) :
      MetaStepHigh n (.vcomp (.inv c) c) (.refl m₂)
  | vcomp_inv_right {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} (c : Derivation₄ m₁ m₂) :
      MetaStepHigh n (.vcomp c (.inv c)) (.refl m₁)
  -- Inverse distributes over composition (anti-homomorphism)
  | inv_vcomp {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ m₃ : Derivation₃ d₁ d₂} (c₁ : Derivation₄ m₁ m₂) (c₂ : Derivation₄ m₂ m₃) :
      MetaStepHigh n (.inv (.vcomp c₁ c₂)) (.vcomp (.inv c₂) (.inv c₁))
  | step_eq {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} (s₁ s₂ : MetaStep₄ m₁ m₂) :
      MetaStepHigh n (.step s₁) (.step s₂)
  /-- Squier-style diamond filler connecting any parallel 4-cells. -/
  | diamond_filler {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂}
      (c₁ c₂ : Derivation₄ m₁ m₂) :
      MetaStepHigh n c₁ c₂
  -- Whiskering at level 5 (functoriality of vcomp)
  | whisker_left {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ m₃ : Derivation₃ d₁ d₂} (c : Derivation₄ m₃ m₁)
      {c₁ c₂ : Derivation₄ m₁ m₂} (s : MetaStepHigh n c₁ c₂) :
      MetaStepHigh n (.vcomp c c₁) (.vcomp c c₂)
  | whisker_right {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ m₃ : Derivation₃ d₁ d₂} {c₁ c₂ : Derivation₄ m₁ m₂}
      (s : MetaStepHigh n c₁ c₂) (c : Derivation₄ m₂ m₃) :
      MetaStepHigh n (.vcomp c₁ c) (.vcomp c₂ c)

/-- 5-cells: connections between 4-cells.

The number `n` is an unused label, not a dimension: `relabel` below replaces it by any
other number.  In particular `DerivationHigh (n + 1)` does not join cells of
`DerivationHigh n`. -/
inductive DerivationHigh : (n : Nat) → {a b : A} → {p q : Path a b} →
    {d₁ d₂ : Derivation₂ p q} → {m₁ m₂ : Derivation₃ d₁ d₂} →
    Derivation₄ m₁ m₂ → Derivation₄ m₁ m₂ → Type (u + 2) where
  | refl {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} (c : Derivation₄ m₁ m₂) :
      DerivationHigh n c c
  | step {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} {c₁ c₂ : Derivation₄ m₁ m₂}
      (h : MetaStepHigh n c₁ c₂) : DerivationHigh n c₁ c₂
  | inv {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} {c₁ c₂ : Derivation₄ m₁ m₂}
      (h : DerivationHigh n c₁ c₂) : DerivationHigh n c₂ c₁
  | vcomp {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
      {m₁ m₂ : Derivation₃ d₁ d₂} {c₁ c₂ c₃ : Derivation₄ m₁ m₂}
      (h₁ : DerivationHigh n c₁ c₂) (h₂ : DerivationHigh n c₂ c₃) :
      DerivationHigh n c₁ c₃

namespace DerivationHigh

/-- Left whiskering for 5-cells: c · _ applied to both sides -/
noncomputable def whiskerLeft {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ m₃ : Derivation₃ d₁ d₂} (c : Derivation₄ m₃ m₁)
    {c₁ c₂ : Derivation₄ m₁ m₂} (α : DerivationHigh n c₁ c₂) :
    DerivationHigh n (Derivation₄.vcomp c c₁) (Derivation₄.vcomp c c₂) :=
  match α with
  | .refl _ => .refl _
  | .step s => .step (.whisker_left c s)
  | .inv α => .inv (whiskerLeft c α)
  | .vcomp α β => .vcomp (whiskerLeft c α) (whiskerLeft c β)

/-- Right whiskering for 5-cells: _ · c applied to both sides -/
noncomputable def whiskerRight {n : Nat} {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ m₃ : Derivation₃ d₁ d₂} {c₁ c₂ : Derivation₄ m₁ m₂}
    (α : DerivationHigh n c₁ c₂) (c : Derivation₄ m₂ m₃) :
    DerivationHigh n (Derivation₄.vcomp c₁ c) (Derivation₄.vcomp c₂ c) :=
  match α with
  | .refl _ => .refl _
  | .step s => .step (.whisker_right s c)
  | .inv α => .inv (whiskerRight α c)
  | .vcomp α β => .vcomp (whiskerRight α c) (whiskerRight β c)

end DerivationHigh

/-- Change the label of a level-5 meta-step. -/
noncomputable def MetaStepHigh.relabel {n : Nat} (m : Nat) {a b : A} {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} {m₁ m₂ : Derivation₃ d₁ d₂} {c₁ c₂ : Derivation₄ m₁ m₂} :
    MetaStepHigh n c₁ c₂ → MetaStepHigh m c₁ c₂
  | .vcomp_refl_left c => .vcomp_refl_left c
  | .vcomp_refl_right c => .vcomp_refl_right c
  | .vcomp_assoc c₁ c₂ c₃ => .vcomp_assoc c₁ c₂ c₃
  | .inv_inv c => .inv_inv c
  | .vcomp_inv_left c => .vcomp_inv_left c
  | .vcomp_inv_right c => .vcomp_inv_right c
  | .inv_vcomp c₁ c₂ => .inv_vcomp c₁ c₂
  | .step_eq s₁ s₂ => .step_eq s₁ s₂
  | .diamond_filler c₁ c₂ => .diamond_filler c₁ c₂
  | .whisker_left c s => .whisker_left c (s.relabel m)
  | .whisker_right s c => .whisker_right (s.relabel m) c

/-- Relabelling a meta-step and going back changes nothing. -/
theorem MetaStepHigh.relabel_relabel {n : Nat} (m : Nat) {a b : A} {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} {m₁ m₂ : Derivation₃ d₁ d₂} {c₁ c₂ : Derivation₄ m₁ m₂}
    (s : MetaStepHigh n c₁ c₂) : (s.relabel m).relabel n = s := by
  induction s with
  | whisker_left c s ih => simp only [MetaStepHigh.relabel, ih]
  | whisker_right s c ih => simp only [MetaStepHigh.relabel, ih]
  | _ => rfl

/-- Change the label of a 5-cell. -/
noncomputable def DerivationHigh.relabel {n : Nat} (m : Nat) {a b : A} {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} {m₁ m₂ : Derivation₃ d₁ d₂} {c₁ c₂ : Derivation₄ m₁ m₂} :
    DerivationHigh n c₁ c₂ → DerivationHigh m c₁ c₂
  | .refl c => .refl c
  | .step s => .step (s.relabel m)
  | .inv h => .inv (h.relabel m)
  | .vcomp h₁ h₂ => .vcomp (h₁.relabel m) (h₂.relabel m)

/-- **The label of a 5-cell carries no information**: relabelling and going back gives
the same cell, so `DerivationHigh n c₁ c₂` and `DerivationHigh m c₁ c₂` are in
bijection for all `n` and `m`. -/
theorem DerivationHigh.relabel_relabel {n : Nat} (m : Nat) {a b : A} {p q : Path a b}
    {d₁ d₂ : Derivation₂ p q} {m₁ m₂ : Derivation₃ d₁ d₂} {c₁ c₂ : Derivation₄ m₁ m₂}
    (h : DerivationHigh n c₁ c₂) : (h.relabel m).relabel n = h := by
  induction h with
  | refl c => rfl
  | step s => simp only [DerivationHigh.relabel, MetaStepHigh.relabel_relabel]
  | inv h ih => simp only [DerivationHigh.relabel, ih]
  | vcomp h₁ h₂ ih₁ ih₂ => simp only [DerivationHigh.relabel, ih₁, ih₂]

/-- Normal form representative for a 4-cell. -/
noncomputable def normalize₄ {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂} (c : Derivation₄ m₁ m₂) : Derivation₄ m₁ m₂ :=
  c

/-- Bridge from a 4-cell to its normal form representative. -/
noncomputable def normalize₄_bridge {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂} (n : Nat) (c : Derivation₄ m₁ m₂) :
    DerivationHigh n c (normalize₄ c) :=
  .refl c

/-- Contractibility at level 5: any two parallel 4-cells are connected, for every value
of the unused label `n`.  This is the constructor `MetaStepHigh.diamond_filler`, which
takes any parallel pair. -/
noncomputable def contractibilityHigh {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂} (n : Nat)
    (c₁ c₂ : Derivation₄ m₁ m₂) : DerivationHigh n c₁ c₂ :=
  .vcomp (normalize₄_bridge (n := n) c₁)
    (.vcomp (.step (.diamond_filler (n := n) (normalize₄ c₁) (normalize₄ c₂)))
      (.inv (normalize₄_bridge (n := n) c₂)))

/-- Loop contraction at level 5: Any loop c : Derivation₄ m m contracts to .refl m. -/
noncomputable def loop_contract_high {a b : A} {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m : Derivation₃ d₁ d₂} (n : Nat) (c : Derivation₄ m m) :
    DerivationHigh n c (.refl m) :=
  contractibilityHigh n c (.refl m)

end OmegaGroupoid
end Path
end ComputationalPaths
