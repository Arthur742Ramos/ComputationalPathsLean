/-
# Path Characterization for Pushouts

This module characterizes paths in pushouts as "zig-zag" sequences.
A path in Pushout A B C f g can be decomposed into a sequence of:
- Paths within A (via inl)
- Paths within B (via inr)
- Glue paths crossing between A and B

It also defines the words and quotients used as targets of the Seifert-van Kampen
theorem.  There are three of them, and only the last is a group:

- `FreeProductWord`: plain words, with no relation at all;
- `AmalgamatedWords`: words up to exchanging `i₁ h` and `i₂ h`;
- `FullAmalgamatedFreeProduct`: words up to that exchange and the group laws of the
  two factors.  This is the amalgamated free product of groups, with its universal
  property in `FullAmalgamatedFreeProduct.lift` and
  `FullAmalgamatedFreeProduct.lift_unique`.

The equivalences about `π₁` in this file concern the quotient `PathRwQuot`, whose
loop classes are all equal.  They are vacuous or join one-element types; the
Summary at the end says which is which.  The theorem with nontrivial groups is
`PresentedSeifertVanKampen.presentedSeifertVanKampenEquiv`.

## The Zig-Zag Representation

A path from inl(a) to inl(a') can be represented as:
  inl(a) → inl(f(c₁)) → inr(g(c₁)) → inr(b₁) → ... → inl(a')

where:
- Each → within inl/inr is a path in A or B
- Transitions inl(f(c)) → inr(g(c)) are glue paths
- Transitions inr(g(c)) → inl(f(c)) are inverse glue paths

## References

- Favonia & Shulman, "The Seifert-van Kampen Theorem in HoTT"
- HoTT Book, Chapter 8.7
-/

import ComputationalPaths.Path.CompPath.PushoutCompPath
import ComputationalPaths.Path.Homotopy.FundamentalGroup
import ComputationalPaths.Path.Rewrite.Quot
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Rewrite.PathTactic
import Batteries.Tactic.Alias

namespace ComputationalPaths
namespace Path
namespace CompPath

open Pushout
open Wedge

universe u v

variable {A : Type u} {B : Type u} {C : Type u}
variable {f : C → A} {g : C → B}

/-! ## Side Indicator

Paths in a pushout alternate between the "left" (A) and "right" (B) sides.
-/

/-- Indicates which side of the pushout we're on. -/
inductive Side : Type where
  | left : Side   -- In A (via inl)
  | right : Side  -- In B (via inr)
deriving DecidableEq, Repr

namespace Side

noncomputable def flip : Side → Side
  | left => right
  | right => left

@[simp] theorem flip_flip (s : Side) : flip (flip s) = s := by
  cases s <;> rfl

@[simp] theorem flip_left : flip left = right := rfl
@[simp] theorem flip_right : flip right = left := rfl

end Side

/-! ## Word Representation for Free Products

For the special case of wedge sums (and for the general SVK theorem),
we represent loops as words with letters in two types.  Words are not reduced
here; the quotients come later.
-/

/-- A finite word with letters from `G₁` and `G₂`.

Words are unreduced: two letters from the same side may be adjacent, and an
identity letter may occur.  So this is the free monoid on the disjoint union of
`G₁` and `G₂`, not the free product of two groups.  `isReduced` selects the words
whose sides alternate, and `FreeGroupEq` is the relation whose quotient is the
free product. -/
inductive FreeProductWord (G₁ : Type u) (G₂ : Type u) : Type u where
  /-- Empty word (identity). -/
  | nil : FreeProductWord G₁ G₂
  /-- Cons an element from G₁. -/
  | consLeft (x : G₁) (rest : FreeProductWord G₁ G₂) : FreeProductWord G₁ G₂
  /-- Cons an element from G₂. -/
  | consRight (y : G₂) (rest : FreeProductWord G₁ G₂) : FreeProductWord G₁ G₂

namespace FreeProductWord

variable {G₁ : Type u} {G₂ : Type u}

/-- Concatenate two words. -/
noncomputable def concat : FreeProductWord G₁ G₂ → FreeProductWord G₁ G₂ → FreeProductWord G₁ G₂
  | nil, w₂ => w₂
  | consLeft x rest, w₂ => consLeft x (concat rest w₂)
  | consRight y rest, w₂ => consRight y (concat rest w₂)

/-- Length of a word. -/
noncomputable def length : FreeProductWord G₁ G₂ → Nat
  | nil => 0
  | consLeft _ rest => 1 + length rest
  | consRight _ rest => 1 + length rest

/-- Lengths add under concatenation. -/
theorem length_concat (w₁ w₂ : FreeProductWord G₁ G₂) :
    length (concat w₁ w₂) = length w₁ + length w₂ := by
  induction w₁ with
  | nil => simp [concat, length]
  | consLeft x rest ih => simp only [concat, length, ih]; omega
  | consRight y rest ih => simp only [concat, length, ih]; omega

/-- Singleton word from G₁. -/
noncomputable def singleLeft (x : G₁) : FreeProductWord G₁ G₂ := consLeft x nil

/-- Singleton word from G₂. -/
noncomputable def singleRight (y : G₂) : FreeProductWord G₁ G₂ := consRight y nil

/-- Reverse a word. -/
noncomputable def reverse : FreeProductWord G₁ G₂ → FreeProductWord G₁ G₂
  | nil => nil
  | consLeft x rest => concat (reverse rest) (singleLeft x)
  | consRight y rest => concat (reverse rest) (singleRight y)

/-- Map a word by mapping each letter on its side. -/
noncomputable def map {H₁ H₂ : Type v}
    (f : G₁ → H₁) (g : G₂ → H₂) :
    FreeProductWord G₁ G₂ → FreeProductWord H₁ H₂
  | nil => nil
  | consLeft x rest => consLeft (f x) (map f g rest)
  | consRight y rest => consRight (g y) (map f g rest)

@[simp] theorem map_nil {H₁ H₂ : Type v}
    (f : G₁ → H₁) (g : G₂ → H₂) :
    map f g (nil : FreeProductWord G₁ G₂) = nil := rfl

@[simp] theorem map_consLeft {H₁ H₂ : Type v}
    (f : G₁ → H₁) (g : G₂ → H₂) (x : G₁) (rest : FreeProductWord G₁ G₂) :
    map f g (consLeft x rest) = consLeft (f x) (map f g rest) := rfl

@[simp] theorem map_consRight {H₁ H₂ : Type v}
    (f : G₁ → H₁) (g : G₂ → H₂) (y : G₂) (rest : FreeProductWord G₁ G₂) :
    map f g (consRight y rest) = consRight (g y) (map f g rest) := rfl

/-- Equivalence on free-product words induced by equivalences on each side. -/
noncomputable def equiv {H₁ H₂ : Type v}
    (e₁ : SimpleEquiv G₁ H₁) (e₂ : SimpleEquiv G₂ H₂) :
    SimpleEquiv (FreeProductWord G₁ G₂) (FreeProductWord H₁ H₂) where
  toFun := map e₁.toFun e₂.toFun
  invFun := map e₁.invFun e₂.invFun
  left_inv := by
    intro w
    induction w with
    | nil => simp [map]
    | consLeft x rest ih =>
        simp [map, ih, e₁.left_inv]
    | consRight y rest ih =>
        simp [map, ih, e₂.left_inv]
  right_inv := by
    intro w
    induction w with
    | nil => simp [map]
    | consLeft x rest ih =>
        simp [map, ih, e₁.right_inv]
    | consRight y rest ih =>
        simp [map, ih, e₂.right_inv]

/-- Inverse of a word in a free product: reverse and negate each element.
This requires `Neg` instances on the component types (e.g., for ℤ). -/
noncomputable def inverse [Neg G₁] [Neg G₂] : FreeProductWord G₁ G₂ → FreeProductWord G₁ G₂
  | nil => nil
  | consLeft x rest => concat (inverse rest) (singleLeft (-x))
  | consRight y rest => concat (inverse rest) (singleRight (-y))

@[simp] theorem inverse_nil [Neg G₁] [Neg G₂] :
    inverse (nil : FreeProductWord G₁ G₂) = nil := rfl

@[simp] theorem concat_nil_left (w : FreeProductWord G₁ G₂) : concat nil w = w := rfl

@[simp] theorem singleLeft_concat (x : G₁) (w : FreeProductWord G₁ G₂) :
    concat (singleLeft x) w = consLeft x w := rfl

@[simp] theorem singleRight_concat (y : G₂) (w : FreeProductWord G₁ G₂) :
    concat (singleRight y) w = consRight y w := rfl

@[simp] theorem concat_nil_right (w : FreeProductWord G₁ G₂) : concat w nil = w := by
  induction w with
  | nil => rfl
  | consLeft x rest ih => simp [concat, ih]
  | consRight y rest ih => simp [concat, ih]

@[simp] theorem concat_assoc (w₁ w₂ w₃ : FreeProductWord G₁ G₂) :
    concat (concat w₁ w₂) w₃ = concat w₁ (concat w₂ w₃) := by
  induction w₁ with
  | nil => rfl
  | consLeft x rest ih => simp [concat, ih]
  | consRight y rest ih => simp [concat, ih]

/-! ### Inverse Properties -/

/-- Inverse distributes over concatenation (in reverse order). -/
theorem inverse_concat [Neg G₁] [Neg G₂] (w₁ w₂ : FreeProductWord G₁ G₂) :
    inverse (concat w₁ w₂) = concat (inverse w₂) (inverse w₁) := by
  induction w₁ with
  | nil => simp [concat, inverse]
  | consLeft x rest ih =>
      simp only [concat, inverse]
      rw [ih]
      simp only [concat_assoc]
  | consRight y rest ih =>
      simp only [concat, inverse]
      rw [ih]
      simp only [concat_assoc]

/-- Double inverse is identity (requires double negation to be identity). -/
theorem inverse_inverse [Neg G₁] [Neg G₂]
    (hG₁ : ∀ x : G₁, -(-x) = x) (hG₂ : ∀ y : G₂, -(-y) = y)
    (w : FreeProductWord G₁ G₂) : inverse (inverse w) = w := by
  induction w with
  | nil => rfl
  | consLeft x rest ih =>
      simp only [inverse, singleLeft]
      rw [inverse_concat, ih]
      simp only [inverse, hG₁, concat_nil_left, singleLeft_concat]
  | consRight y rest ih =>
      simp only [inverse, singleRight]
      rw [inverse_concat, ih]
      simp only [inverse, hG₂, concat_nil_left, singleRight_concat]

/-- Inverse of a singleton left element. -/
@[simp] theorem inverse_singleLeft [Neg G₁] [Neg G₂] (x : G₁) :
    inverse (singleLeft x : FreeProductWord G₁ G₂) = singleLeft (-x) := by
  simp [inverse, singleLeft]

/-- Inverse of a singleton right element. -/
@[simp] theorem inverse_singleRight [Neg G₁] [Neg G₂] (y : G₂) :
    inverse (singleRight y : FreeProductWord G₁ G₂) = singleRight (-y) := by
  simp [inverse, singleRight]

/-- Inverting a word keeps its length. -/
theorem length_inverse [Neg G₁] [Neg G₂] (w : FreeProductWord G₁ G₂) :
    length (inverse w) = length w := by
  induction w with
  | nil => rfl
  | consLeft x rest ih =>
      simp only [inverse, length_concat, singleLeft, length, ih]; omega
  | consRight y rest ih =>
      simp only [inverse, length_concat, singleRight, length, ih]; omega

/-! ### Alternating Words

The sides of the letters of a normal form in a free product alternate.  A normal
form also has no identity letter, which `isReduced` does not check: it is defined
for types without a zero. -/

/-- The sides of the letters alternate: no two adjacent letters are from the same
side.  Identity letters are allowed. -/
noncomputable def isReduced : FreeProductWord G₁ G₂ → Bool
  | nil => true
  | consLeft _ nil => true
  | consLeft _ (consLeft _ _) => false
  | consLeft _ rest@(consRight _ _) => isReduced rest
  | consRight _ nil => true
  | consRight _ (consRight _ _) => false
  | consRight _ rest@(consLeft _ _) => isReduced rest

/-- The empty word alternates. -/
theorem isReduced_nil : isReduced (nil : FreeProductWord G₁ G₂) = true := by
  unfold isReduced
  rfl

/-- A singleton left word alternates. -/
theorem isReduced_singleLeft (x : G₁) :
    isReduced (singleLeft x : FreeProductWord G₁ G₂) = true := by
  unfold singleLeft isReduced
  rfl

/-- A singleton right word alternates. -/
theorem isReduced_singleRight (y : G₂) :
    isReduced (singleRight y : FreeProductWord G₁ G₂) = true := by
  unfold singleRight isReduced
  rfl

/-- Inductive characterization of alternating words. -/
inductive IsReducedInd : FreeProductWord G₁ G₂ → Prop where
  | nil : IsReducedInd nil
  | singleLeft (x : G₁) : IsReducedInd (singleLeft x)
  | singleRight (y : G₂) : IsReducedInd (singleRight y)
  | consLeftRight (x : G₁) (y : G₂) (rest : FreeProductWord G₁ G₂)
      (h : IsReducedInd (consRight y rest)) :
      IsReducedInd (consLeft x (consRight y rest))
  | consRightLeft (y : G₂) (x : G₁) (rest : FreeProductWord G₁ G₂)
      (h : IsReducedInd (consLeft x rest)) :
      IsReducedInd (consRight y (consLeft x rest))

/-- Boolean `isReduced` implies `IsReducedInd`. -/
theorem isReducedInd_of_isReduced {w : FreeProductWord G₁ G₂} (h : isReduced w = true) :
    IsReducedInd w := by
  induction w with
  | nil => exact IsReducedInd.nil
  | consLeft x rest ih =>
      cases rest with
      | nil => exact IsReducedInd.singleLeft x
      | consLeft x' rest' =>
          unfold isReduced at h
          exact False.elim (Bool.false_ne_true h)
      | consRight y rest' =>
          unfold isReduced at h
          exact IsReducedInd.consLeftRight x y rest' (ih h)
  | consRight y rest ih =>
      cases rest with
      | nil => exact IsReducedInd.singleRight y
      | consRight y' rest' =>
          unfold isReduced at h
          exact False.elim (Bool.false_ne_true h)
      | consLeft x rest' =>
          unfold isReduced at h
          exact IsReducedInd.consRightLeft y x rest' (ih h)

/-! ### Free Product Reduction Relation

For free products of groups (not just sets), we need a reduction relation that:
1. Combines adjacent elements from the same side: `consLeft x (consLeft y rest) ≈ consLeft (x + y) rest`
2. Removes identity elements: `consLeft 0 rest ≈ rest`

This allows proving that `w * inverse(w) = nil` (the group cancellation law). -/

/-- Single-step reduction in a free product word.
This captures both adjacent element combination and identity removal. -/
inductive FreeGroupStep [Add G₁] [Add G₂] [Zero G₁] [Zero G₂] :
    FreeProductWord G₁ G₂ → FreeProductWord G₁ G₂ → Type (u+1) where
  /-- Combine adjacent left elements: consLeft x (consLeft y rest) → consLeft (x + y) rest -/
  | combineLeft (x y : G₁) (rest : FreeProductWord G₁ G₂) :
      FreeGroupStep (consLeft x (consLeft y rest)) (consLeft (x + y) rest)
  /-- Combine adjacent right elements: consRight x (consRight y rest) → consRight (x + y) rest -/
  | combineRight (x y : G₂) (rest : FreeProductWord G₁ G₂) :
      FreeGroupStep (consRight x (consRight y rest)) (consRight (x + y) rest)
  /-- Remove left identity: consLeft 0 rest → rest -/
  | removeLeftZero (rest : FreeProductWord G₁ G₂) :
      FreeGroupStep (consLeft 0 rest) rest
  /-- Remove right identity: consRight 0 rest → rest -/
  | removeRightZero (rest : FreeProductWord G₁ G₂) :
      FreeGroupStep (consRight 0 rest) rest
  /-- Congruence: reduce inside consLeft -/
  | congrLeft (x : G₁) {w w' : FreeProductWord G₁ G₂} :
      FreeGroupStep w w' → FreeGroupStep (consLeft x w) (consLeft x w')
  /-- Congruence: reduce inside consRight -/
  | congrRight (y : G₂) {w w' : FreeProductWord G₁ G₂} :
      FreeGroupStep w w' → FreeGroupStep (consRight y w) (consRight y w')

/-- Multi-step reduction (reflexive-transitive closure). -/
inductive FreeGroupRw [Add G₁] [Add G₂] [Zero G₁] [Zero G₂] :
    FreeProductWord G₁ G₂ → FreeProductWord G₁ G₂ → Prop where
  | refl (w : FreeProductWord G₁ G₂) : FreeGroupRw w w
  | step {w₁ w₂ : FreeProductWord G₁ G₂} :
      FreeGroupStep w₁ w₂ → FreeGroupRw w₁ w₂
  | trans {w₁ w₂ w₃ : FreeProductWord G₁ G₂} :
      FreeGroupRw w₁ w₂ → FreeGroupRw w₂ w₃ → FreeGroupRw w₁ w₃

/-- The equivalence relation generated by `FreeGroupStep`.  If `G₁` and `G₂` are
groups written additively, its quotient is their free product `G₁ * G₂`. -/
inductive FreeGroupEq [Add G₁] [Add G₂] [Zero G₁] [Zero G₂] :
    FreeProductWord G₁ G₂ → FreeProductWord G₁ G₂ → Prop where
  | refl (w : FreeProductWord G₁ G₂) : FreeGroupEq w w
  | step {w₁ w₂ : FreeProductWord G₁ G₂} :
      FreeGroupStep w₁ w₂ → FreeGroupEq w₁ w₂
  | symm {w₁ w₂ : FreeProductWord G₁ G₂} :
      FreeGroupEq w₁ w₂ → FreeGroupEq w₂ w₁
  | trans {w₁ w₂ w₃ : FreeProductWord G₁ G₂} :
      FreeGroupEq w₁ w₂ → FreeGroupEq w₂ w₃ → FreeGroupEq w₁ w₃

namespace FreeGroupEq

variable [Add G₁] [Add G₂] [Zero G₁] [Zero G₂]

/-- FreeGroupRw implies FreeGroupEq. -/
theorem of_rw {w₁ w₂ : FreeProductWord G₁ G₂} (h : FreeGroupRw w₁ w₂) :
    FreeGroupEq w₁ w₂ := by
  induction h with
  | refl w => exact FreeGroupEq.refl w
  | step hs => exact FreeGroupEq.step hs
  | trans _ _ ih1 ih2 => exact FreeGroupEq.trans ih1 ih2

/-- Congruence for consLeft. -/
theorem consLeft_congr (x : G₁) {w w' : FreeProductWord G₁ G₂}
    (h : FreeGroupEq w w') : FreeGroupEq (consLeft x w) (consLeft x w') := by
  induction h with
  | refl _ => exact FreeGroupEq.refl _
  | step hs => exact FreeGroupEq.step (FreeGroupStep.congrLeft x hs)
  | symm _ ih => exact FreeGroupEq.symm ih
  | trans _ _ ih1 ih2 => exact FreeGroupEq.trans ih1 ih2

/-- Congruence for consRight. -/
theorem consRight_congr (y : G₂) {w w' : FreeProductWord G₁ G₂}
    (h : FreeGroupEq w w') : FreeGroupEq (consRight y w) (consRight y w') := by
  induction h with
  | refl _ => exact FreeGroupEq.refl _
  | step hs => exact FreeGroupEq.step (FreeGroupStep.congrRight y hs)
  | symm _ ih => exact FreeGroupEq.symm ih
  | trans _ _ ih1 ih2 => exact FreeGroupEq.trans ih1 ih2

/-- Adjacent left elements can be combined. -/
theorem combineLeft (x y : G₁) (rest : FreeProductWord G₁ G₂) :
    FreeGroupEq (consLeft x (consLeft y rest)) (consLeft (x + y) rest) :=
  FreeGroupEq.step (FreeGroupStep.combineLeft x y rest)

/-- Adjacent right elements can be combined. -/
theorem combineRight (x y : G₂) (rest : FreeProductWord G₁ G₂) :
    FreeGroupEq (consRight x (consRight y rest)) (consRight (x + y) rest) :=
  FreeGroupEq.step (FreeGroupStep.combineRight x y rest)

/-- Left zero can be removed. -/
theorem removeLeftZero (rest : FreeProductWord G₁ G₂) :
    FreeGroupEq (consLeft 0 rest) rest :=
  FreeGroupEq.step (FreeGroupStep.removeLeftZero rest)

/-- Right zero can be removed. -/
theorem removeRightZero (rest : FreeProductWord G₁ G₂) :
    FreeGroupEq (consRight 0 rest) rest :=
  FreeGroupEq.step (FreeGroupStep.removeRightZero rest)

end FreeGroupEq

/-! ### Key Lemma: Cancellation

The key property we need: `concat w (inverse w) ≈ nil` (in FreeGroupEq).
This requires that addition and negation satisfy group laws. -/

/-- FreeGroupStep lifts through concat on the left. -/
theorem freeGroupStep_concat_left [Add G₁] [Add G₂] [Zero G₁] [Zero G₂]
    (w₂ : FreeProductWord G₁ G₂) {w₁ w₁' : FreeProductWord G₁ G₂}
    (h : FreeGroupStep w₁ w₁') :
    FreeGroupEq (concat w₁ w₂) (concat w₁' w₂) := by
  induction h with
  | combineLeft x y rest =>
      simp only [concat]
      exact FreeGroupEq.step (FreeGroupStep.combineLeft x y (concat rest w₂))
  | combineRight x y rest =>
      simp only [concat]
      exact FreeGroupEq.step (FreeGroupStep.combineRight x y (concat rest w₂))
  | removeLeftZero rest =>
      simp only [concat]
      exact FreeGroupEq.step (FreeGroupStep.removeLeftZero _)
  | removeRightZero rest =>
      simp only [concat]
      exact FreeGroupEq.step (FreeGroupStep.removeRightZero _)
  | congrLeft x _ ih =>
      simp only [concat]
      exact FreeGroupEq.consLeft_congr x ih
  | congrRight y _ ih =>
      simp only [concat]
      exact FreeGroupEq.consRight_congr y ih

/-- Concatenation respects FreeGroupEq on the left. -/
theorem concat_freeGroupEq_left [Add G₁] [Add G₂] [Zero G₁] [Zero G₂]
    (w₂ : FreeProductWord G₁ G₂) {w₁ w₁' : FreeProductWord G₁ G₂}
    (h : FreeGroupEq w₁ w₁') :
    FreeGroupEq (concat w₁ w₂) (concat w₁' w₂) := by
  induction h with
  | refl _ => exact FreeGroupEq.refl _
  | step hs => exact freeGroupStep_concat_left w₂ hs
  | symm _ ih => exact FreeGroupEq.symm ih
  | trans _ _ ih1 ih2 => exact FreeGroupEq.trans ih1 ih2

/-- Concatenation respects FreeGroupEq on the right. -/
theorem concat_freeGroupEq_right [Add G₁] [Add G₂] [Zero G₁] [Zero G₂]
    (w₁ : FreeProductWord G₁ G₂) {w₂ w₂' : FreeProductWord G₁ G₂}
    (h : FreeGroupEq w₂ w₂') :
    FreeGroupEq (concat w₁ w₂) (concat w₁ w₂') := by
  induction w₁ with
  | nil => exact h
  | consLeft x rest ih =>
      simp only [concat]
      exact FreeGroupEq.consLeft_congr x ih
  | consRight y rest ih =>
      simp only [concat]
      exact FreeGroupEq.consRight_congr y ih

/-- Key cancellation lemma: `concat (singleLeft x) (singleLeft (-x)) ≈ nil`
when `x + (-x) = 0`. -/
theorem singleLeft_cancel [Add G₁] [Add G₂] [Zero G₁] [Zero G₂] [Neg G₁]
    (hadd : ∀ x : G₁, x + (-x) = 0) (x : G₁) :
    FreeGroupEq (concat (singleLeft x) (singleLeft (-x)))
                (nil : FreeProductWord G₁ G₂) := by
  simp only [singleLeft, concat]
  -- consLeft x (consLeft (-x) nil) → consLeft (x + (-x)) nil → consLeft 0 nil → nil
  apply FreeGroupEq.trans (FreeGroupEq.combineLeft x (-x) nil)
  rw [hadd]
  exact FreeGroupEq.removeLeftZero nil

/-- Key cancellation lemma: `concat (singleRight y) (singleRight (-y)) ≈ nil`
when `y + (-y) = 0`. -/
theorem singleRight_cancel [Add G₁] [Add G₂] [Zero G₁] [Zero G₂] [Neg G₂]
    (hadd : ∀ y : G₂, y + (-y) = 0) (y : G₂) :
    FreeGroupEq (concat (singleRight y) (singleRight (-y)))
                (nil : FreeProductWord G₁ G₂) := by
  simp only [singleRight, concat]
  apply FreeGroupEq.trans (FreeGroupEq.combineRight y (-y) nil)
  rw [hadd]
  exact FreeGroupEq.removeRightZero nil

/-- The main cancellation theorem: `concat w (inverse w) ≈ nil`.
This is the key property making free products into groups. -/
theorem concat_inverse_nil [Add G₁] [Add G₂] [Zero G₁] [Zero G₂] [Neg G₁] [Neg G₂]
    (haddG₁ : ∀ x : G₁, x + (-x) = 0)
    (haddG₂ : ∀ y : G₂, y + (-y) = 0)
    (w : FreeProductWord G₁ G₂) :
    FreeGroupEq (concat w (inverse w)) nil := by
  induction w with
  | nil =>
      simp only [inverse, concat]
      exact FreeGroupEq.refl nil
  | consLeft x rest ih =>
      -- inverse (consLeft x rest) = concat (inverse rest) (singleLeft (-x))
      -- concat (consLeft x rest) (concat (inverse rest) (singleLeft (-x)))
      -- = consLeft x (concat rest (concat (inverse rest) (singleLeft (-x))))
      -- By associativity: = consLeft x (concat (concat rest (inverse rest)) (singleLeft (-x)))
      -- By ih: ≈ consLeft x (concat nil (singleLeft (-x)))
      --       = consLeft x (singleLeft (-x))
      --       = consLeft x (consLeft (-x) nil)
      -- By combine + remove: ≈ nil
      simp only [inverse, concat]
      -- Goal: FreeGroupEq (consLeft x (concat rest (concat (inverse rest) (singleLeft (-x))))) nil
      have h1 : FreeGroupEq
          (consLeft x (concat rest (concat (inverse rest) (singleLeft (-x)))))
          (consLeft x (concat (concat rest (inverse rest)) (singleLeft (-x)))) := by
        apply FreeGroupEq.consLeft_congr
        rw [concat_assoc]
        exact FreeGroupEq.refl _
      apply FreeGroupEq.trans h1
      have h2 : FreeGroupEq
          (consLeft x (concat (concat rest (inverse rest)) (singleLeft (-x))))
          (consLeft x (concat nil (singleLeft (-x)))) := by
        apply FreeGroupEq.consLeft_congr
        exact concat_freeGroupEq_left _ ih
      apply FreeGroupEq.trans h2
      simp only [concat]
      -- consLeft x (consLeft (-x) nil) ≈ nil
      apply FreeGroupEq.trans (FreeGroupEq.combineLeft x (-x) nil)
      rw [haddG₁]
      exact FreeGroupEq.removeLeftZero nil
  | consRight y rest ih =>
      simp only [inverse, concat]
      have h1 : FreeGroupEq
          (consRight y (concat rest (concat (inverse rest) (singleRight (-y)))))
          (consRight y (concat (concat rest (inverse rest)) (singleRight (-y)))) := by
        apply FreeGroupEq.consRight_congr
        rw [concat_assoc]
        exact FreeGroupEq.refl _
      apply FreeGroupEq.trans h1
      have h2 : FreeGroupEq
          (consRight y (concat (concat rest (inverse rest)) (singleRight (-y))))
          (consRight y (concat nil (singleRight (-y)))) := by
        apply FreeGroupEq.consRight_congr
        exact concat_freeGroupEq_left _ ih
      apply FreeGroupEq.trans h2
      simp only [concat]
      apply FreeGroupEq.trans (FreeGroupEq.combineRight y (-y) nil)
      rw [haddG₂]
      exact FreeGroupEq.removeRightZero nil

/-- Inverse respects FreeGroupStep.
This requires the group anti-homomorphism property: -(x + y) = (-y) + (-x). -/
theorem inverse_freeGroupStep [Add G₁] [Add G₂] [Zero G₁] [Zero G₂] [Neg G₁] [Neg G₂]
    (hnegG₁ : ∀ x y : G₁, -(x + y) = (-y) + (-x))
    (hnegG₂ : ∀ x y : G₂, -(x + y) = (-y) + (-x))
    (hnegZeroG₁ : -(0 : G₁) = 0)
    (hnegZeroG₂ : -(0 : G₂) = 0)
    {w₁ w₂ : FreeProductWord G₁ G₂}
    (h : FreeGroupStep w₁ w₂) :
    FreeGroupEq (inverse w₁) (inverse w₂) := by
  induction h with
  | combineLeft x y rest =>
      -- inverse (consLeft x (consLeft y rest)) = concat (concat (inverse rest) (singleLeft (-y))) (singleLeft (-x))
      -- inverse (consLeft (x+y) rest) = concat (inverse rest) (singleLeft (-(x+y)))
      simp only [inverse]
      -- Need: concat (concat (inverse rest) (singleLeft (-y))) (singleLeft (-x)) ≈
      --       concat (inverse rest) (singleLeft (-(x+y)))
      -- Use associativity and combine
      rw [concat_assoc]
      apply concat_freeGroupEq_right
      -- Need: concat (singleLeft (-y)) (singleLeft (-x)) ≈ singleLeft (-(x+y))
      simp only [singleLeft, concat]
      -- consLeft (-y) (consLeft (-x) nil) ≈ consLeft (-(x+y)) nil
      apply FreeGroupEq.trans (FreeGroupEq.combineLeft (-y) (-x) nil)
      rw [← hnegG₁]
      exact FreeGroupEq.refl _
  | combineRight x y rest =>
      simp only [inverse]
      rw [concat_assoc]
      apply concat_freeGroupEq_right
      simp only [singleRight, concat]
      apply FreeGroupEq.trans (FreeGroupEq.combineRight (-y) (-x) nil)
      rw [← hnegG₂]
      exact FreeGroupEq.refl _
  | removeLeftZero rest =>
      -- inverse (consLeft 0 rest) = concat (inverse rest) (singleLeft (-0))
      -- inverse rest
      simp only [inverse]
      -- concat (inverse rest) (singleLeft (-0)) ≈ inverse rest
      rw [hnegZeroG₁]
      simp only [singleLeft]
      -- Goal: FreeGroupEq (concat (inverse rest) (consLeft 0 nil)) (inverse rest)
      -- Use: concat (inverse rest) (consLeft 0 nil) ≈ concat (inverse rest) nil ≈ inverse rest
      apply FreeGroupEq.trans (concat_freeGroupEq_right (inverse rest) (FreeGroupEq.removeLeftZero nil))
      simp only [concat_nil_right]
      exact FreeGroupEq.refl _
  | removeRightZero rest =>
      simp only [inverse]
      rw [hnegZeroG₂]
      simp only [singleRight]
      -- Goal: FreeGroupEq (concat (inverse rest) (consRight 0 nil)) (inverse rest)
      apply FreeGroupEq.trans (concat_freeGroupEq_right (inverse rest) (FreeGroupEq.removeRightZero nil))
      simp only [concat_nil_right]
      exact FreeGroupEq.refl _
  | congrLeft x _ ih =>
      simp only [inverse]
      exact concat_freeGroupEq_left _ ih
  | congrRight y _ ih =>
      simp only [inverse]
      exact concat_freeGroupEq_left _ ih

/-- Right cancellation: `concat (inverse w) w ≈ nil`. -/
theorem inverse_concat_nil [Add G₁] [Add G₂] [Zero G₁] [Zero G₂] [Neg G₁] [Neg G₂]
    (haddG₁ : ∀ x : G₁, (-x) + x = 0)
    (haddG₂ : ∀ y : G₂, (-y) + y = 0)
    (w : FreeProductWord G₁ G₂) :
    FreeGroupEq (concat (inverse w) w) nil := by
  induction w with
  | nil =>
      simp only [inverse, concat]
      exact FreeGroupEq.refl nil
  | consLeft x rest ih =>
      -- inverse (consLeft x rest) = concat (inverse rest) (singleLeft (-x))
      -- concat (concat (inverse rest) (singleLeft (-x))) (consLeft x rest)
      -- By assoc: = concat (inverse rest) (concat (singleLeft (-x)) (consLeft x rest))
      --          = concat (inverse rest) (consLeft (-x) (consLeft x rest))
      -- By combine: ≈ concat (inverse rest) (consLeft ((-x) + x) rest)
      --            = concat (inverse rest) (consLeft 0 rest)
      -- By remove: ≈ concat (inverse rest) rest
      -- By ih: ≈ nil
      simp only [inverse]
      rw [concat_assoc]
      simp only [singleLeft, concat]
      -- Goal: FreeGroupEq (concat (inverse rest) (consLeft (-x) (consLeft x rest))) nil
      have h1 : FreeGroupEq (consLeft (-x) (consLeft x rest)) (consLeft ((-x) + x) rest) :=
        FreeGroupEq.combineLeft (-x) x rest
      have h2 : FreeGroupEq (concat (inverse rest) (consLeft (-x) (consLeft x rest)))
                            (concat (inverse rest) (consLeft ((-x) + x) rest)) :=
        concat_freeGroupEq_right _ h1
      apply FreeGroupEq.trans h2
      rw [haddG₁]
      have h3 : FreeGroupEq (consLeft 0 rest) rest := FreeGroupEq.removeLeftZero rest
      have h4 : FreeGroupEq (concat (inverse rest) (consLeft 0 rest))
                            (concat (inverse rest) rest) :=
        concat_freeGroupEq_right _ h3
      apply FreeGroupEq.trans h4
      exact ih
  | consRight y rest ih =>
      simp only [inverse]
      rw [concat_assoc]
      simp only [singleRight, concat]
      have h1 : FreeGroupEq (consRight (-y) (consRight y rest)) (consRight ((-y) + y) rest) :=
        FreeGroupEq.combineRight (-y) y rest
      have h2 : FreeGroupEq (concat (inverse rest) (consRight (-y) (consRight y rest)))
                            (concat (inverse rest) (consRight ((-y) + y) rest)) :=
        concat_freeGroupEq_right _ h1
      apply FreeGroupEq.trans h2
      rw [haddG₂]
      have h3 : FreeGroupEq (consRight 0 rest) rest := FreeGroupEq.removeRightZero rest
      have h4 : FreeGroupEq (concat (inverse rest) (consRight 0 rest))
                            (concat (inverse rest) rest) :=
        concat_freeGroupEq_right _ h3
      apply FreeGroupEq.trans h4
      exact ih

end FreeProductWord

/-! ## Words up to Amalgamation

For the full SVK theorem, we need the amalgamated free product G₁ *_H G₂
where H maps into both G₁ and G₂.  This section imposes only the relation
`i₁ h = i₂ h` on words.  The result is a monoid.  It is not a group as soon as there is a
letter, since no letters are combined and no identity letter is removed.  The
amalgamated free product of groups is `FullAmalgamatedFreeProduct`, in the next section.
-/

/-- The amalgamation relation on words.
Two words are related if they differ by the amalgamation relation:
for h : H, i₁(h) in G₁ equals i₂(h) in G₂. -/
inductive AmalgRelation {G₁ G₂ H : Type u}
    (i₁ : H → G₁) (i₂ : H → G₂) :
    FreeProductWord G₁ G₂ → FreeProductWord G₁ G₂ → Prop where
  /-- i₁(h) can be replaced by i₂(h). -/
  | amalgLeftToRight (h : H) (pre suf : FreeProductWord G₁ G₂) :
      AmalgRelation i₁ i₂
        (FreeProductWord.concat pre
          (FreeProductWord.concat (FreeProductWord.singleLeft (i₁ h)) suf))
        (FreeProductWord.concat pre
          (FreeProductWord.concat (FreeProductWord.singleRight (i₂ h)) suf))
  /-- i₂(h) can be replaced by i₁(h). -/
  | amalgRightToLeft (h : H) (pre suf : FreeProductWord G₁ G₂) :
      AmalgRelation i₁ i₂
        (FreeProductWord.concat pre
          (FreeProductWord.concat (FreeProductWord.singleRight (i₂ h)) suf))
        (FreeProductWord.concat pre
          (FreeProductWord.concat (FreeProductWord.singleLeft (i₁ h)) suf))

/-- The equivalence relation generated by amalgamation alone.  It exchanges the
letters `i₁ h` and `i₂ h` and does nothing else, so equivalent words have the same
length (`AmalgEquiv.length_eq`).  `FullAmalgEquiv` adds the group laws. -/
inductive AmalgEquiv {G₁ G₂ H : Type u} (i₁ : H → G₁) (i₂ : H → G₂) :
    FreeProductWord G₁ G₂ → FreeProductWord G₁ G₂ → Prop where
  | refl (w : FreeProductWord G₁ G₂) : AmalgEquiv i₁ i₂ w w
  | step {w₁ w₂ : FreeProductWord G₁ G₂} :
      AmalgRelation i₁ i₂ w₁ w₂ → AmalgEquiv i₁ i₂ w₁ w₂
  | symm {w₁ w₂ : FreeProductWord G₁ G₂} :
      AmalgEquiv i₁ i₂ w₁ w₂ → AmalgEquiv i₁ i₂ w₂ w₁
  | trans {w₁ w₂ w₃ : FreeProductWord G₁ G₂} :
      AmalgEquiv i₁ i₂ w₁ w₂ → AmalgEquiv i₁ i₂ w₂ w₃ → AmalgEquiv i₁ i₂ w₁ w₃

/-- Equivalent words have the same length. -/
theorem AmalgEquiv.length_eq {G₁ G₂ H : Type u} {i₁ : H → G₁} {i₂ : H → G₂}
    {w₁ w₂ : FreeProductWord G₁ G₂} (h : AmalgEquiv i₁ i₂ w₁ w₂) :
    w₁.length = w₂.length := by
  induction h with
  | refl _ => rfl
  | step h =>
      cases h <;>
        simp only [FreeProductWord.length_concat, FreeProductWord.singleLeft,
          FreeProductWord.singleRight, FreeProductWord.length]
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Words in `G₁` and `G₂` up to amalgamation alone.

This is not the amalgamated free product of groups.  Letters are never combined and
identity letters are never removed, so the empty word differs from the letter `0`
(`AmalgamatedWords.one_ne_inl`), and `x · inv x` is the empty word only if `x` is
(`AmalgamatedWords.mul_inv_eq_one_iff`).  It is the quotient, by `i₁ h = i₂ h`, of the
free monoid on the disjoint union of `G₁` and `G₂`.  The amalgamated free product of
groups is `FullAmalgamatedFreeProduct`, and `AmalgamatedWords.toFull` maps this type onto
it. -/
noncomputable def AmalgamatedWords (G₁ G₂ H : Type u) (i₁ : H → G₁) (i₂ : H → G₂) : Type u :=
  Quot (AmalgEquiv i₁ i₂)

namespace AmalgamatedWords

variable {G₁ G₂ H : Type u} {i₁ : H → G₁} {i₂ : H → G₂}

/-- The class of a word up to amalgamation. -/
noncomputable def ofWord (w : FreeProductWord G₁ G₂) : AmalgamatedWords G₁ G₂ H i₁ i₂ :=
  Quot.mk _ w

/-- Identity element (empty word). -/
noncomputable def one : AmalgamatedWords G₁ G₂ H i₁ i₂ := ofWord .nil

/-- Embed an element of G₁. -/
noncomputable def inl (x : G₁) : AmalgamatedWords G₁ G₂ H i₁ i₂ :=
  ofWord (FreeProductWord.singleLeft x)

/-- Embed an element of G₂. -/
noncomputable def inr (y : G₂) : AmalgamatedWords G₁ G₂ H i₁ i₂ :=
  ofWord (FreeProductWord.singleRight y)

/-- The amalgamation: i₁(h) = i₂(h) in the product. -/
theorem amalgamate (h : H) :
    inl (i₁ h) = inr (i₂ h) (G₁ := G₁) (G₂ := G₂) (H := H) (i₁ := i₁) (i₂ := i₂) := by
  unfold inl inr ofWord
  apply Quot.sound
  apply AmalgEquiv.step
  have h1 : FreeProductWord.singleLeft (G₂ := G₂) (i₁ h) =
      FreeProductWord.concat (G₁ := G₁) (G₂ := G₂) .nil
        (FreeProductWord.concat (FreeProductWord.singleLeft (G₂ := G₂) (i₁ h))
          (FreeProductWord.nil (G₁ := G₁) (G₂ := G₂))) := by
    simp [FreeProductWord.concat, FreeProductWord.singleLeft]
  have h2 : FreeProductWord.singleRight (G₁ := G₁) (i₂ h) =
      FreeProductWord.concat (G₁ := G₁) (G₂ := G₂) .nil
        (FreeProductWord.concat (FreeProductWord.singleRight (G₁ := G₁) (i₂ h))
          (FreeProductWord.nil (G₁ := G₁) (G₂ := G₂))) := by
    simp [FreeProductWord.concat, FreeProductWord.singleRight]
  rw [h1, h2]
  exact AmalgRelation.amalgLeftToRight h
    (FreeProductWord.nil (G₁ := G₁) (G₂ := G₂))
    (FreeProductWord.nil (G₁ := G₁) (G₂ := G₂))

/-- Multiplication helper on words. -/
noncomputable def mulWord (w₁ w₂ : FreeProductWord G₁ G₂) : FreeProductWord G₁ G₂ :=
  FreeProductWord.concat w₁ w₂

/-- Concatenation respects the equivalence relation on the left. -/
theorem concat_respects_left (w₂ : FreeProductWord G₁ G₂) {w₁ w₁' : FreeProductWord G₁ G₂}
    (h : AmalgEquiv i₁ i₂ w₁ w₁') :
    AmalgEquiv i₁ i₂ (FreeProductWord.concat w₁ w₂) (FreeProductWord.concat w₁' w₂) := by
  induction h with
  | refl w => exact AmalgEquiv.refl _
  | step hr =>
      cases hr with
      | amalgLeftToRight h pre suf =>
          apply AmalgEquiv.step
          simp only [FreeProductWord.concat_assoc]
          exact AmalgRelation.amalgLeftToRight h pre (FreeProductWord.concat suf w₂)
      | amalgRightToLeft h pre suf =>
          apply AmalgEquiv.step
          simp only [FreeProductWord.concat_assoc]
          exact AmalgRelation.amalgRightToLeft h pre (FreeProductWord.concat suf w₂)
  | symm _ ih => exact AmalgEquiv.symm ih
  | trans _ _ ih1 ih2 => exact AmalgEquiv.trans ih1 ih2

/-- Concatenation respects the equivalence relation on the right. -/
theorem concat_respects_right (w₁ : FreeProductWord G₁ G₂) {w₂ w₂' : FreeProductWord G₁ G₂}
    (h : AmalgEquiv i₁ i₂ w₂ w₂') :
    AmalgEquiv i₁ i₂ (FreeProductWord.concat w₁ w₂) (FreeProductWord.concat w₁ w₂') := by
  induction h with
  | refl w => exact AmalgEquiv.refl _
  | step hr =>
      cases hr with
      | amalgLeftToRight hh pre suf =>
          apply AmalgEquiv.step
          have : FreeProductWord.concat w₁ (FreeProductWord.concat pre
              (FreeProductWord.concat (FreeProductWord.singleLeft (i₁ hh)) suf)) =
            FreeProductWord.concat (FreeProductWord.concat w₁ pre)
              (FreeProductWord.concat (FreeProductWord.singleLeft (i₁ hh)) suf) := by
            simp [FreeProductWord.concat_assoc]
          have h2 : FreeProductWord.concat w₁ (FreeProductWord.concat pre
              (FreeProductWord.concat (FreeProductWord.singleRight (i₂ hh)) suf)) =
            FreeProductWord.concat (FreeProductWord.concat w₁ pre)
              (FreeProductWord.concat (FreeProductWord.singleRight (i₂ hh)) suf) := by
            simp [FreeProductWord.concat_assoc]
          rw [this, h2]
          exact AmalgRelation.amalgLeftToRight hh (FreeProductWord.concat w₁ pre) suf
      | amalgRightToLeft hh pre suf =>
          apply AmalgEquiv.step
          have : FreeProductWord.concat w₁ (FreeProductWord.concat pre
              (FreeProductWord.concat (FreeProductWord.singleRight (i₂ hh)) suf)) =
            FreeProductWord.concat (FreeProductWord.concat w₁ pre)
              (FreeProductWord.concat (FreeProductWord.singleRight (i₂ hh)) suf) := by
            simp [FreeProductWord.concat_assoc]
          have h2 : FreeProductWord.concat w₁ (FreeProductWord.concat pre
              (FreeProductWord.concat (FreeProductWord.singleLeft (i₁ hh)) suf)) =
            FreeProductWord.concat (FreeProductWord.concat w₁ pre)
              (FreeProductWord.concat (FreeProductWord.singleLeft (i₁ hh)) suf) := by
            simp [FreeProductWord.concat_assoc]
          rw [this, h2]
          exact AmalgRelation.amalgRightToLeft hh (FreeProductWord.concat w₁ pre) suf
  | symm _ ih => exact AmalgEquiv.symm ih
  | trans _ _ ih1 ih2 => exact AmalgEquiv.trans ih1 ih2

/-- Multiplication helper: multiply a word on the right. -/
noncomputable def mulWordRight (w₂ : FreeProductWord G₁ G₂) :
    AmalgamatedWords G₁ G₂ H i₁ i₂ → AmalgamatedWords G₁ G₂ H i₁ i₂ :=
  Quot.lift
    (fun w₁ => ofWord (FreeProductWord.concat w₁ w₂))
    (fun _ _ h => Quot.sound (concat_respects_left w₂ h))

/-- Multiplication of words up to amalgamation, by concatenation. -/
noncomputable def mul (x y : AmalgamatedWords G₁ G₂ H i₁ i₂) :
    AmalgamatedWords G₁ G₂ H i₁ i₂ :=
  Quot.lift
    (fun w₂ => mulWordRight w₂ x)
    (fun w₂ w₂' h => by
      induction x using Quot.ind with
      | _ w₁ =>
        unfold mulWordRight
        apply Quot.sound
        exact concat_respects_right w₁ h)
    y

noncomputable instance : Mul (AmalgamatedWords G₁ G₂ H i₁ i₂) := ⟨mul⟩
noncomputable instance : One (AmalgamatedWords G₁ G₂ H i₁ i₂) := ⟨one⟩

@[simp] theorem one_mul' (x : AmalgamatedWords G₁ G₂ H i₁ i₂) : mul one x = x := by
  induction x using Quot.ind with
  | _ w =>
    show mul one (Quot.mk _ w) = Quot.mk _ w
    rfl

@[simp] theorem mul_one' (x : AmalgamatedWords G₁ G₂ H i₁ i₂) : mul x one = x := by
  induction x using Quot.ind with
  | _ w =>
    show mul (Quot.mk _ w) one = Quot.mk _ w
    simp only [mul, one, ofWord, mulWordRight, FreeProductWord.concat_nil_right]
    rfl

theorem mul_assoc' (x y z : AmalgamatedWords G₁ G₂ H i₁ i₂) :
    mul (mul x y) z = mul x (mul y z) := by
  induction x using Quot.ind with
  | _ w₁ =>
    induction y using Quot.ind with
    | _ w₂ =>
      induction z using Quot.ind with
      | _ w₃ =>
        show mul (mul (Quot.mk _ w₁) (Quot.mk _ w₂)) (Quot.mk _ w₃) =
             mul (Quot.mk _ w₁) (mul (Quot.mk _ w₂) (Quot.mk _ w₃))
        simp only [mul, ofWord, mulWordRight, FreeProductWord.concat_assoc]
        rfl

/-! ### Inverse Operation -/

/-- Inverse respects the amalgamation relation.
If `w₁ ≈ w₂` via amalgamation, then `inverse w₁ ≈ inverse w₂`.

This requires that the amalgamation maps commute with negation:
`-i₁(h) = i₁(-h)` and `-i₂(h) = i₂(-h)`. This is automatic for group homomorphisms. -/
theorem inverse_respects_amalg [Neg G₁] [Neg G₂] [Neg H]
    (hi₁ : ∀ h : H, -(i₁ h) = i₁ (-h))  -- i₁ commutes with negation
    (hi₂ : ∀ h : H, -(i₂ h) = i₂ (-h))  -- i₂ commutes with negation
    {w₁ w₂ : FreeProductWord G₁ G₂}
    (h : AmalgEquiv i₁ i₂ w₁ w₂) :
    AmalgEquiv i₁ i₂ (FreeProductWord.inverse w₁) (FreeProductWord.inverse w₂) := by
  induction h with
  | refl _ => exact AmalgEquiv.refl _
  | step hr =>
      cases hr with
      | amalgLeftToRight hh pre suf =>
          -- inverse (concat pre (concat (singleLeft (i₁ hh)) suf))
          -- = concat (concat (inverse suf) (singleLeft (-(i₁ hh)))) (inverse pre)
          -- We need to show this ≈ concat (concat (inverse suf) (singleRight (-(i₂ hh)))) (inverse pre)
          simp only [FreeProductWord.inverse_concat]
          -- Use associativity to restructure: (A · B) · C = A · (B · C)
          have assoc1 : FreeProductWord.concat
              (FreeProductWord.concat (FreeProductWord.inverse suf)
                (FreeProductWord.inverse (FreeProductWord.singleLeft (i₁ hh))))
              (FreeProductWord.inverse pre) =
            FreeProductWord.concat (FreeProductWord.inverse suf)
              (FreeProductWord.concat
                (FreeProductWord.inverse (FreeProductWord.singleLeft (i₁ hh)))
                (FreeProductWord.inverse pre)) := by
            simp [FreeProductWord.concat_assoc]
          have assoc2 : FreeProductWord.concat
              (FreeProductWord.concat (FreeProductWord.inverse suf)
                (FreeProductWord.inverse (FreeProductWord.singleRight (i₂ hh))))
              (FreeProductWord.inverse pre) =
            FreeProductWord.concat (FreeProductWord.inverse suf)
              (FreeProductWord.concat
                (FreeProductWord.inverse (FreeProductWord.singleRight (i₂ hh)))
                (FreeProductWord.inverse pre)) := by
            simp [FreeProductWord.concat_assoc]
          rw [assoc1, assoc2]
          apply concat_respects_right
          apply concat_respects_left
          simp only [FreeProductWord.inverse_singleLeft, FreeProductWord.inverse_singleRight]
          rw [hi₁ hh, hi₂ hh]
          apply AmalgEquiv.step
          -- Goal: AmalgRelation ... (singleLeft (i₁ (-hh))) (singleRight (i₂ (-hh)))
          have h1 : (FreeProductWord.singleLeft (i₁ (-hh)) : FreeProductWord G₁ G₂) =
              FreeProductWord.concat (FreeProductWord.nil : FreeProductWord G₁ G₂)
                (FreeProductWord.concat (FreeProductWord.singleLeft (i₁ (-hh)))
                  (FreeProductWord.nil : FreeProductWord G₁ G₂)) := rfl
          have h2 : (FreeProductWord.singleRight (i₂ (-hh)) : FreeProductWord G₁ G₂) =
              FreeProductWord.concat (FreeProductWord.nil : FreeProductWord G₁ G₂)
                (FreeProductWord.concat (FreeProductWord.singleRight (i₂ (-hh)))
                  (FreeProductWord.nil : FreeProductWord G₁ G₂)) := rfl
          rw [h1, h2]
          exact AmalgRelation.amalgLeftToRight (-hh)
            (FreeProductWord.nil : FreeProductWord G₁ G₂)
            (FreeProductWord.nil : FreeProductWord G₁ G₂)
      | amalgRightToLeft hh pre suf =>
          simp only [FreeProductWord.inverse_concat]
          have assoc1 : FreeProductWord.concat
              (FreeProductWord.concat (FreeProductWord.inverse suf)
                (FreeProductWord.inverse (FreeProductWord.singleRight (i₂ hh))))
              (FreeProductWord.inverse pre) =
            FreeProductWord.concat (FreeProductWord.inverse suf)
              (FreeProductWord.concat
                (FreeProductWord.inverse (FreeProductWord.singleRight (i₂ hh)))
                (FreeProductWord.inverse pre)) := by
            simp [FreeProductWord.concat_assoc]
          have assoc2 : FreeProductWord.concat
              (FreeProductWord.concat (FreeProductWord.inverse suf)
                (FreeProductWord.inverse (FreeProductWord.singleLeft (i₁ hh))))
              (FreeProductWord.inverse pre) =
            FreeProductWord.concat (FreeProductWord.inverse suf)
              (FreeProductWord.concat
                (FreeProductWord.inverse (FreeProductWord.singleLeft (i₁ hh)))
                (FreeProductWord.inverse pre)) := by
            simp [FreeProductWord.concat_assoc]
          rw [assoc1, assoc2]
          apply concat_respects_right
          apply concat_respects_left
          simp only [FreeProductWord.inverse_singleLeft, FreeProductWord.inverse_singleRight]
          rw [hi₁ hh, hi₂ hh]
          apply AmalgEquiv.step
          have h1 : (FreeProductWord.singleRight (i₂ (-hh)) : FreeProductWord G₁ G₂) =
              FreeProductWord.concat (FreeProductWord.nil : FreeProductWord G₁ G₂)
                (FreeProductWord.concat (FreeProductWord.singleRight (i₂ (-hh)))
                  (FreeProductWord.nil : FreeProductWord G₁ G₂)) := rfl
          have h2 : (FreeProductWord.singleLeft (i₁ (-hh)) : FreeProductWord G₁ G₂) =
              FreeProductWord.concat (FreeProductWord.nil : FreeProductWord G₁ G₂)
                (FreeProductWord.concat (FreeProductWord.singleLeft (i₁ (-hh)))
                  (FreeProductWord.nil : FreeProductWord G₁ G₂)) := rfl
          rw [h1, h2]
          exact AmalgRelation.amalgRightToLeft (-hh)
            (FreeProductWord.nil : FreeProductWord G₁ G₂)
            (FreeProductWord.nil : FreeProductWord G₁ G₂)
  | symm _ ih => exact AmalgEquiv.symm ih
  | trans _ _ ih1 ih2 => exact AmalgEquiv.trans ih1 ih2

/-- Reverse a word and negate its letters.
Requires that the amalgamation maps commute with negation.

This reverses products (`inv_mul`) and need not be a bijection, since nothing is assumed
about negation on the factors.  It is not a group inverse:
`x · inv x` is the identity only for the identity itself
(`mul_inv_eq_one_iff`).  The group inverse is `FullAmalgamatedFreeProduct.inv`. -/
noncomputable def inv [Neg G₁] [Neg G₂] [Neg H]
    (hi₁ : ∀ h : H, -(i₁ h) = i₁ (-h))
    (hi₂ : ∀ h : H, -(i₂ h) = i₂ (-h))
    (x : AmalgamatedWords G₁ G₂ H i₁ i₂) :
    AmalgamatedWords G₁ G₂ H i₁ i₂ :=
  Quot.lift
    (fun w => ofWord (FreeProductWord.inverse w))
    (fun _ _ h => Quot.sound (inverse_respects_amalg hi₁ hi₂ h))
    x

/-- Inverse of identity is identity. -/
@[simp] theorem inv_one [Neg G₁] [Neg G₂] [Neg H]
    (hi₁ : ∀ h : H, -(i₁ h) = i₁ (-h))
    (hi₂ : ∀ h : H, -(i₂ h) = i₂ (-h)) :
    inv hi₁ hi₂ (one : AmalgamatedWords G₁ G₂ H i₁ i₂) = one := by
  simp only [inv, one, ofWord, FreeProductWord.inverse_nil]
  rfl

/-- Inverse distributes over multiplication (in reverse order). -/
theorem inv_mul [Neg G₁] [Neg G₂] [Neg H]
    (hi₁ : ∀ h : H, -(i₁ h) = i₁ (-h))
    (hi₂ : ∀ h : H, -(i₂ h) = i₂ (-h))
    (x y : AmalgamatedWords G₁ G₂ H i₁ i₂) :
    inv hi₁ hi₂ (mul x y) = mul (inv hi₁ hi₂ y) (inv hi₁ hi₂ x) := by
  induction x using Quot.ind with
  | _ _w₁ =>
    induction y using Quot.ind with
    | _ _w₂ =>
      simp only [inv, mul, ofWord, mulWordRight, FreeProductWord.inverse_concat]
      rfl

/-! ### Why this is not a group

Word length is defined on the quotient and adds under multiplication, so only the
empty word can have an inverse. -/

/-- Word length on classes of words up to amalgamation. -/
noncomputable def length : AmalgamatedWords G₁ G₂ H i₁ i₂ → Nat :=
  Quot.lift FreeProductWord.length (fun _ _ h => h.length_eq)

@[simp] theorem length_one :
    length (one : AmalgamatedWords G₁ G₂ H i₁ i₂) = 0 := rfl

@[simp] theorem length_inl (x : G₁) :
    length (inl x : AmalgamatedWords G₁ G₂ H i₁ i₂) = 1 := rfl

@[simp] theorem length_inr (y : G₂) :
    length (inr y : AmalgamatedWords G₁ G₂ H i₁ i₂) = 1 := rfl

/-- Lengths add under multiplication. -/
theorem length_mul (x y : AmalgamatedWords G₁ G₂ H i₁ i₂) :
    length (mul x y) = length x + length y := by
  induction x using Quot.ind with
  | _ w₁ =>
    induction y using Quot.ind with
    | _ w₂ => exact FreeProductWord.length_concat w₁ w₂

/-- Only the class of the empty word has length zero. -/
theorem length_eq_zero_iff (x : AmalgamatedWords G₁ G₂ H i₁ i₂) :
    length x = 0 ↔ x = one := by
  refine ⟨?_, fun h => h ▸ length_one⟩
  induction x using Quot.ind with
  | _ w =>
    intro h
    cases w with
    | nil => rfl
    | consLeft x rest =>
        exact absurd (show 1 + rest.length = 0 from h) (by omega)
    | consRight y rest =>
        exact absurd (show 1 + rest.length = 0 from h) (by omega)

/-- The empty word is not a letter of `G₁`, not even the identity letter. -/
theorem one_ne_inl (x : G₁) :
    (one : AmalgamatedWords G₁ G₂ H i₁ i₂) ≠ inl x :=
  fun h => absurd (_root_.congrArg length h) (by simp)

/-- The empty word is not a letter of `G₂`, not even the identity letter. -/
theorem one_ne_inr (y : G₂) :
    (one : AmalgamatedWords G₁ G₂ H i₁ i₂) ≠ inr y :=
  fun h => absurd (_root_.congrArg length h) (by simp)

/-- Only the identity has a right inverse. -/
theorem eq_one_of_mul_eq_one {x y : AmalgamatedWords G₁ G₂ H i₁ i₂}
    (h : mul x y = one) : x = one := by
  have hlen := _root_.congrArg length h
  rw [length_mul, length_one] at hlen
  exact (length_eq_zero_iff x).1 (by omega)

/-- `x · inv x` is the identity exactly when `x` is the identity. -/
theorem mul_inv_eq_one_iff [Neg G₁] [Neg G₂] [Neg H]
    (hi₁ : ∀ h : H, -(i₁ h) = i₁ (-h))
    (hi₂ : ∀ h : H, -(i₂ h) = i₂ (-h))
    (x : AmalgamatedWords G₁ G₂ H i₁ i₂) :
    mul x (inv hi₁ hi₂ x) = one ↔ x = one := by
  refine ⟨eq_one_of_mul_eq_one, ?_⟩
  rintro rfl
  rw [inv_one, one_mul']

end AmalgamatedWords

@[deprecated AmalgamatedWords (since := "2026-12-23"), reducible]
alias AmalgamatedFreeProduct := AmalgamatedWords

/-! ## Full Amalgamated Free Product with Group Laws

For the group laws (mul_inv_cancel, inv_mul_cancel) to hold, we need to
quotient by both the amalgamation relation AND the free group reduction relation.
-/

/-- The equivalence relation generated by amalgamation together with the group laws
of the two factors: adjacent letters from one side are combined, and identity
letters are removed. -/
inductive FullAmalgEquiv {G₁ G₂ H : Type u} [Add G₁] [Add G₂] [Zero G₁] [Zero G₂]
    (i₁ : H → G₁) (i₂ : H → G₂) :
    FreeProductWord G₁ G₂ → FreeProductWord G₁ G₂ → Prop where
  | refl (w : FreeProductWord G₁ G₂) : FullAmalgEquiv i₁ i₂ w w
  | amalg {w₁ w₂ : FreeProductWord G₁ G₂} :
      AmalgRelation i₁ i₂ w₁ w₂ → FullAmalgEquiv i₁ i₂ w₁ w₂
  | freeGroup {w₁ w₂ : FreeProductWord G₁ G₂} :
      FreeProductWord.FreeGroupStep w₁ w₂ → FullAmalgEquiv i₁ i₂ w₁ w₂
  | symm {w₁ w₂ : FreeProductWord G₁ G₂} :
      FullAmalgEquiv i₁ i₂ w₁ w₂ → FullAmalgEquiv i₁ i₂ w₂ w₁
  | trans {w₁ w₂ w₃ : FreeProductWord G₁ G₂} :
      FullAmalgEquiv i₁ i₂ w₁ w₂ → FullAmalgEquiv i₁ i₂ w₂ w₃ → FullAmalgEquiv i₁ i₂ w₁ w₃

namespace FullAmalgEquiv

variable {G₁ G₂ H : Type u} [Add G₁] [Add G₂] [Zero G₁] [Zero G₂]
variable {i₁ : H → G₁} {i₂ : H → G₂}

/-- AmalgEquiv implies FullAmalgEquiv. -/
theorem of_amalgEquiv {w₁ w₂ : FreeProductWord G₁ G₂} (h : AmalgEquiv i₁ i₂ w₁ w₂) :
    FullAmalgEquiv i₁ i₂ w₁ w₂ := by
  induction h with
  | refl _ => exact FullAmalgEquiv.refl _
  | step hr => exact FullAmalgEquiv.amalg hr
  | symm _ ih => exact FullAmalgEquiv.symm ih
  | trans _ _ ih1 ih2 => exact FullAmalgEquiv.trans ih1 ih2

/-- FreeGroupEq implies FullAmalgEquiv. -/
theorem of_freeGroupEq {w₁ w₂ : FreeProductWord G₁ G₂}
    (h : FreeProductWord.FreeGroupEq w₁ w₂) :
    FullAmalgEquiv i₁ i₂ w₁ w₂ := by
  induction h with
  | refl _ => exact FullAmalgEquiv.refl _
  | step hs => exact FullAmalgEquiv.freeGroup hs
  | symm _ ih => exact FullAmalgEquiv.symm ih
  | trans _ _ ih1 ih2 => exact FullAmalgEquiv.trans ih1 ih2

end FullAmalgEquiv

/-- The amalgamated free product of groups `G₁ *_H G₂`, for groups written
additively and homomorphisms `i₁`, `i₂`: words up to amalgamation and the group
laws of the two factors.

The definition makes sense for any addition and zero.  Under the group laws it is a
group (`mul_assoc'`, `one_mul'`, `mul_one'`, `mul_inv_cancel`, `inv_mul_cancel`), and
`lift`, `lift_mul` and `lift_unique` give its universal property. -/
noncomputable def FullAmalgamatedFreeProduct (G₁ G₂ H : Type u) [Add G₁] [Add G₂] [Zero G₁] [Zero G₂]
    (i₁ : H → G₁) (i₂ : H → G₂) : Type u :=
  Quot (FullAmalgEquiv i₁ i₂)

namespace FullAmalgamatedFreeProduct

variable {G₁ G₂ H : Type u} [Add G₁] [Add G₂] [Zero G₁] [Zero G₂]
variable {i₁ : H → G₁} {i₂ : H → G₂}

/-- Embed a word into the full amalgamated free product. -/
noncomputable def ofWord (w : FreeProductWord G₁ G₂) : FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂ :=
  Quot.mk _ w

/-- Identity element (empty word). -/
noncomputable def one : FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂ := ofWord .nil

/-- Concatenation respects the full equivalence relation on the left. -/
theorem concat_respects_left (w₂ : FreeProductWord G₁ G₂) {w₁ w₁' : FreeProductWord G₁ G₂}
    (h : FullAmalgEquiv i₁ i₂ w₁ w₁') :
    FullAmalgEquiv i₁ i₂ (FreeProductWord.concat w₁ w₂) (FreeProductWord.concat w₁' w₂) := by
  induction h with
  | refl _ => exact FullAmalgEquiv.refl _
  | amalg hr =>
      cases hr with
      | amalgLeftToRight hh pre suf =>
          apply FullAmalgEquiv.amalg
          simp only [FreeProductWord.concat_assoc]
          exact AmalgRelation.amalgLeftToRight hh pre (FreeProductWord.concat suf w₂)
      | amalgRightToLeft hh pre suf =>
          apply FullAmalgEquiv.amalg
          simp only [FreeProductWord.concat_assoc]
          exact AmalgRelation.amalgRightToLeft hh pre (FreeProductWord.concat suf w₂)
  | freeGroup hs =>
      exact FullAmalgEquiv.of_freeGroupEq (FreeProductWord.freeGroupStep_concat_left w₂ hs)
  | symm _ ih => exact FullAmalgEquiv.symm ih
  | trans _ _ ih1 ih2 => exact FullAmalgEquiv.trans ih1 ih2

/-- Concatenation respects the full equivalence relation on the right. -/
theorem concat_respects_right (w₁ : FreeProductWord G₁ G₂) {w₂ w₂' : FreeProductWord G₁ G₂}
    (h : FullAmalgEquiv i₁ i₂ w₂ w₂') :
    FullAmalgEquiv i₁ i₂ (FreeProductWord.concat w₁ w₂) (FreeProductWord.concat w₁ w₂') := by
  induction h with
  | refl _ => exact FullAmalgEquiv.refl _
  | amalg hr =>
      cases hr with
      | amalgLeftToRight hh pre suf =>
          apply FullAmalgEquiv.amalg
          -- Goal: concat w₁ (concat pre (concat (singleLeft ..) suf)) ≈
          --       concat w₁ (concat pre (concat (singleRight ..) suf))
          -- Use associativity: concat w₁ (concat pre x) = concat (concat w₁ pre) x
          rw [← FreeProductWord.concat_assoc w₁ pre, ← FreeProductWord.concat_assoc w₁ pre]
          exact AmalgRelation.amalgLeftToRight hh (FreeProductWord.concat w₁ pre) suf
      | amalgRightToLeft hh pre suf =>
          apply FullAmalgEquiv.amalg
          rw [← FreeProductWord.concat_assoc w₁ pre, ← FreeProductWord.concat_assoc w₁ pre]
          exact AmalgRelation.amalgRightToLeft hh (FreeProductWord.concat w₁ pre) suf
  | freeGroup hs =>
      -- Use the existing concat_freeGroupEq_right lemma
      exact FullAmalgEquiv.of_freeGroupEq (FreeProductWord.concat_freeGroupEq_right w₁ (FreeProductWord.FreeGroupEq.step hs))
  | symm _ ih => exact FullAmalgEquiv.symm ih
  | trans _ _ ih1 ih2 => exact FullAmalgEquiv.trans ih1 ih2

/-- Multiplication helper: multiply a word on the right. -/
noncomputable def mulWordRight (w₂ : FreeProductWord G₁ G₂) :
    FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂ → FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂ :=
  Quot.lift
    (fun w₁ => ofWord (FreeProductWord.concat w₁ w₂))
    (fun _ _ h => Quot.sound (concat_respects_left w₂ h))

/-- Multiplication in the full amalgamated free product. -/
noncomputable def mul (x y : FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂) :
    FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂ :=
  Quot.lift
    (fun w₂ => mulWordRight w₂ x)
    (fun w₂ w₂' h => by
      induction x using Quot.ind with
      | _ w₁ =>
        unfold mulWordRight
        apply Quot.sound
        exact concat_respects_right w₁ h)
    y

noncomputable instance : Mul (FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂) := ⟨mul⟩
noncomputable instance : One (FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂) := ⟨one⟩

@[simp] theorem one_mul' (x : FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂) : mul one x = x := by
  induction x using Quot.ind with
  | _ w => rfl

@[simp] theorem mul_one' (x : FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂) : mul x one = x := by
  induction x using Quot.ind with
  | _ w =>
    simp only [mul, one, ofWord, mulWordRight, FreeProductWord.concat_nil_right]
    rfl

theorem mul_assoc' (x y z : FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂) :
    mul (mul x y) z = mul x (mul y z) := by
  induction x using Quot.ind with
  | _ w₁ =>
    induction y using Quot.ind with
    | _ w₂ =>
      induction z using Quot.ind with
      | _ w₃ =>
        simp only [mul, ofWord, mulWordRight, FreeProductWord.concat_assoc]
        rfl

/-- Inverse operation on the full amalgamated free product.
Requires group laws for negation:
- Negation commutes with i₁, i₂
- Negation anti-distributes over addition: -(x + y) = (-y) + (-x)
- Negation of zero is zero -/
noncomputable def inv [Neg G₁] [Neg G₂] [Neg H]
    (hi₁ : ∀ h : H, -(i₁ h) = i₁ (-h))
    (hi₂ : ∀ h : H, -(i₂ h) = i₂ (-h))
    (hnegG₁ : ∀ x y : G₁, -(x + y) = (-y) + (-x))
    (hnegG₂ : ∀ x y : G₂, -(x + y) = (-y) + (-x))
    (hnegZeroG₁ : -(0 : G₁) = 0)
    (hnegZeroG₂ : -(0 : G₂) = 0)
    (x : FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂) :
    FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂ :=
  Quot.lift
    (fun w => ofWord (FreeProductWord.inverse w))
    (fun w₁ w₂ h => by
      apply Quot.sound
      induction h with
      | refl _ => exact FullAmalgEquiv.refl _
      | amalg hr =>
          exact FullAmalgEquiv.of_amalgEquiv
            (AmalgamatedWords.inverse_respects_amalg hi₁ hi₂ (AmalgEquiv.step hr))
      | freeGroup hs =>
          exact FullAmalgEquiv.of_freeGroupEq (FreeProductWord.inverse_freeGroupStep hnegG₁ hnegG₂ hnegZeroG₁ hnegZeroG₂ hs)
      | symm _ ih => exact FullAmalgEquiv.symm ih
      | trans _ _ ih1 ih2 => exact FullAmalgEquiv.trans ih1 ih2)
    x

/-! ### Group Laws -/

/-- `x * inv x = one`: `inv` is a right inverse. -/
theorem mul_inv_cancel [Neg G₁] [Neg G₂] [Neg H]
    (hi₁ : ∀ h : H, -(i₁ h) = i₁ (-h))
    (hi₂ : ∀ h : H, -(i₂ h) = i₂ (-h))
    (hnegG₁ : ∀ x y : G₁, -(x + y) = (-y) + (-x))
    (hnegG₂ : ∀ x y : G₂, -(x + y) = (-y) + (-x))
    (hnegZeroG₁ : -(0 : G₁) = 0)
    (hnegZeroG₂ : -(0 : G₂) = 0)
    (haddG₁ : ∀ x : G₁, x + (-x) = 0)
    (haddG₂ : ∀ y : G₂, y + (-y) = 0)
    (x : FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂) :
    mul x (inv hi₁ hi₂ hnegG₁ hnegG₂ hnegZeroG₁ hnegZeroG₂ x) = one := by
  induction x using Quot.ind with
  | _ w =>
    simp only [mul, inv, one, ofWord, mulWordRight]
    apply Quot.sound
    exact FullAmalgEquiv.of_freeGroupEq (FreeProductWord.concat_inverse_nil haddG₁ haddG₂ w)

/-- `inv x * x = one`: `inv` is a left inverse. -/
theorem inv_mul_cancel [Neg G₁] [Neg G₂] [Neg H]
    (hi₁ : ∀ h : H, -(i₁ h) = i₁ (-h))
    (hi₂ : ∀ h : H, -(i₂ h) = i₂ (-h))
    (hnegG₁ : ∀ x y : G₁, -(x + y) = (-y) + (-x))
    (hnegG₂ : ∀ x y : G₂, -(x + y) = (-y) + (-x))
    (hnegZeroG₁ : -(0 : G₁) = 0)
    (hnegZeroG₂ : -(0 : G₂) = 0)
    (haddG₁ : ∀ x : G₁, (-x) + x = 0)
    (haddG₂ : ∀ y : G₂, (-y) + y = 0)
    (x : FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂) :
    mul (inv hi₁ hi₂ hnegG₁ hnegG₂ hnegZeroG₁ hnegZeroG₂ x) x = one := by
  induction x using Quot.ind with
  | _ w =>
    simp only [mul, inv, one, ofWord, mulWordRight]
    apply Quot.sound
    exact FullAmalgEquiv.of_freeGroupEq (FreeProductWord.inverse_concat_nil haddG₁ haddG₂ w)

end FullAmalgamatedFreeProduct

/-! ## Universal Property of Free Products

The free product G₁ * G₂ satisfies a universal property: for any group H with
homomorphisms φ₁ : G₁ → H and φ₂ : G₂ → H, there exists a unique homomorphism
φ : G₁ * G₂ → H such that φ ∘ inl = φ₁ and φ ∘ inr = φ₂.

`wordLift` evaluates a word in H, and the theorems below show that the value
depends only on the class of the word.  The universal property itself, with
amalgamation, is proved in the section after this one.
-/

namespace FreeProductUniversal

variable {G₁ G₂ H : Type u}

/-- Lift a pair of functions to a function on free product words.
This is the "word extension" that applies φ₁ to left letters and φ₂ to right letters,
then combines the results using the group operation in H. -/
noncomputable def wordLift [One H] [Mul H] (φ₁ : G₁ → H) (φ₂ : G₂ → H) :
    FreeProductWord G₁ G₂ → H
  | .nil => 1
  | .consLeft x rest => φ₁ x * wordLift φ₁ φ₂ rest
  | .consRight y rest => φ₂ y * wordLift φ₁ φ₂ rest

/-- wordLift on nil gives the identity. -/
@[simp] theorem wordLift_nil [One H] [Mul H] (φ₁ : G₁ → H) (φ₂ : G₂ → H) :
    wordLift φ₁ φ₂ .nil = 1 := rfl

/-- wordLift on consLeft. -/
@[simp] theorem wordLift_consLeft [One H] [Mul H] (φ₁ : G₁ → H) (φ₂ : G₂ → H)
    (x : G₁) (rest : FreeProductWord G₁ G₂) :
    wordLift φ₁ φ₂ (.consLeft x rest) = φ₁ x * wordLift φ₁ φ₂ rest := rfl

/-- wordLift on consRight. -/
@[simp] theorem wordLift_consRight [One H] [Mul H] (φ₁ : G₁ → H) (φ₂ : G₂ → H)
    (y : G₂) (rest : FreeProductWord G₁ G₂) :
    wordLift φ₁ φ₂ (.consRight y rest) = φ₂ y * wordLift φ₁ φ₂ rest := rfl

/-- wordLift respects concatenation when H has One and associative Mul with left identity. -/
theorem wordLift_concat [One H] [Mul H]
    (hone_mul : ∀ x : H, 1 * x = x)
    (hmul_assoc : ∀ x y z : H, (x * y) * z = x * (y * z))
    (φ₁ : G₁ → H) (φ₂ : G₂ → H)
    (w₁ w₂ : FreeProductWord G₁ G₂) :
    wordLift φ₁ φ₂ (FreeProductWord.concat w₁ w₂) =
    wordLift φ₁ φ₂ w₁ * wordLift φ₁ φ₂ w₂ := by
  induction w₁ with
  | nil =>
      simp only [FreeProductWord.concat, wordLift_nil]
      exact (hone_mul _).symm
  | consLeft x rest ih =>
      simp only [FreeProductWord.concat, wordLift_consLeft, ih]
      exact (hmul_assoc _ _ _).symm
  | consRight y rest ih =>
      simp only [FreeProductWord.concat, wordLift_consRight, ih]
      exact (hmul_assoc _ _ _).symm

/-- wordLift sends singleLeft to φ₁. -/
@[simp] theorem wordLift_singleLeft [One H] [Mul H]
    (hmul_one : ∀ x : H, x * 1 = x)
    (φ₁ : G₁ → H) (φ₂ : G₂ → H) (x : G₁) :
    wordLift φ₁ φ₂ (FreeProductWord.singleLeft x) = φ₁ x := by
  simp only [FreeProductWord.singleLeft, wordLift_consLeft, wordLift_nil]
  exact hmul_one _

/-- wordLift sends singleRight to φ₂. -/
@[simp] theorem wordLift_singleRight [One H] [Mul H]
    (hmul_one : ∀ x : H, x * 1 = x)
    (φ₁ : G₁ → H) (φ₂ : G₂ → H) (y : G₂) :
    wordLift φ₁ φ₂ (FreeProductWord.singleRight y) = φ₂ y := by
  simp only [FreeProductWord.singleRight, wordLift_consRight, wordLift_nil]
  exact hmul_one _

/-- wordLift respects FreeGroupStep when φ₁, φ₂ preserve additive structure.
This requires that φ₁(x + y) = φ₁(x) * φ₁(y) and φ₁(0) = 1, etc. -/
theorem wordLift_respects_freeGroupStep [Add G₁] [Add G₂] [Zero G₁] [Zero G₂]
    [One H] [Mul H]
    (hone_mul : ∀ x : H, 1 * x = x)
    (hmul_assoc : ∀ x y z : H, (x * y) * z = x * (y * z))
    (φ₁ : G₁ → H) (φ₂ : G₂ → H)
    (hφ₁_add : ∀ x y, φ₁ (x + y) = φ₁ x * φ₁ y)
    (hφ₂_add : ∀ x y, φ₂ (x + y) = φ₂ x * φ₂ y)
    (hφ₁_zero : φ₁ 0 = 1)
    (hφ₂_zero : φ₂ 0 = 1)
    {w₁ w₂ : FreeProductWord G₁ G₂}
    (h : FreeProductWord.FreeGroupStep w₁ w₂) :
    wordLift φ₁ φ₂ w₁ = wordLift φ₁ φ₂ w₂ := by
  induction h with
  | combineLeft x y rest =>
      simp only [wordLift_consLeft, hφ₁_add]
      exact (hmul_assoc _ _ _).symm
  | combineRight x y rest =>
      simp only [wordLift_consRight, hφ₂_add]
      exact (hmul_assoc _ _ _).symm
  | removeLeftZero rest =>
      simp only [wordLift_consLeft, hφ₁_zero]
      exact hone_mul _
  | removeRightZero rest =>
      simp only [wordLift_consRight, hφ₂_zero]
      exact hone_mul _
  | congrLeft x _ ih =>
      simp only [wordLift_consLeft, ih]
  | congrRight y _ ih =>
      simp only [wordLift_consRight, ih]

/-- wordLift respects FreeGroupEq when φ₁, φ₂ preserve additive structure. -/
theorem wordLift_respects_freeGroupEq [Add G₁] [Add G₂] [Zero G₁] [Zero G₂]
    [One H] [Mul H]
    (hone_mul : ∀ x : H, 1 * x = x)
    (hmul_assoc : ∀ x y z : H, (x * y) * z = x * (y * z))
    (φ₁ : G₁ → H) (φ₂ : G₂ → H)
    (hφ₁_add : ∀ x y, φ₁ (x + y) = φ₁ x * φ₁ y)
    (hφ₂_add : ∀ x y, φ₂ (x + y) = φ₂ x * φ₂ y)
    (hφ₁_zero : φ₁ 0 = 1)
    (hφ₂_zero : φ₂ 0 = 1)
    {w₁ w₂ : FreeProductWord G₁ G₂}
    (h : FreeProductWord.FreeGroupEq w₁ w₂) :
    wordLift φ₁ φ₂ w₁ = wordLift φ₁ φ₂ w₂ := by
  induction h with
  | refl _ => rfl
  | step hs =>
      exact wordLift_respects_freeGroupStep hone_mul hmul_assoc φ₁ φ₂
        hφ₁_add hφ₂_add hφ₁_zero hφ₂_zero hs
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end FreeProductUniversal

/-! ## Universal Property of the Full Amalgamated Free Product

Two homomorphisms that agree on `H` extend uniquely to the full amalgamated free
product.  The target may be any monoid in the same universe; for a group this is the
universal property of the pushout of groups (Serre, *Trees*, I.1).
-/

namespace FullAmalgamatedFreeProduct

variable {G₁ G₂ H : Type u} [Add G₁] [Add G₂] [Zero G₁] [Zero G₂]

/-- A pair of homomorphisms from additively written factors to a multiplicatively
written target, agreeing on the amalgamated part. -/
structure CompatibleHoms (i₁ : H → G₁) (i₂ : H → G₂) (K : Type u) [One K] [Mul K] where
  left : G₁ → K
  right : G₂ → K
  left_add : ∀ x y, left (x + y) = left x * left y
  right_add : ∀ x y, right (x + y) = right x * right y
  left_zero : left 0 = 1
  right_zero : right 0 = 1
  compat : ∀ h, left (i₁ h) = right (i₂ h)

variable {i₁ : H → G₁} {i₂ : H → G₂}

/-- The canonical map from `G₁`.  It need not be injective: amalgamating along maps that
aren't injective can identify elements of `G₁`. -/
noncomputable def inl (x : G₁) : FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂ :=
  ofWord (FreeProductWord.singleLeft x)

/-- The canonical map from `G₂`.  Like `inl`, it need not be injective. -/
noncomputable def inr (y : G₂) : FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂ :=
  ofWord (FreeProductWord.singleRight y)

/-- `inl` preserves addition.  This fails for `AmalgamatedWords`. -/
theorem inl_add (x y : G₁) :
    (inl (x + y) : FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂) = mul (inl x) (inl y) :=
  (Quot.sound (FullAmalgEquiv.freeGroup (.combineLeft x y .nil))).symm

/-- `inr` preserves addition. -/
theorem inr_add (x y : G₂) :
    (inr (x + y) : FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂) = mul (inr x) (inr y) :=
  (Quot.sound (FullAmalgEquiv.freeGroup (.combineRight x y .nil))).symm

/-- The identity letter of `G₁` is the identity.  Compare
`AmalgamatedWords.one_ne_inl`. -/
theorem inl_zero : (inl 0 : FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂) = one :=
  Quot.sound (FullAmalgEquiv.freeGroup (.removeLeftZero .nil))

/-- The identity letter of `G₂` is the identity. -/
theorem inr_zero : (inr 0 : FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂) = one :=
  Quot.sound (FullAmalgEquiv.freeGroup (.removeRightZero .nil))

/-- The two images of an element of `H` agree. -/
theorem amalgamate (h : H) :
    (inl (i₁ h) : FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂) = inr (i₂ h) :=
  Quot.sound (FullAmalgEquiv.amalg (.amalgLeftToRight h .nil .nil))

section Lift

variable {K : Type u} [One K] [Mul K]
variable (hone_mul : ∀ x : K, 1 * x = x)
variable (hmul_assoc : ∀ x y z : K, (x * y) * z = x * (y * z))
variable (φ : CompatibleHoms i₁ i₂ K)

include hone_mul hmul_assoc in
/-- Evaluation of words respects amalgamation and the group laws. -/
theorem wordLift_respects_fullAmalgEquiv {w₁ w₂ : FreeProductWord G₁ G₂}
    (h : FullAmalgEquiv i₁ i₂ w₁ w₂) :
    FreeProductUniversal.wordLift φ.left φ.right w₁ =
      FreeProductUniversal.wordLift φ.left φ.right w₂ := by
  induction h with
  | refl _ => rfl
  | amalg h =>
      cases h <;>
        simp only [FreeProductUniversal.wordLift_concat hone_mul hmul_assoc,
          FreeProductWord.singleLeft, FreeProductWord.singleRight,
          FreeProductUniversal.wordLift_consLeft,
          FreeProductUniversal.wordLift_consRight, φ.compat]
  | freeGroup h =>
      exact FreeProductUniversal.wordLift_respects_freeGroupStep hone_mul hmul_assoc
        φ.left φ.right φ.left_add φ.right_add φ.left_zero φ.right_zero h
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The homomorphism induced by two compatible homomorphisms. -/
noncomputable def lift : FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂ → K :=
  Quot.lift (FreeProductUniversal.wordLift φ.left φ.right)
    (fun _ _ h => wordLift_respects_fullAmalgEquiv hone_mul hmul_assoc φ h)

@[simp] theorem lift_one : lift hone_mul hmul_assoc φ one = 1 := rfl

/-- The induced map preserves multiplication. -/
theorem lift_mul (x y : FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂) :
    lift hone_mul hmul_assoc φ (mul x y) =
      lift hone_mul hmul_assoc φ x * lift hone_mul hmul_assoc φ y := by
  induction x using Quot.ind with
  | _ w₁ =>
    induction y using Quot.ind with
    | _ w₂ =>
      exact FreeProductUniversal.wordLift_concat hone_mul hmul_assoc φ.left φ.right w₁ w₂

/-- The induced map extends the given map on `G₁`. -/
theorem lift_inl (hmul_one : ∀ x : K, x * 1 = x) (x : G₁) :
    lift hone_mul hmul_assoc φ (inl x) = φ.left x :=
  FreeProductUniversal.wordLift_singleLeft hmul_one φ.left φ.right x

/-- The induced map extends the given map on `G₂`. -/
theorem lift_inr (hmul_one : ∀ x : K, x * 1 = x) (y : G₂) :
    lift hone_mul hmul_assoc φ (inr y) = φ.right y :=
  FreeProductUniversal.wordLift_singleRight hmul_one φ.left φ.right y

/-- The induced map is the only homomorphism that extends the two given ones. -/
theorem lift_unique (ψ : FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂ → K)
    (ψ_one : ψ one = 1) (ψ_mul : ∀ x y, ψ (mul x y) = ψ x * ψ y)
    (ψ_inl : ∀ x, ψ (inl x) = φ.left x) (ψ_inr : ∀ y, ψ (inr y) = φ.right y) :
    ψ = lift hone_mul hmul_assoc φ := by
  funext x
  induction x using Quot.ind with
  | _ w =>
    induction w with
    | nil => exact ψ_one
    | consLeft x rest ih =>
        refine (ψ_mul (inl x) (ofWord rest)).trans ?_
        rw [ψ_inl]
        exact _root_.congrArg (φ.left x * ·) ih
    | consRight y rest ih =>
        refine (ψ_mul (inr y) (ofWord rest)).trans ?_
        rw [ψ_inr]
        exact _root_.congrArg (φ.right y * ·) ih

end Lift

end FullAmalgamatedFreeProduct

/-- The quotient map that adds the group laws.  It is onto, and it is not injective,
since it sends the letter `0` to the identity (`toFull_not_injective`). -/
noncomputable def AmalgamatedWords.toFull {G₁ G₂ H : Type u}
    [Add G₁] [Add G₂] [Zero G₁] [Zero G₂] {i₁ : H → G₁} {i₂ : H → G₂} :
    AmalgamatedWords G₁ G₂ H i₁ i₂ → FullAmalgamatedFreeProduct G₁ G₂ H i₁ i₂ :=
  Quot.lift FullAmalgamatedFreeProduct.ofWord
    (fun _ _ h => Quot.sound (FullAmalgEquiv.of_amalgEquiv h))

theorem AmalgamatedWords.toFull_surjective {G₁ G₂ H : Type u}
    [Add G₁] [Add G₂] [Zero G₁] [Zero G₂] {i₁ : H → G₁} {i₂ : H → G₂} :
    Function.Surjective (toFull (i₁ := i₁) (i₂ := i₂)) := by
  intro x
  induction x using Quot.ind with
  | _ w => exact ⟨ofWord w, rfl⟩

/-- The group laws identify more than amalgamation does. -/
theorem AmalgamatedWords.toFull_not_injective {G₁ G₂ H : Type u}
    [Add G₁] [Add G₂] [Zero G₁] [Zero G₂] {i₁ : H → G₁} {i₂ : H → G₂} :
    ¬ Function.Injective (toFull (i₁ := i₁) (i₂ := i₂)) :=
  fun h => one_ne_inl (0 : G₁)
    (h (FullAmalgamatedFreeProduct.inl_zero (i₁ := i₁) (i₂ := i₂)).symm)

/-! ## Words in Generators and their Inverses, and Free Groups

`GeneratorWord α` consists of words in the letters `a` and `a⁻¹` for `a : α`, with no
cancellation.  Its quotient by cancellation is the free group on `α`, `FreeGroupOn α`,
with the universal property `FreeGroupOn.lift` and `FreeGroupOn.lift_unique`.  The
free group on one generator is `ℤ` (`OneGeneratorWord.freeGroupOnUnitEquivInt`).
-/

/-- Words in generators and their inverses: a left letter `a` stands for `a`, a right
letter `a` for `a⁻¹`.  This is an alias for `FreeProductWord α α`.

Words are not reduced, so this is not the free group on `α`: the word `a a⁻¹` is not
the empty word (`GeneratorWord.genTimesGenInv_ne_nil`).  The free group is the quotient
`FreeGroupOn α`. -/
noncomputable def GeneratorWord (α : Type u) : Type u := FreeProductWord α α

namespace GeneratorWord

variable {α : Type u}

/-- Empty word (identity element). -/
noncomputable def nil : GeneratorWord α := FreeProductWord.nil

/-- A positive generator (g⁺). -/
noncomputable def gen (a : α) : GeneratorWord α := FreeProductWord.singleLeft a

/-- An inverse generator (g⁻¹). -/
noncomputable def genInv (a : α) : GeneratorWord α := FreeProductWord.singleRight a

/-- Concatenation of words, without cancellation. -/
noncomputable def mul (w₁ w₂ : GeneratorWord α) : GeneratorWord α :=
  FreeProductWord.concat w₁ w₂

/-- Length of a word. -/
noncomputable def length : GeneratorWord α → Nat := FreeProductWord.length

/-- The word for a⁺ ⋅ a⁻¹. -/
noncomputable def genTimesGenInv (a : α) : GeneratorWord α :=
  mul (gen a) (genInv a)

/-- The word for a⁻¹ ⋅ a⁺. -/
noncomputable def genInvTimesGen (a : α) : GeneratorWord α :=
  mul (genInv a) (gen a)

noncomputable instance : One (GeneratorWord α) := ⟨nil⟩
noncomputable instance : Mul (GeneratorWord α) := ⟨mul⟩

@[simp] theorem one_def : (1 : GeneratorWord α) = nil := rfl
@[simp] theorem mul_def (w₁ w₂ : GeneratorWord α) : w₁ * w₂ = mul w₁ w₂ := rfl

@[simp] theorem one_mul (w : GeneratorWord α) : 1 * w = w := rfl

@[simp] theorem mul_one (w : GeneratorWord α) : w * 1 = w :=
  FreeProductWord.concat_nil_right w

theorem mul_assoc (w₁ w₂ w₃ : GeneratorWord α) : (w₁ * w₂) * w₃ = w₁ * (w₂ * w₃) :=
  FreeProductWord.concat_assoc w₁ w₂ w₃

/-- Words in one generator and its inverse.

This is not the free group on one generator, since `a a⁻¹` is not the empty word.  The
free group on one generator is `FreeGroupOn Unit`, which is equivalent to `ℤ`
(`OneGeneratorWord.freeGroupOnUnitEquivInt`). -/
abbrev OneGeneratorWord := GeneratorWord Unit

/-- Words in two generators and their inverses.

This is not the free group on two generators, which is `FreeGroupOn Bool`. -/
abbrev TwoGeneratorWord := GeneratorWord Bool

@[deprecated OneGeneratorWord (since := "2026-12-23"), reducible]
alias FreeGroupOne := OneGeneratorWord
@[deprecated TwoGeneratorWord (since := "2026-12-23"), reducible]
alias FreeGroupTwo := TwoGeneratorWord

/-- The word `a`. -/
noncomputable def genA : TwoGeneratorWord := gen false

/-- The word `b`. -/
noncomputable def genB : TwoGeneratorWord := gen true

/-- The word `a⁻¹`. -/
noncomputable def genAInv : TwoGeneratorWord := genInv false

/-- The word `b⁻¹`. -/
noncomputable def genBInv : TwoGeneratorWord := genInv true

/-- The word `a b a⁻¹ b⁻¹`. -/
noncomputable def commutator : TwoGeneratorWord :=
  genA * genB * genAInv * genBInv

/-- The commutator has length 4. -/
theorem commutator_length : commutator.length = 4 := rfl

/-- The word `a a⁻¹` is not the empty word. -/
theorem genTimesGenInv_ne_nil (a : α) : genTimesGenInv a ≠ nil := by
  intro h
  exact absurd (_root_.congrArg FreeProductWord.length h)
    (show ¬ (2 = 0) by decide)

/-! ### Cancellation -/

/-- One cancellation of `a a⁻¹` or `a⁻¹ a` at some place in a word. -/
inductive Cancel : GeneratorWord α → GeneratorWord α → Prop where
  | genGenInv (a : α) (rest : GeneratorWord α) :
      Cancel (.consLeft a (.consRight a rest)) rest
  | genInvGen (a : α) (rest : GeneratorWord α) :
      Cancel (.consRight a (.consLeft a rest)) rest
  | consLeft (a : α) {w w' : GeneratorWord α} :
      Cancel w w' → Cancel (.consLeft a w) (.consLeft a w')
  | consRight (a : α) {w w' : GeneratorWord α} :
      Cancel w w' → Cancel (.consRight a w) (.consRight a w')

/-- A word is freely reduced if nothing cancels in it.  This is different from
`FreeProductWord.isReduced`, which accepts `a a⁻¹` and rejects `a a`. -/
def IsFreelyReduced (w : GeneratorWord α) : Prop := ∀ w', ¬ Cancel w w'

/-- The word with sides exchanged and order reversed, which represents the inverse. -/
noncomputable def formalInv : GeneratorWord α → GeneratorWord α
  | .nil => .nil
  | .consLeft a rest => mul (formalInv rest) (genInv a)
  | .consRight a rest => mul (formalInv rest) (gen a)

end GeneratorWord

/-- The free group on `α`: words in generators and their inverses, up to
cancellation. -/
def FreeGroupOn (α : Type u) : Type u := Quot (GeneratorWord.Cancel (α := α))

namespace FreeGroupOn

open GeneratorWord

variable {α : Type u}

/-- The class of a word. -/
def ofWord (w : GeneratorWord α) : FreeGroupOn α := Quot.mk _ w

/-- The class of a generator. -/
noncomputable def of (a : α) : FreeGroupOn α := ofWord (gen a)

/-- The class of the empty word. -/
noncomputable def one : FreeGroupOn α := ofWord nil

private theorem cancel_mul_right {w w' : GeneratorWord α} (h : Cancel w w')
    (v : GeneratorWord α) : Cancel (GeneratorWord.mul w v) (GeneratorWord.mul w' v) := by
  induction h with
  | genGenInv a rest => exact .genGenInv a (GeneratorWord.mul rest v)
  | genInvGen a rest => exact .genInvGen a (GeneratorWord.mul rest v)
  | consLeft a _ ih => exact .consLeft a ih
  | consRight a _ ih => exact .consRight a ih

private theorem cancel_mul_left (v : GeneratorWord α) {w w' : GeneratorWord α}
    (h : Cancel w w') : Cancel (GeneratorWord.mul v w) (GeneratorWord.mul v w') := by
  induction v with
  | nil => exact h
  | consLeft a _ ih => exact .consLeft a ih
  | consRight a _ ih => exact .consRight a ih

/-- Multiplication is concatenation of representatives. -/
noncomputable def mul (x y : FreeGroupOn α) : FreeGroupOn α :=
  Quot.lift
    (fun w => Quot.lift (fun v => ofWord (GeneratorWord.mul w v))
      (fun _ _ h => Quot.sound (cancel_mul_left w h)) y)
    (fun w w' h => by
      induction y using Quot.ind with
      | _ v => exact Quot.sound (cancel_mul_right h v)) x

theorem one_mul (x : FreeGroupOn α) : mul one x = x := by
  induction x using Quot.ind with
  | _ w => rfl

theorem mul_one (x : FreeGroupOn α) : mul x one = x := by
  induction x using Quot.ind with
  | _ w => exact _root_.congrArg ofWord (GeneratorWord.mul_one w)

theorem mul_assoc (x y z : FreeGroupOn α) : mul (mul x y) z = mul x (mul y z) := by
  induction x using Quot.ind with
  | _ w₁ =>
    induction y using Quot.ind with
    | _ w₂ =>
      induction z using Quot.ind with
      | _ w₃ => exact _root_.congrArg ofWord (GeneratorWord.mul_assoc w₁ w₂ w₃)

private theorem formalInv_mul_self (w : GeneratorWord α) :
    mul (ofWord (formalInv w)) (ofWord w) = one := by
  induction w with
  | nil => rfl
  | consLeft a rest ih =>
      refine Eq.trans ?_ ih
      show mul (mul (ofWord (formalInv rest)) (ofWord (genInv a)))
        (ofWord (.consLeft a rest)) = _
      rw [mul_assoc]
      exact _root_.congrArg (mul (ofWord (formalInv rest)))
        (Quot.sound (Cancel.genInvGen a rest))
  | consRight a rest ih =>
      refine Eq.trans ?_ ih
      show mul (mul (ofWord (formalInv rest)) (ofWord (gen a)))
        (ofWord (.consRight a rest)) = _
      rw [mul_assoc]
      exact _root_.congrArg (mul (ofWord (formalInv rest)))
        (Quot.sound (Cancel.genGenInv a rest))

private theorem self_mul_formalInv (w : GeneratorWord α) :
    mul (ofWord w) (ofWord (formalInv w)) = one := by
  induction w with
  | nil => rfl
  | consLeft a rest ih =>
      show mul (mul (ofWord (gen a)) (ofWord rest))
        (mul (ofWord (formalInv rest)) (ofWord (genInv a))) = one
      rw [mul_assoc, ← mul_assoc (ofWord rest), ih, one_mul]
      exact Quot.sound (Cancel.genGenInv a .nil)
  | consRight a rest ih =>
      show mul (mul (ofWord (genInv a)) (ofWord rest))
        (mul (ofWord (formalInv rest)) (ofWord (gen a))) = one
      rw [mul_assoc, ← mul_assoc (ofWord rest), ih, one_mul]
      exact Quot.sound (Cancel.genInvGen a .nil)

/-- The inverse: reverse a representative and exchange generators with inverses. -/
noncomputable def inv (x : FreeGroupOn α) : FreeGroupOn α :=
  Quot.lift (fun w => ofWord (formalInv w))
    (fun w w' h => by
      -- inverses in a monoid are unique
      have hw : ofWord w = ofWord w' := Quot.sound h
      calc ofWord (formalInv w)
          = mul (ofWord (formalInv w)) (mul (ofWord w') (ofWord (formalInv w'))) := by
            rw [self_mul_formalInv, mul_one]
        _ = mul (mul (ofWord (formalInv w)) (ofWord w)) (ofWord (formalInv w')) := by
            rw [hw, mul_assoc]
        _ = ofWord (formalInv w') := by rw [formalInv_mul_self, one_mul]) x

theorem inv_mul_cancel (x : FreeGroupOn α) : mul (inv x) x = one := by
  induction x using Quot.ind with
  | _ w => exact formalInv_mul_self w

theorem mul_inv_cancel (x : FreeGroupOn α) : mul x (inv x) = one := by
  induction x using Quot.ind with
  | _ w => exact self_mul_formalInv w

section Lift

variable {K : Type u} [One K] [Mul K] [Inv K]
variable (hone_mul : ∀ x : K, 1 * x = x)
variable (hmul_assoc : ∀ x y z : K, (x * y) * z = x * (y * z))
variable (hinv_mul : ∀ x : K, x⁻¹ * x = 1) (hmul_inv : ∀ x : K, x * x⁻¹ = 1)

/-- The homomorphism from the free group to a group `K` with given values on the
generators. -/
noncomputable def lift (φ : α → K) : FreeGroupOn α → K :=
  Quot.lift (FreeProductUniversal.wordLift φ (fun a => (φ a)⁻¹))
    (fun _ _ h => by
      induction h with
      | genGenInv a rest =>
          exact (hmul_assoc _ _ _).symm.trans (by rw [hmul_inv, hone_mul])
      | genInvGen a rest =>
          exact (hmul_assoc _ _ _).symm.trans (by rw [hinv_mul, hone_mul])
      | consLeft a _ ih => exact _root_.congrArg (φ a * ·) ih
      | consRight a _ ih => exact _root_.congrArg ((φ a)⁻¹ * ·) ih)

theorem lift_mul (φ : α → K) (x y : FreeGroupOn α) :
    lift hone_mul hmul_assoc hinv_mul hmul_inv φ (mul x y) =
      lift hone_mul hmul_assoc hinv_mul hmul_inv φ x *
        lift hone_mul hmul_assoc hinv_mul hmul_inv φ y := by
  induction x using Quot.ind with
  | _ w =>
    induction y using Quot.ind with
    | _ v => exact FreeProductUniversal.wordLift_concat hone_mul hmul_assoc _ _ w v

theorem lift_of (hmul_one : ∀ x : K, x * 1 = x) (φ : α → K) (a : α) :
    lift hone_mul hmul_assoc hinv_mul hmul_inv φ (of a) = φ a :=
  hmul_one (φ a)

/-- The induced homomorphism is the only one with the given values on the
generators. -/
theorem lift_unique (hmul_one : ∀ x : K, x * 1 = x) (φ : α → K)
    (ψ : FreeGroupOn α → K) (ψ_one : ψ one = 1)
    (ψ_mul : ∀ x y, ψ (mul x y) = ψ x * ψ y) (ψ_of : ∀ a, ψ (of a) = φ a) :
    ψ = lift hone_mul hmul_assoc hinv_mul hmul_inv φ := by
  have ψ_inv (a : α) : ψ (ofWord (genInv a)) = (φ a)⁻¹ := by
    have h : ψ (ofWord (genInv a)) * φ a = 1 := by
      rw [← ψ_of a, ← ψ_mul, ← ψ_one]
      exact _root_.congrArg ψ (Quot.sound (Cancel.genInvGen a .nil))
    rw [← hmul_one (ψ _), ← hmul_inv (φ a), ← hmul_assoc, h, hone_mul]
  funext x
  induction x using Quot.ind with
  | _ w =>
    induction w with
    | nil => exact ψ_one
    | consLeft a rest ih =>
        refine (ψ_mul (of a) (ofWord rest)).trans ?_
        rw [ψ_of]
        exact _root_.congrArg (φ a * ·) ih
    | consRight a rest ih =>
        refine (ψ_mul (ofWord (genInv a)) (ofWord rest)).trans ?_
        rw [ψ_inv]
        exact _root_.congrArg ((φ a)⁻¹ * ·) ih

end Lift

end FreeGroupOn

/-! ## Winding Numbers of Words in One Generator

A word in one generator and its inverse has a winding number: +1 for each occurrence
of the generator and -1 for each occurrence of its inverse.  The winding number
determines the word up to cancellation (`OneGeneratorWord.toInt_eq_iff`), and it
determines a freely reduced word (`OneGeneratorWord.eq_of_toInt_eq`), but not an arbitrary
word (`OneGeneratorWord.toInt_not_injective`).  Hence the free group on one generator is
`ℤ`.
-/

namespace OneGeneratorWord

/-- The winding number of a word in one generator and its inverse. -/
noncomputable def toInt : GeneratorWord.OneGeneratorWord → Int
  | .nil => 0
  | .consLeft () rest => 1 + toInt rest
  | .consRight () rest => -1 + toInt rest

/-- The word `aⁿ`. -/
noncomputable def ofNat : Nat → GeneratorWord.OneGeneratorWord
  | 0 => .nil
  | n + 1 => .consLeft () (ofNat n)

/-- The word `(a⁻¹)ⁿ`. -/
noncomputable def ofNegNat : Nat → GeneratorWord.OneGeneratorWord
  | 0 => .nil
  | n + 1 => .consRight () (ofNegNat n)

/-- toInt of the generator is 1. -/
@[simp] theorem toInt_gen : toInt (GeneratorWord.gen ()) = 1 := by
  simp [GeneratorWord.gen, FreeProductWord.singleLeft, toInt]

/-- toInt of the inverse generator is -1. -/
@[simp] theorem toInt_genInv : toInt (GeneratorWord.genInv ()) = -1 := by
  simp [GeneratorWord.genInv, FreeProductWord.singleRight, toInt]

/-- Helper: toInt is additive with respect to FreeProductWord.concat. -/
theorem toInt_concat (w₁ w₂ : GeneratorWord.OneGeneratorWord) :
    toInt (FreeProductWord.concat w₁ w₂) = toInt w₁ + toInt w₂ := by
  induction w₁ with
  | nil => simp [FreeProductWord.concat, toInt]
  | consLeft x rest ih =>
      simp only [FreeProductWord.concat, toInt]
      rw [ih, Int.add_assoc]
  | consRight y rest ih =>
      simp only [FreeProductWord.concat, toInt]
      rw [ih, Int.add_assoc]

/-- toInt is additive with respect to multiplication. -/
theorem toInt_mul (w₁ w₂ : GeneratorWord.OneGeneratorWord) :
    toInt (w₁ * w₂) = toInt w₁ + toInt w₂ :=
  toInt_concat w₁ w₂

/-- toInt of ofNat n is n. -/
theorem toInt_ofNat (n : Nat) : toInt (ofNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [ofNat, toInt]
      rw [ih]
      -- 1 + n = n + 1
      exact Int.add_comm 1 n

/-- toInt of ofNegNat n is -n. -/
theorem toInt_ofNegNat (n : Nat) : toInt (ofNegNat n) = -n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [ofNegNat, toInt]
      rw [ih]
      -- -1 + -n = -(n + 1)
      rw [← Int.neg_add, Int.add_comm]
      rfl

/-- On unreduced words the winding number is not injective: `a a⁻¹` and the empty word
both have winding number zero. -/
theorem toInt_not_injective : ¬ Function.Injective toInt := fun h =>
  GeneratorWord.genTimesGenInv_ne_nil () (h (show toInt _ = toInt GeneratorWord.nil from by decide))

/-- The word `aᵏ`, for an integer `k`. -/
noncomputable def ofInt : Int → GeneratorWord.OneGeneratorWord
  | .ofNat n => ofNat n
  | .negSucc n => ofNegNat (n + 1)

@[simp] theorem toInt_ofInt (k : Int) : toInt (ofInt k) = k := by
  cases k with
  | ofNat n => exact toInt_ofNat n
  | negSucc n => exact toInt_ofNegNat (n + 1)

/-- Cancellation does not change the winding number. -/
theorem toInt_cancel {w w' : GeneratorWord.OneGeneratorWord}
    (h : GeneratorWord.Cancel w w') : toInt w = toInt w' := by
  induction h with
  | genGenInv a rest => simp only [toInt]; omega
  | genInvGen a rest => simp only [toInt]; omega
  | consLeft a _ ih => simp only [toInt, ih]
  | consRight a _ ih => simp only [toInt, ih]

private theorem gen_mul_ofInt (k : Int) :
    FreeGroupOn.mul (FreeGroupOn.of ()) (FreeGroupOn.ofWord (ofInt k)) =
      FreeGroupOn.ofWord (ofInt (1 + k)) := by
  cases k with
  | ofNat n =>
      rw [show (1 : Int) + Int.ofNat n = Int.ofNat (n + 1) from Int.add_comm _ _]
      rfl
  | negSucc n =>
      refine (Quot.sound (GeneratorWord.Cancel.genGenInv () (ofNegNat n))).trans ?_
      cases n with
      | zero => rfl
      | succ n =>
          rw [show (1 : Int) + Int.negSucc (n + 1) = Int.negSucc n by omega]
          rfl

private theorem genInv_mul_ofInt (k : Int) :
    FreeGroupOn.mul (FreeGroupOn.ofWord (GeneratorWord.genInv ()))
        (FreeGroupOn.ofWord (ofInt k)) =
      FreeGroupOn.ofWord (ofInt (-1 + k)) := by
  cases k with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
          refine (Quot.sound (GeneratorWord.Cancel.genInvGen () (ofNat n))).trans ?_
          rw [show (-1 : Int) + Int.ofNat (n + 1) = Int.ofNat n by
            simp only [Int.ofNat_eq_natCast]; omega]
          rfl
  | negSucc n =>
      rw [show (-1 : Int) + Int.negSucc n = Int.negSucc (n + 1) by omega]
      rfl

/-- Every word cancels to the power given by its winding number. -/
theorem ofWord_eq_ofInt (w : GeneratorWord.OneGeneratorWord) :
    FreeGroupOn.ofWord w = FreeGroupOn.ofWord (ofInt (toInt w)) := by
  induction w with
  | nil => rfl
  | consLeft a rest ih =>
      exact (_root_.congrArg (FreeGroupOn.mul (FreeGroupOn.of ())) ih).trans
        (gen_mul_ofInt _)
  | consRight a rest ih =>
      exact (_root_.congrArg
        (FreeGroupOn.mul (FreeGroupOn.ofWord (GeneratorWord.genInv ()))) ih).trans
        (genInv_mul_ofInt _)

/-- **The free group on one generator is `ℤ`.** -/
noncomputable def freeGroupOnUnitEquivInt : SimpleEquiv (FreeGroupOn Unit) Int where
  toFun := Quot.lift toInt (fun _ _ => toInt_cancel)
  invFun := fun k => FreeGroupOn.ofWord (ofInt k)
  left_inv := by
    intro x
    induction x using Quot.ind with
    | _ w => exact (ofWord_eq_ofInt w).symm
  right_inv := toInt_ofInt

/-- The equivalence with `ℤ` sends products to sums. -/
theorem freeGroupOnUnitEquivInt_mul (x y : FreeGroupOn Unit) :
    freeGroupOnUnitEquivInt.toFun (FreeGroupOn.mul x y) =
      freeGroupOnUnitEquivInt.toFun x + freeGroupOnUnitEquivInt.toFun y := by
  induction x using Quot.ind with
  | _ w =>
    induction y using Quot.ind with
    | _ v => exact toInt_concat w v

/-- Two words have the same winding number exactly when they are equal in the free
group on one generator. -/
theorem toInt_eq_iff (w w' : GeneratorWord.OneGeneratorWord) :
    toInt w = toInt w' ↔ FreeGroupOn.ofWord w = FreeGroupOn.ofWord w' :=
  ⟨fun h => by rw [ofWord_eq_ofInt w, ofWord_eq_ofInt w', h],
    fun h => _root_.congrArg freeGroupOnUnitEquivInt.toFun h⟩

/-- A freely reduced word in one generator is a power of the generator. -/
theorem eq_ofInt_of_isFreelyReduced (w : GeneratorWord.OneGeneratorWord)
    (h : GeneratorWord.IsFreelyReduced w) : w = ofInt (toInt w) := by
  induction w with
  | nil => rfl
  | consLeft a rest ih =>
      have ih := ih fun w' hw' => h _ (.consLeft a hw')
      cases rest with
      | nil => rfl
      | consRight b rest => exact absurd (.genGenInv a rest) (h rest)
      | consLeft b rest =>
          show _ = ofInt (1 + toInt _)
          generalize toInt (FreeProductWord.consLeft b rest) = k at ih ⊢
          cases k with
          | ofNat n =>
              rw [ih, show (1 : Int) + Int.ofNat n = Int.ofNat (n + 1) from Int.add_comm _ _]
              rfl
          | negSucc n => exact absurd ih (by simp [ofInt, ofNegNat])
  | consRight a rest ih =>
      have ih := ih fun w' hw' => h _ (.consRight a hw')
      cases rest with
      | nil => rfl
      | consLeft b rest => exact absurd (.genInvGen a rest) (h rest)
      | consRight b rest =>
          show _ = ofInt (-1 + toInt _)
          generalize toInt (FreeProductWord.consRight b rest) = k at ih ⊢
          cases k with
          | ofNat n =>
              cases n with
              | zero =>
                  exact nomatch show FreeProductWord.consRight b rest = .nil from ih
              | succ n =>
                  exact nomatch
                    show FreeProductWord.consRight b rest = .consLeft () (ofNat n) from ih
          | negSucc n =>
              rw [ih, show (-1 : Int) + Int.negSucc n = Int.negSucc (n + 1) by omega]
              rfl

/-- On freely reduced words the winding number is injective. -/
theorem eq_of_toInt_eq {w w' : GeneratorWord.OneGeneratorWord}
    (hw : GeneratorWord.IsFreelyReduced w) (hw' : GeneratorWord.IsFreelyReduced w')
    (h : toInt w = toInt w') : w = w' := by
  rw [eq_ofInt_of_isFreelyReduced w hw, eq_ofInt_of_isFreelyReduced w' hw', h]

end OneGeneratorWord

/-! ## Wedge Sum Loops

Classically, the fundamental group of the wedge sum A ∨ B (the pushout of
A ← pt → B) is the free product π₁(A) * π₁(B).  This section only turns a word of
loops into a loop in the wedge.
-/

section WedgeLoops

variable {A : Type u} {B : Type u} (a₀ : A) (b₀ : B)

/-- Loop code for the wedge sum: unreduced words of loops in `A` and in `B`. -/
abbrev WedgeLoopCode : Type u :=
  FreeProductWord (LoopSpace A a₀) (LoopSpace B b₀)

/-- The decode function: convert a word to a loop in the wedge.
Each letter becomes a loop, composed in sequence. -/
noncomputable def wedgeDecode :
    WedgeLoopCode a₀ b₀ → LoopSpace (Wedge A B a₀ b₀) (Wedge.basepoint)
  | .nil => Path.refl _
  | .consLeft p rest =>
      -- p is a loop in A at a₀
      Path.trans (Pushout.inlPath (A := A) (B := B) (C := PUnit')
        (f := fun _ => a₀) (g := fun _ => b₀) p)
        (wedgeDecode rest)
  | .consRight q rest =>
      -- q is a loop in B at b₀
      -- Go to inr b₀ via glue, do the loop, come back
      Path.trans
        (Path.trans
          (Wedge.glue (A := A) (B := B) (a₀ := a₀) (b₀ := b₀))
          (Path.trans (Pushout.inrPath (A := A) (B := B) (C := PUnit')
            (f := fun _ => a₀) (g := fun _ => b₀) q)
            (Path.symm (Wedge.glue (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)))))
        (wedgeDecode rest)

/-- Decode respects word concatenation. -/
noncomputable def wedgeDecode_concat (w₁ w₂ : WedgeLoopCode a₀ b₀) :
    RwEq (wedgeDecode a₀ b₀ (FreeProductWord.concat w₁ w₂))
         (Path.trans (wedgeDecode a₀ b₀ w₁) (wedgeDecode a₀ b₀ w₂)) := by
  induction w₁ with
  | nil =>
      -- concat nil w₂ = w₂, wedgeDecode nil = refl
      -- Need: RwEq (wedgeDecode w₂) (Path.trans (Path.refl _) (wedgeDecode w₂))
      simp only [FreeProductWord.concat, wedgeDecode]
      exact rweq_symm (rweq_cmpA_refl_left _)
  | consLeft p rest ih =>
      -- concat (consLeft p rest) w₂ = consLeft p (concat rest w₂)
      -- wedgeDecode (consLeft p (concat rest w₂)) = trans (inlPath p) (wedgeDecode (concat rest w₂))
      simp only [FreeProductWord.concat, wedgeDecode]
      -- By ih: RwEq (wedgeDecode (concat rest w₂)) (trans (wedgeDecode rest) (wedgeDecode w₂))
      -- We have: trans (inlPath p) (wedgeDecode (concat rest w₂))
      -- Want:    trans (trans (inlPath p) (wedgeDecode rest)) (wedgeDecode w₂)
      apply rweq_trans
        (rweq_trans_congr_right
          (Pushout.inlPath (A := A) (B := B) (C := PUnit')
            (f := fun _ => a₀) (g := fun _ => b₀) p) ih)
      exact rweq_symm (rweq_tt _ _ _)
  | consRight q rest ih =>
      simp only [FreeProductWord.concat, wedgeDecode]
      -- Similar: use ih and associativity
      apply rweq_trans (rweq_trans_congr_right _ ih)
      exact rweq_symm (rweq_tt _ _ _)

end WedgeLoops

/-! ## Fundamental Group Multiplication Helper

Helper for multiplying fundamental group elements. This is used throughout
the encode-decode machinery for both the general SVK theorem and the wedge sum case.
-/

/-- Helper: multiply two fundamental group elements (via Path.trans). -/
noncomputable def piOneMul {X : Type u} {x₀ : X} (α β : π₁(X, x₀)) : π₁(X, x₀) :=
  Quot.lift
    (fun p =>
      Quot.lift
        (fun q => Quot.mk _ (Path.trans p q))
        (fun _ _ hq =>
          Quot.sound (rweqProp_of_rweq (rweq_trans_congr_right p (rweq_of_rweqProp hq))))
        β)
    (fun p p' hp => by
      -- Need to show: lift (trans p _) β = lift (trans p' _) β when p ~_rw p'
      induction β using Quot.ind with
      | _ q =>
          exact Quot.sound (rweqProp_of_rweq (rweq_trans_congr_left q (rweq_of_rweqProp hp))))
    α

/-- Associativity of piOneMul: (α ⋅ β) ⋅ γ = α ⋅ (β ⋅ γ). -/
theorem piOneMul_assoc {X : Type u} {x₀ : X}
    (α β γ : π₁(X, x₀)) :
    piOneMul (piOneMul α β) γ = piOneMul α (piOneMul β γ) := by
  induction α using Quot.ind with
  | _ p =>
    induction β using Quot.ind with
    | _ q =>
      induction γ using Quot.ind with
      | _ r =>
        show Quot.mk (rwEqRel X x₀ x₀) (Path.trans (Path.trans p q) r) =
             Quot.mk (rwEqRel X x₀ x₀) (Path.trans p (Path.trans q r))
        exact Quot.sound (rweqProp_of_rweq (rweq_tt p q r))

/-- Right identity for piOneMul: α ⋅ refl = α. -/
theorem piOneMul_refl_right {X : Type u} {x₀ : X} (α : π₁(X, x₀)) :
    piOneMul α (Quot.mk _ (Path.refl x₀)) = α := by
  induction α using Quot.ind with
  | _ p =>
    show Quot.mk (rwEqRel X x₀ x₀) (Path.trans p (Path.refl x₀)) =
         Quot.mk (rwEqRel X x₀ x₀) p
    exact Quot.sound (rweqProp_of_rweq (rweq_cmpA_refl_right p))

/-- Left identity for piOneMul: refl ⋅ α = α. -/
theorem piOneMul_refl_left {X : Type u} {x₀ : X} (α : π₁(X, x₀)) :
    piOneMul (Quot.mk _ (Path.refl x₀)) α = α := by
  induction α using Quot.ind with
  | _ p =>
    show Quot.mk (rwEqRel X x₀ x₀) (Path.trans (Path.refl x₀) p) =
         Quot.mk (rwEqRel X x₀ x₀) p
    exact Quot.sound (rweqProp_of_rweq (rweq_cmpA_refl_left p))

/-- piOneMul at concrete representatives. -/
theorem piOneMul_mk_mk {X : Type u} {x₀ : X} (p q : LoopSpace X x₀) :
    piOneMul (Quot.mk _ p) (Quot.mk _ q) = Quot.mk _ (Path.trans p q) := rfl

/-! ## Seifert-van Kampen Interfaces for the Quotient `PathRwQuot`

Classically, for a pushout of connected, pointed spaces with connected
intersection, the fundamental group of the pushout is the amalgamated free product.

In this section `π₁` is the quotient `PathRwQuot` of loops, which has one element for
every type and basepoint.  So the equivalences below never compute a nontrivial
group.  Each states its hypotheses as typeclasses, and
`PushoutSVKInstances.lean` decides them: those without the group laws in the target
are false for all types, and those with the group laws hold because both sides have
one element.  The theorem for presented loops, whose groups can be nontrivial, is
`PresentedSeifertVanKampen.presentedSeifertVanKampenEquiv`.
-/

section SVK

variable {A : Type u} {B : Type u} {C : Type u}
variable {f : C → A} {g : C → B}
variable (a₀ : A) (b₀ : B) (c₀ : C)
variable (hf : Path (f c₀) a₀) (hg : Path (g c₀) b₀)

-- Assume all spaces are path-connected
variable (hA : CompPath.IsPathConnected A)
variable (hB : CompPath.IsPathConnected B)
variable (hC : CompPath.IsPathConnected C)

/-- The induced map on fundamental groups: π₁(A) → π₁(Pushout). -/
noncomputable def piOneInl :
    π₁(A, a₀) → π₁(Pushout A B C f g, Pushout.inl a₀) :=
  Quot.lift
    (fun p => Quot.mk _ (Pushout.inlPath p))
    (by
      intro p q hpq
      -- If p ~_rw q in A, then inlPath p ~_rw inlPath q in Pushout
      apply Quot.sound
      unfold Pushout.inlPath
      exact rweqProp_of_rweq (rweq_congrArg_of_rweq Pushout.inl (rweq_of_rweqProp hpq)))

/-- The induced map on fundamental groups: π₁(B) → π₁(Pushout). -/
noncomputable def piOneInr :
    π₁(B, b₀) → π₁(Pushout A B C f g, Pushout.inr b₀) :=
  Quot.lift
    (fun p => Quot.mk _ (Pushout.inrPath p))
    (by
      intro p q hpq
      apply Quot.sound
      unfold Pushout.inrPath
      exact rweqProp_of_rweq (rweq_congrArg_of_rweq Pushout.inr (rweq_of_rweqProp hpq)))

/-- The induced map from π₁(C): via f. -/
noncomputable def piOneFmap :
    π₁(C, c₀) → π₁(A, f c₀) :=
  Quot.lift
    (fun p => Quot.mk _ (Path.congrArg f p))
    (by
      intro p q hpq
      apply Quot.sound
      exact rweqProp_of_rweq (rweq_congrArg_of_rweq f (rweq_of_rweqProp hpq)))

/-- The induced map from π₁(C): via g. -/
noncomputable def piOneGmap :
    π₁(C, c₀) → π₁(B, g c₀) :=
  Quot.lift
    (fun p => Quot.mk _ (Path.congrArg g p))
    (by
      intro p q hpq
      apply Quot.sound
      exact rweqProp_of_rweq (rweq_congrArg_of_rweq g (rweq_of_rweqProp hpq)))

/-! ### The Classical Theorem and Its Proof Outline

This is the classical statement, for orientation.  It is not proved in this file; see
the section header.  For a pushout of connected spaces with connected intersection:
```
      C ---g---> B
      |         |
      f         inr
      v         v
      A --inl-> Pushout
```

The fundamental group π₁(Pushout, inl(f c₀)) is isomorphic to
the amalgamated free product π₁(A, f c₀) *_{π₁(C, c₀)} π₁(B, g c₀).

The isomorphism is induced by:
- π₁(A) → π₁(Pushout) via inl
- π₁(B) → π₁(Pushout) via inr (with transport to match basepoints)
with the amalgamation relation: f*(γ) = g*(γ) for γ : π₁(C).

**Proof outline** (following Favonia & Shulman):

1. **Decode**: Define a map from the amalgamated free product to π₁(Pushout)
   - Elements of π₁(A) map via `piOneInl`
   - Elements of π₁(B) map via `piOneInr` (with basepoint transport)
   - The amalgamation relation is respected because the glue path
     witnesses `inl(f(c)) = inr(g(c))`

2. **Encode**: Define a map from π₁(Pushout) to the amalgamated free product
   - Uses the "code family" approach with `Pushout.ind`
   - Each path segment is classified as coming from A or B
   - Glue paths switch between the two sides
   - This step is not carried out here.  It is the typeclass
     `HasPushoutSVKEncodeQuot`

3. **Round-trip**: Show encode ∘ decode = id and decode ∘ encode = id
   - Uses the computation rules for `rec` and `ind`
   - Path associativity and identity laws from RwEq
-/

/-! ### Encode/Decode for General Pushouts -/

/-- Words in `π₁(A, f c₀)` and `π₁(B, g c₀)`, used to describe loops at the basepoint
`inl (f c₀)` of a pushout.

These are plain unreduced words, with no quotient, so this type is not the amalgamated
free product.  The quotient is taken later, by `AmalgEquiv` in
`pushoutDecodeAmalg` and by `FullAmalgEquiv` in `pushoutDecodeFullAmalg`; the second
gives the amalgamated free product of groups. -/
abbrev PushoutCode (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C) : Type u :=
  FreeProductWord (π₁(A, f c₀)) (π₁(B, g c₀))

/-! ### Encoding provenance-aware pushout paths -/

namespace PushoutCompPath

variable {A : Type u} {B : Type u} {C : Type u}
variable {f : C → A} {g : C → B}
variable {a₀ : A} {b₀ : B}

/-- Encode a provenance-aware pushout path by mapping `inl`/`inr` steps to letters.
Glue steps are ignored, serving only to switch sides in a path representation. -/
noncomputable def encodeWith
    (encodeInl : ∀ {a a' : A}, Path a a' → π₁(A, a₀))
    (encodeInr : ∀ {b b' : B}, Path b b' → π₁(B, b₀))
    {x y : PushoutCompPath A B C f g} :
    PushoutPath A B C f g x y → FreeProductWord (π₁(A, a₀)) (π₁(B, b₀))
  | PushoutPath.refl _ => FreeProductWord.nil
  | PushoutPath.cons (PushoutStep.inlStep p) rest =>
      FreeProductWord.consLeft (encodeInl p) (encodeWith encodeInl encodeInr rest)
  | PushoutPath.cons (PushoutStep.inrStep p) rest =>
      FreeProductWord.consRight (encodeInr p) (encodeWith encodeInl encodeInr rest)
  | PushoutPath.cons (PushoutStep.glueStep _) rest =>
      encodeWith encodeInl encodeInr rest
  | PushoutPath.cons (PushoutStep.glueStepInv _) rest =>
      encodeWith encodeInl encodeInr rest

/-- Encoding of a reflexive provenance path is the empty word. -/
@[simp] theorem encodeWith_refl
    (encodeInl : ∀ {a a' : A}, Path a a' → π₁(A, a₀))
    (encodeInr : ∀ {b b' : B}, Path b b' → π₁(B, b₀))
    (x : PushoutCompPath A B C f g) :
    encodeWith (A := A) (B := B) (C := C) (f := f) (g := g)
        (encodeInl := encodeInl) (encodeInr := encodeInr)
        (PushoutPath.refl x) = FreeProductWord.nil := rfl

/-- Encoding of an `inl` step prepends a left letter. -/
@[simp] theorem encodeWith_cons_inl
    (encodeInl : ∀ {a a' : A}, Path a a' → π₁(A, a₀))
    (encodeInr : ∀ {b b' : B}, Path b b' → π₁(B, b₀))
    {a a' : A} {y : PushoutCompPath A B C f g}
    (p : Path a a')
    (rest : PushoutPath A B C f g (PushoutCompPath.inl a') y) :
    encodeWith (A := A) (B := B) (C := C) (f := f) (g := g)
        (encodeInl := encodeInl) (encodeInr := encodeInr)
        (PushoutPath.cons (PushoutStep.inlStep p) rest) =
      FreeProductWord.consLeft (encodeInl p)
        (encodeWith (A := A) (B := B) (C := C) (f := f) (g := g)
          (encodeInl := encodeInl) (encodeInr := encodeInr) rest) := rfl

/-- Encoding of an `inr` step prepends a right letter. -/
@[simp] theorem encodeWith_cons_inr
    (encodeInl : ∀ {a a' : A}, Path a a' → π₁(A, a₀))
    (encodeInr : ∀ {b b' : B}, Path b b' → π₁(B, b₀))
    {b b' : B} {y : PushoutCompPath A B C f g}
    (p : Path b b')
    (rest : PushoutPath A B C f g (PushoutCompPath.inr b') y) :
    encodeWith (A := A) (B := B) (C := C) (f := f) (g := g)
        (encodeInl := encodeInl) (encodeInr := encodeInr)
        (PushoutPath.cons (PushoutStep.inrStep p) rest) =
      FreeProductWord.consRight (encodeInr p)
        (encodeWith (A := A) (B := B) (C := C) (f := f) (g := g)
          (encodeInl := encodeInl) (encodeInr := encodeInr) rest) := rfl

/-- Encoding ignores a glue step. -/
@[simp] theorem encodeWith_cons_glue
    (encodeInl : ∀ {a a' : A}, Path a a' → π₁(A, a₀))
    (encodeInr : ∀ {b b' : B}, Path b b' → π₁(B, b₀))
    (c : C) {y : PushoutCompPath A B C f g}
    (rest : PushoutPath A B C f g (PushoutCompPath.inr (g c)) y) :
    encodeWith (A := A) (B := B) (C := C) (f := f) (g := g)
        (encodeInl := encodeInl) (encodeInr := encodeInr)
        (PushoutPath.cons (PushoutStep.glueStep c) rest) =
      encodeWith (A := A) (B := B) (C := C) (f := f) (g := g)
        (encodeInl := encodeInl) (encodeInr := encodeInr) rest := rfl

/-- Encoding ignores an inverse glue step. -/
@[simp] theorem encodeWith_cons_glueInv
    (encodeInl : ∀ {a a' : A}, Path a a' → π₁(A, a₀))
    (encodeInr : ∀ {b b' : B}, Path b b' → π₁(B, b₀))
    (c : C) {y : PushoutCompPath A B C f g}
    (rest : PushoutPath A B C f g (PushoutCompPath.inl (f c)) y) :
    encodeWith (A := A) (B := B) (C := C) (f := f) (g := g)
        (encodeInl := encodeInl) (encodeInr := encodeInr)
        (PushoutPath.cons (PushoutStep.glueStepInv c) rest) =
      encodeWith (A := A) (B := B) (C := C) (f := f) (g := g)
        (encodeInl := encodeInl) (encodeInr := encodeInr) rest := rfl

end PushoutCompPath

/-! ## Provenance-Based Wedge Loop Quotient

We define a wedge-loop quotient that keeps explicit provenance (left/right steps)
and quotients by equality of the encoded word.  The relation is defined by the
encoding, so the resulting equivalence with words is injective by definition.  Its
only content is that every word is the code of some provenance loop.
-/

namespace WedgeProvenance

open PushoutCompPath

variable {A : Type u} {B : Type u} (a₀ : A) (b₀ : B)

/-- Provenance loops in a wedge sum, as chains of pushout steps at the basepoint. -/
abbrev WedgeProvenanceLoop : Type u :=
  PushoutCompPath.PushoutPath A B PUnit'
    (fun _ => a₀) (fun _ => b₀)
    (Wedge.basepoint (A := A) (B := B) (a₀ := a₀) (b₀ := b₀))
    (Wedge.basepoint (A := A) (B := B) (a₀ := a₀) (b₀ := b₀))

/-- Encoding primitives for provenance loops in wedge sums. -/
class HasWedgeProvenanceEncode (A : Type u) (B : Type u) (a₀ : A) (b₀ : B) : Type u where
  /-- Encode a left-side path as a loop class in `π₁(A, a₀)`. -/
  encodeInl : ∀ {a a' : A}, Path a a' → π₁(A, a₀)
  /-- Encode a right-side path as a loop class in `π₁(B, b₀)`. -/
  encodeInr : ∀ {b b' : B}, Path b b' → π₁(B, b₀)
  /-- On loops at `a₀`, `encodeInl` is the quotient map. -/
  encodeInl_loop : ∀ p : LoopSpace A a₀, encodeInl p = Quot.mk _ p
  /-- On loops at `b₀`, `encodeInr` is the quotient map. -/
  encodeInr_loop : ∀ p : LoopSpace B b₀, encodeInr p = Quot.mk _ p

/-- Encode a provenance loop as an unreduced word in `π₁(A)` and `π₁(B)`. -/
noncomputable def wedgeProvenanceEncode
    [HasWedgeProvenanceEncode A B a₀ b₀] :
    WedgeProvenanceLoop (A := A) (B := B) a₀ b₀ →
      FreeProductWord (π₁(A, a₀)) (π₁(B, b₀)) :=
  PushoutCompPath.encodeWith
    (A := A) (B := B) (C := PUnit')
    (f := fun _ => a₀) (g := fun _ => b₀)
    (encodeInl :=
      HasWedgeProvenanceEncode.encodeInl (A := A) (B := B) (a₀ := a₀) (b₀ := b₀))
    (encodeInr :=
      HasWedgeProvenanceEncode.encodeInr (A := A) (B := B) (a₀ := a₀) (b₀ := b₀))

/-- Two provenance loops are equivalent if their encoded words coincide. -/
noncomputable def wedgeProvenanceRel
    [HasWedgeProvenanceEncode A B a₀ b₀]
    (p q : WedgeProvenanceLoop (A := A) (B := B) a₀ b₀) : Prop :=
  wedgeProvenanceEncode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀) p =
    wedgeProvenanceEncode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀) q

/-- Setoid on provenance loops by encoded-word equality. -/
noncomputable def wedgeProvenanceSetoid
    [HasWedgeProvenanceEncode A B a₀ b₀] :
    Setoid (WedgeProvenanceLoop (A := A) (B := B) a₀ b₀) where
  r := wedgeProvenanceRel (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)
  iseqv := by
    refine ⟨?refl, ?symm, ?trans⟩
    · intro p
      rfl
    · intro p q h
      exact h.symm
    · intro p q r h₁ h₂
      exact h₁.trans h₂

/-- Provenance-based loop quotient for wedge sums. -/
abbrev WedgeProvenanceQuot
    [HasWedgeProvenanceEncode A B a₀ b₀] : Type u :=
  Quot (wedgeProvenanceSetoid (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)).r

/-- Encode at the quotient level. -/
noncomputable def wedgeProvenanceEncodeQuot
    [HasWedgeProvenanceEncode A B a₀ b₀] :
    WedgeProvenanceQuot (A := A) (B := B) a₀ b₀ →
      FreeProductWord (π₁(A, a₀)) (π₁(B, b₀)) :=
  Quot.lift
    (wedgeProvenanceEncode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀))
    (by
      intro p q h
      exact h)

/-- Choose a representative loop in `A` for a `π₁(A)` element. -/
noncomputable def loopRepInl
    (α : π₁(A, a₀)) : LoopSpace A a₀ := by
  classical
  exact Classical.choose (Quot.exists_rep α)

/-- Representative lemma for `loopRepInl`. -/
@[simp] theorem loopRepInl_spec (α : π₁(A, a₀)) :
    Quot.mk _ (loopRepInl (A := A) (a₀ := a₀) α) = α := by
  classical
  exact Classical.choose_spec (Quot.exists_rep α)

/-- Choose a representative loop in `B` for a `π₁(B)` element. -/
noncomputable def loopRepInr
    (β : π₁(B, b₀)) : LoopSpace B b₀ := by
  classical
  exact Classical.choose (Quot.exists_rep β)

/-- Representative lemma for `loopRepInr`. -/
@[simp] theorem loopRepInr_spec (β : π₁(B, b₀)) :
    Quot.mk _ (loopRepInr (B := B) (b₀ := b₀) β) = β := by
  classical
  exact Classical.choose_spec (Quot.exists_rep β)

/-- Decode a word into a provenance loop (before quotienting). -/
noncomputable def wedgeProvenanceDecodeLoop
    [HasWedgeProvenanceEncode A B a₀ b₀] :
    FreeProductWord (π₁(A, a₀)) (π₁(B, b₀)) →
      WedgeProvenanceLoop (A := A) (B := B) a₀ b₀
  | .nil => PushoutPath.refl (Wedge.basepoint (A := A) (B := B) (a₀ := a₀) (b₀ := b₀))
  | .consLeft α rest =>
      PushoutPath.cons
        (PushoutStep.inlStep (loopRepInl (A := A) (a₀ := a₀) α))
        (wedgeProvenanceDecodeLoop rest)
  | .consRight β rest =>
      PushoutPath.cons
        (PushoutStep.glueStep (A := A) (B := B) (C := PUnit')
          (f := fun _ => a₀) (g := fun _ => b₀) PUnit'.unit)
        (PushoutPath.cons
          (PushoutStep.inrStep (loopRepInr (B := B) (b₀ := b₀) β))
          (PushoutPath.cons
            (PushoutStep.glueStepInv (A := A) (B := B) (C := PUnit')
              (f := fun _ => a₀) (g := fun _ => b₀) PUnit'.unit)
            (wedgeProvenanceDecodeLoop rest)))

/-- Decode a word into the provenance quotient. -/
noncomputable def wedgeProvenanceDecodeQuot
    [HasWedgeProvenanceEncode A B a₀ b₀] :
    FreeProductWord (π₁(A, a₀)) (π₁(B, b₀)) →
      WedgeProvenanceQuot (A := A) (B := B) a₀ b₀ :=
  fun w => Quot.mk _ (wedgeProvenanceDecodeLoop (A := A) (B := B) (a₀ := a₀) (b₀ := b₀) w)

/-- Encode after decode is the identity on words. -/
theorem wedgeProvenanceEncodeDecode
    [HasWedgeProvenanceEncode A B a₀ b₀]
    (w : FreeProductWord (π₁(A, a₀)) (π₁(B, b₀))) :
    wedgeProvenanceEncodeQuot (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)
        (wedgeProvenanceDecodeQuot (A := A) (B := B) (a₀ := a₀) (b₀ := b₀) w) = w := by
  induction w with
  | nil =>
      simp [wedgeProvenanceDecodeQuot, wedgeProvenanceDecodeLoop,
        wedgeProvenanceEncodeQuot, wedgeProvenanceEncode]
  | consLeft α rest ih =>
      have hrest :
          PushoutCompPath.encodeWith
              (A := A) (B := B) (C := PUnit')
              (f := fun _ => a₀) (g := fun _ => b₀)
              (encodeInl :=
                HasWedgeProvenanceEncode.encodeInl
                  (A := A) (B := B) (a₀ := a₀) (b₀ := b₀))
              (encodeInr :=
                HasWedgeProvenanceEncode.encodeInr
                  (A := A) (B := B) (a₀ := a₀) (b₀ := b₀))
              (wedgeProvenanceDecodeLoop (A := A) (B := B) (a₀ := a₀) (b₀ := b₀) rest) =
            rest := by
        simpa [wedgeProvenanceEncode, wedgeProvenanceEncodeQuot, wedgeProvenanceDecodeQuot]
          using ih
      have hα :
          HasWedgeProvenanceEncode.encodeInl (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)
              (loopRepInl (A := A) (a₀ := a₀) α) = α := by
        simp [HasWedgeProvenanceEncode.encodeInl_loop]
      exact congr (_root_.congrArg FreeProductWord.consLeft hα) hrest
  | consRight β rest ih =>
      have hrest :
          PushoutCompPath.encodeWith
              (A := A) (B := B) (C := PUnit')
              (f := fun _ => a₀) (g := fun _ => b₀)
              (encodeInl :=
                HasWedgeProvenanceEncode.encodeInl
                  (A := A) (B := B) (a₀ := a₀) (b₀ := b₀))
              (encodeInr :=
                HasWedgeProvenanceEncode.encodeInr
                  (A := A) (B := B) (a₀ := a₀) (b₀ := b₀))
              (wedgeProvenanceDecodeLoop (A := A) (B := B) (a₀ := a₀) (b₀ := b₀) rest) =
            rest := by
        simpa [wedgeProvenanceEncode, wedgeProvenanceEncodeQuot, wedgeProvenanceDecodeQuot]
          using ih
      have hβ :
          HasWedgeProvenanceEncode.encodeInr (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)
              (loopRepInr (B := B) (b₀ := b₀) β) = β := by
        simp [HasWedgeProvenanceEncode.encodeInr_loop]
      exact congr (_root_.congrArg FreeProductWord.consRight hβ) hrest

/-- Decode after encode is the identity in the provenance quotient. -/
theorem wedgeProvenanceDecodeEncode
    [HasWedgeProvenanceEncode A B a₀ b₀]
    (x : WedgeProvenanceQuot (A := A) (B := B) a₀ b₀) :
    wedgeProvenanceDecodeQuot (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)
        (wedgeProvenanceEncodeQuot (A := A) (B := B) (a₀ := a₀) (b₀ := b₀) x) = x := by
  refine Quot.inductionOn x ?_
  intro p
  apply Quot.sound
  exact
    (wedgeProvenanceEncodeDecode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)
      (wedgeProvenanceEncode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀) p))

/-- Provenance loops up to equality of their encoded words are the same as words.

This is not a Seifert-van Kampen theorem.  `wedgeProvenanceRel` is defined as equality
of encoded words, so injectivity holds by definition, and the content is that every word
is attained.  The target consists of unreduced words, which is not the free product of
the two groups.  The encoding is an assumption, `HasWedgeProvenanceEncode`.  For
homotopy generated by relators, not by an encoding, see
`PresentedSeifertVanKampen.presentedSeifertVanKampenEquiv`. -/
noncomputable def wedgeProvenanceEquiv
    [HasWedgeProvenanceEncode A B a₀ b₀] :
    SimpleEquiv
      (WedgeProvenanceQuot (A := A) (B := B) a₀ b₀)
      (FreeProductWord (π₁(A, a₀)) (π₁(B, b₀))) where
  toFun := wedgeProvenanceEncodeQuot (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)
  invFun := wedgeProvenanceDecodeQuot (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)
  left_inv := wedgeProvenanceDecodeEncode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)
  right_inv := wedgeProvenanceEncodeDecode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)

end WedgeProvenance

/-- Decode for general pushouts: Convert a word to a loop in Pushout.
Similar to wedge decode, but needs to handle basepoint transport. -/
noncomputable def pushoutDecode
    {A : Type u} {B : Type u} {C : Type u}
    {f : C → A} {g : C → B}
    (c₀ : C) :
    PushoutCode A B C f g c₀ → π₁(Pushout A B C f g, Pushout.inl (f c₀))
  | .nil => Quot.mk _ (Path.refl _)
  | .consLeft α rest =>
      -- α : π₁(A, f c₀), map to π₁(Pushout) via inl
      let αInPushout : π₁(Pushout A B C f g, Pushout.inl (f c₀)) :=
        Quot.lift
          (fun p => Quot.mk _ (Pushout.inlPath p))
          (fun _ _ hp =>
            Quot.sound (rweqProp_of_rweq (rweq_congrArg_of_rweq Pushout.inl (rweq_of_rweqProp hp))))
          α
      piOneMul αInPushout (pushoutDecode c₀ rest)
  | .consRight β rest =>
      -- β : π₁(B, g c₀), needs transport via glue
      -- Path from inl(f c₀) to inr(g c₀) is glue(c₀)
      let βInPushout : π₁(Pushout A B C f g, Pushout.inl (f c₀)) :=
        Quot.lift
          (fun q => Quot.mk _ (Path.trans
              (Pushout.glue c₀)
              (Path.trans (Pushout.inrPath q)
                (Path.symm (Pushout.glue c₀)))))
          (fun _ _ hq => Quot.sound (rweqProp_of_rweq (
            rweq_trans_congr_right _ (rweq_trans_congr_left _
              (rweq_congrArg_of_rweq Pushout.inr (rweq_of_rweqProp hq))))))
          β
      piOneMul βInPushout (pushoutDecode c₀ rest)

/-- pushoutDecode respects concatenation. -/
theorem pushoutDecode_concat
    {A : Type u} {B : Type u} {C : Type u}
    {f : C → A} {g : C → B}
    (c₀ : C) (w₁ w₂ : PushoutCode A B C f g c₀) :
    pushoutDecode c₀ (FreeProductWord.concat w₁ w₂) =
    piOneMul (pushoutDecode c₀ w₁) (pushoutDecode c₀ w₂) := by
  induction w₁ with
  | nil =>
      simp only [FreeProductWord.concat, pushoutDecode]
      exact (piOneMul_refl_left _).symm
  | consLeft α rest ih =>
      simp only [FreeProductWord.concat, pushoutDecode]
      rw [ih]
      exact (piOneMul_assoc _ _ _).symm
  | consRight β rest ih =>
      simp only [FreeProductWord.concat, pushoutDecode]
      rw [ih]
      exact (piOneMul_assoc _ _ _).symm

/-- Decode respects the amalgamation relation.
This is the key property: for γ : π₁(C, c₀), the paths
  inl(f*(γ)) and glue ⋅ inr(g*(γ)) ⋅ glue⁻¹
are homotopic in the pushout. -/
theorem pushoutDecode_respects_amalg
    {A : Type u} {B : Type u} {C : Type u}
    {f : C → A} {g : C → B}
    (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    (γ : π₁(C, c₀))
    (rest : PushoutCode A B C f g c₀) :
    pushoutDecode c₀ (.consLeft (piOneFmap c₀ γ) rest) =
    pushoutDecode c₀ (.consRight (piOneGmap c₀ γ) rest) := by
  -- Both decode to paths that are RwEq-equivalent
  -- The key is that inl(f(p)) and glue ⋅ inr(g(p)) ⋅ glue⁻¹ are homotopic
  -- via the naturality of glue
  induction γ using Quot.ind with
  | _ p =>
    -- p : Loop in C at c₀
    -- f*(p) = congrArg f p, g*(p) = congrArg g p
    simp only [pushoutDecode, piOneFmap, piOneGmap]
    -- Need to show that the two loop representations are equal in π₁
    -- This follows from the glue naturality square
    apply _root_.congrArg (piOneMul · (pushoutDecode c₀ rest))
    let path : Path (PushoutCompPath.inl (f c₀)) (PushoutCompPath.inl (f c₀)) :=
      (inlPath (congrArg f p)).symm.trans ((Pushout.glue c₀).trans (inrPath (congrArg g p) |>.trans (Pushout.glue c₀).symm))

    -- The naturality lemma is: symm(f*p) . glue c₀ . g*p ≈ glue c₀
    -- But `p` here is a loop at c₀, so `c = c₀` and `glue c = glue c₀`.
    -- `HasGlueNaturalLoopRwEq.eq` gives:
    -- RwEq (symm (f*p) . glue c₀ . g*p) (glue c₀)

    have h : RwEq ((inlPath (congrArg f p)).symm.trans ((Pushout.glue c₀).trans (inrPath (congrArg g p)))) (Pushout.glue c₀) :=
      HasGlueNaturalLoopRwEq.eq (A := A) (B := B) (C := C) (f := f) (g := g) (c₀ := c₀) c₀ p

    have h' : RwEq path (Path.refl (PushoutCompPath.inl (f c₀))) := by
      -- Goal: symm(f*p) . glue c₀ . g*p . symm(glue c₀) ≈ refl
      -- We know: symm(f*p) . glue c₀ . g*p ≈ glue c₀
      -- So LHS ≈ glue c₀ . symm(glue c₀) ≈ refl

      -- We need to associate the LHS to expose the subterm that matches `h`.
      -- path is: symm(f*p) . (glue . (g*p . symm(glue)))
      -- We want: (symm(f*p) . (glue . g*p)) . symm(glue)

      -- Let L = symm(f*p), M = glue, R = g*p, S = symm(glue)
      -- path = L . (M . (R . S))
      -- h says: L . (M . R) ≈ M

      -- Assoc: L . (M . (R . S)) ≈ L . ((M . R) . S)
      -- Using rweq_tt backwards (rweq_tt.symm)
      -- rweq_tt: trans (trans a b) c ≈ trans a (trans b c)
      -- symm: trans a (trans b c) ≈ trans (trans a b) c

      -- Current term structure: trans L (trans M (trans R S))
      -- We want: trans (trans L (trans M R)) S

      -- First, associate M . (R . S) to (M . R) . S inside
      -- trans L (trans M (trans R S)) ≈ trans L (trans (trans M R) S)
      apply rweq_trans (rweq_trans_congr_right _ (rweq_tt _ _ _).symm)

      -- Now associate L . (K . S) to (L . K) . S
      -- trans L (trans (trans M R) S) ≈ trans (trans L (trans M R)) S
      apply rweq_trans (rweq_tt _ _ _).symm

      -- Now use `h` on `trans L (trans M R)`
      -- trans (trans L (trans M R)) S ≈ trans M S
      apply rweq_trans (rweq_trans_congr_left _ h)

      -- M . S ≈ refl
      apply rweq_cmpA_inv_right _

    -- The goal of Quot.sound is: Setoid.r (inlPath (congrArg f p)) (...)
    -- This is `inlPath (congrArg f p) ≈ ...`
    -- But `h'` is `path ≈ refl`.
    -- path = symm(inlPath ...) . (...)
    -- So `symm(A) . B ≈ refl` implies `A ≈ B`.

    -- We can use `rweq_of_trans_symm_refl_left` if it exists, or just manipulate `h'`.
    -- Or better, show `inlPath ...` is `symm (symm (inlPath ...))` then use congruences.

    -- Let A = inlPath (congrArg f p)
    -- Let B = (glue . (g*p . symm(glue)))
    -- We have `symm A . B ≈ refl`.
    -- We want `A ≈ B`.

    have h_final : RwEq (inlPath (congrArg f p)) ((Pushout.glue c₀).trans ((inrPath (congrArg g p)).trans (Pushout.glue c₀).symm)) := by
      -- A ≈ A . refl
      apply rweq_trans (rweq_cmpA_refl_right (inlPath (congrArg f p))).symm
      -- ≈ A . (symm A . B)  (using h'.symm)
      apply rweq_trans (rweq_trans_congr_right _ (rweq_symm h'))
      -- ≈ (A . symm A) . B
      apply rweq_trans (rweq_tt _ _ _).symm
      -- ≈ refl . B
      apply rweq_trans (rweq_trans_congr_left _ (rweq_cmpA_inv_right _))
      -- ≈ B
      apply rweq_cmpA_refl_left

    apply Quot.sound
    exact rweqProp_of_rweq h_final

/-- Encode map for general pushouts (at the quotient level).  This is any function; the
conditions on it are the classes below. -/
class HasPushoutSVKEncodeQuot (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C) where
  encodeQuot :
    π₁(Pushout A B C f g, Pushout.inl (f c₀)) →
      FreeProductWord (π₁(A, f c₀)) (π₁(B, g c₀))

noncomputable def pushoutEncodeQuotAxiom (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C) [HasPushoutSVKEncodeQuot A B C f g c₀] :
    π₁(Pushout A B C f g, Pushout.inl (f c₀)) →
    FreeProductWord (π₁(A, f c₀)) (π₁(B, g c₀)) :=
  HasPushoutSVKEncodeQuot.encodeQuot

/-- Round-trip law: `decode ∘ encode = id` (at π₁ level). -/
class HasPushoutSVKDecodeEncode (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C) [HasPushoutSVKEncodeQuot A B C f g c₀] : Prop where
  decode_encode :
    ∀ p : LoopSpace (Pushout A B C f g) (Pushout.inl (f c₀)),
      pushoutDecode c₀ (pushoutEncodeQuotAxiom A B C f g c₀ (Quot.mk _ p)) = Quot.mk _ p

/-- Round-trip law: `encode ∘ decode` gives an amalgamation-equivalent word.

**DEPRECATED**: This class is provably unsatisfiable for all types.
`AmalgEquiv` preserves word length (it only swaps `singleLeft(i₁ h)` ↔
`singleRight(i₂ h)`), while `pushoutDecode` maps words of different lengths
to the same π₁ element (e.g. `nil` and `consLeft 0 nil` both decode to the
identity). Therefore no `encodeQuot` function can satisfy
`AmalgEquiv (encodeQuot (pushoutDecode w)) w` for all `w`.

Use `HasPushoutSVKEncodeDecodeFull` instead, which quotients by
`FullAmalgEquiv` (amalgamation + free group reduction).

See `PushoutSVKInstances.AmalgamationOnlyObstruction.
hasPushoutSVKEncodeDecode_impossible` for the formal impossibility proof. -/
-- DEPRECATED: Provably unsatisfiable — nil vs consLeft(0,nil) obstruction.
class HasPushoutSVKEncodeDecode (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C) [HasPushoutSVKEncodeQuot A B C f g c₀] : Prop where
  encode_decode :
    ∀ w : PushoutCode A B C f g c₀,
      AmalgEquiv (piOneFmap c₀) (piOneGmap c₀)
        (pushoutEncodeQuotAxiom A B C f g c₀ (pushoutDecode c₀ w)) w

/-- Full encode/decode data for general pushouts (both round-trip laws).

**Vacuous**: the field `encode_decode` is the condition of `HasPushoutSVKEncodeDecode`,
which is false for all types. -/
class HasPushoutSVKEncodeData (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C) extends HasPushoutSVKEncodeQuot A B C f g c₀ where
  decode_encode :
    ∀ p : LoopSpace (Pushout A B C f g) (Pushout.inl (f c₀)),
      pushoutDecode c₀ (encodeQuot (Quot.mk _ p)) = Quot.mk _ p
  encode_decode :
    ∀ w : PushoutCode A B C f g c₀,
      AmalgEquiv (piOneFmap c₀) (piOneGmap c₀)
        (encodeQuot (pushoutDecode c₀ w)) w

noncomputable instance (priority := 100) hasPushoutSVKDecodeEncode_of_encodeData (A : Type u) (B : Type u)
    (C : Type u) (f : C → A) (g : C → B) (c₀ : C) [HasPushoutSVKEncodeData A B C f g c₀] :
    HasPushoutSVKDecodeEncode A B C f g c₀ where
  decode_encode := HasPushoutSVKEncodeData.decode_encode (A := A) (B := B) (C := C) (f := f)
    (g := g) (c₀ := c₀)

noncomputable instance (priority := 100) hasPushoutSVKEncodeDecode_of_encodeData (A : Type u) (B : Type u)
    (C : Type u) (f : C → A) (g : C → B) (c₀ : C) [HasPushoutSVKEncodeData A B C f g c₀] :
    HasPushoutSVKEncodeDecode A B C f g c₀ where
  encode_decode := HasPushoutSVKEncodeData.encode_decode (A := A) (B := B) (C := C) (f := f)
    (g := g) (c₀ := c₀)

/-- Encode on loop representatives. -/
noncomputable def pushoutEncodeAxiom (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C) [HasPushoutSVKEncodeQuot A B C f g c₀] :
    LoopSpace (Pushout A B C f g) (Pushout.inl (f c₀)) →
    FreeProductWord (π₁(A, f c₀)) (π₁(B, g c₀)) :=
  fun p => pushoutEncodeQuotAxiom A B C f g c₀ (Quot.mk _ p)

/-- Encode respects RwEq. -/
noncomputable def pushoutEncodeAxiom_respects_rweq (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C) [HasPushoutSVKEncodeQuot A B C f g c₀]
    {p q : LoopSpace (Pushout A B C f g) (Pushout.inl (f c₀))}
    (h : RwEq p q) :
    pushoutEncodeAxiom A B C f g c₀ p = pushoutEncodeAxiom A B C f g c₀ q := by
  unfold pushoutEncodeAxiom
  exact _root_.congrArg (pushoutEncodeQuotAxiom A B C f g c₀) (Quot.sound h)

/-- Encode at quotient level. -/
noncomputable def pushoutEncodeQuot
    {A : Type u} {B : Type u} {C : Type u}
    {f : C → A} {g : C → B} (c₀ : C) [HasPushoutSVKEncodeQuot A B C f g c₀] :
    π₁(Pushout A B C f g, Pushout.inl (f c₀)) →
    PushoutCode A B C f g c₀ :=
  pushoutEncodeQuotAxiom A B C f g c₀

/-- The encoding produces an amalgamation-equivalence class. -/
noncomputable def pushoutEncodeAmalg
    {A : Type u} {B : Type u} {C : Type u}
    {f : C → A} {g : C → B} (c₀ : C) [HasPushoutSVKEncodeQuot A B C f g c₀] :
    π₁(Pushout A B C f g, Pushout.inl (f c₀)) →
    AmalgamatedWords (π₁(A, f c₀)) (π₁(B, g c₀)) (π₁(C, c₀))
      (piOneFmap c₀) (piOneGmap c₀) :=
  fun α => AmalgamatedWords.ofWord (pushoutEncodeQuot c₀ α)

set_option maxHeartbeats 400000 in
/-- The decode map on words up to amalgamation, `AmalgamatedWords`. -/
noncomputable def pushoutDecodeAmalg
    {A : Type u} {B : Type u} {C : Type u}
    {f : C → A} {g : C → B} (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀] :
    AmalgamatedWords (π₁(A, f c₀)) (π₁(B, g c₀)) (π₁(C, c₀))
      (piOneFmap c₀) (piOneGmap c₀) →
    π₁(Pushout A B C f g, Pushout.inl (f c₀)) :=
  Quot.lift (pushoutDecode c₀) (by
    intro w₁ w₂ h
    -- Need: if w₁ ≃_amalg w₂, then decode w₁ = decode w₂
    induction h with
    | refl _ => rfl
    | step hr =>
        cases hr with
        | amalgLeftToRight hh pre suf =>
            -- Replacing i₁(hh) with i₂(hh) in: concat pre (concat (singleLeft (i₁ hh)) suf)
            -- concat (consLeft x nil) suf = consLeft x suf
            have hl : FreeProductWord.concat (FreeProductWord.consLeft (piOneFmap c₀ hh) .nil) suf =
                      FreeProductWord.consLeft (piOneFmap c₀ hh) suf := rfl
            have hr' : FreeProductWord.concat (FreeProductWord.consRight (piOneGmap c₀ hh) .nil) suf =
                       FreeProductWord.consRight (piOneGmap c₀ hh) suf := rfl
            simp only [FreeProductWord.singleLeft, FreeProductWord.singleRight, hl, hr']
            -- Now use pushoutDecode_concat to split
            rw [pushoutDecode_concat, pushoutDecode_concat]
            -- decode(consLeft (i₁ hh) suf) = decode(consRight (i₂ hh) suf)
            -- follows from pushoutDecode_respects_amalg
            apply _root_.congrArg (piOneMul (pushoutDecode c₀ pre))
            exact pushoutDecode_respects_amalg c₀ hh suf
        | amalgRightToLeft hh pre suf =>
            -- Symmetric case: i₂(hh) → i₁(hh)
            have hl : FreeProductWord.concat (FreeProductWord.consRight (piOneGmap c₀ hh) .nil) suf =
                      FreeProductWord.consRight (piOneGmap c₀ hh) suf := rfl
            have hr' : FreeProductWord.concat (FreeProductWord.consLeft (piOneFmap c₀ hh) .nil) suf =
                       FreeProductWord.consLeft (piOneFmap c₀ hh) suf := rfl
            simp only [FreeProductWord.singleLeft, FreeProductWord.singleRight, hl, hr']
            rw [pushoutDecode_concat, pushoutDecode_concat]
            apply _root_.congrArg (piOneMul (pushoutDecode c₀ pre))
            exact (pushoutDecode_respects_amalg c₀ hh suf).symm
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2)

/-- Round-trip: decode ∘ encode = id. -/
theorem pushoutDecodeEncodeAxiom (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C)
    [HasPushoutSVKEncodeQuot A B C f g c₀] [HasPushoutSVKDecodeEncode A B C f g c₀]
    (p : LoopSpace (Pushout A B C f g) (Pushout.inl (f c₀))) :
    pushoutDecode c₀ (pushoutEncodeAxiom A B C f g c₀ p) = Quot.mk _ p := by
  unfold pushoutEncodeAxiom
  unfold pushoutEncodeQuotAxiom
  exact HasPushoutSVKDecodeEncode.decode_encode (A := A) (B := B) (C := C) (f := f) (g := g)
    (c₀ := c₀) p

/-- Round-trip: encode ∘ decode gives an amalgamation-equivalent word. -/
theorem pushoutEncodeDecodeAxiom (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C)
    [HasPushoutSVKEncodeQuot A B C f g c₀] [HasPushoutSVKEncodeDecode A B C f g c₀]
    (w : PushoutCode A B C f g c₀) :
    AmalgEquiv (piOneFmap c₀) (piOneGmap c₀)
      (pushoutEncodeQuot c₀ (pushoutDecode c₀ w)) w := by
  unfold pushoutEncodeQuot
  unfold pushoutEncodeQuotAxiom
  exact HasPushoutSVKEncodeDecode.encode_decode (A := A) (B := B) (C := C) (f := f) (g := g)
    (c₀ := c₀) w

/-! ## Full (Free-Group-Reduced) SVK Target

`AmalgamatedWords` quotients only by the amalgamation relation and is not a
group.  The amalgamated free product of groups also needs the group laws of the
factors (combine adjacent letters from one side, remove identity letters).  This is
`FullAmalgamatedFreeProduct`, the quotient by `FullAmalgEquiv`.

For the quotient `PathRwQuot` used here, both sides of the resulting equivalence have
one element.
-/

section FullSVK

variable {A : Type u} {B : Type u} {C : Type u}
variable {f : C → A} {g : C → B} (c₀ : C)

-- Provide additive structure on π₁ used by `FreeGroupStep`/`FullAmalgEquiv`.
-- This is local to this section to avoid polluting global instance search.
noncomputable local instance : Add (π₁(A, f c₀)) := ⟨piOneMul⟩
noncomputable local instance : Zero (π₁(A, f c₀)) := ⟨Quot.mk _ (Path.refl (f c₀))⟩
noncomputable local instance : Add (π₁(B, g c₀)) := ⟨piOneMul⟩
noncomputable local instance : Zero (π₁(B, g c₀)) := ⟨Quot.mk _ (Path.refl (g c₀))⟩

/-- The full SVK target type for this pushout: amalgamation + free reduction. -/
abbrev PushoutFullAmalgamatedFreeProduct : Type u :=
  FullAmalgamatedFreeProduct (π₁(A, f c₀)) (π₁(B, g c₀)) (π₁(C, c₀))
    (piOneFmap c₀) (piOneGmap c₀)

/-- Left injection of π₁(A) into π₁(Pushout) (at basepoint `inl (f c₀)`). -/
noncomputable def pushoutPiOneInl :
    π₁(A, f c₀) → π₁(Pushout A B C f g, Pushout.inl (f c₀)) :=
  Quot.lift
    (fun p => Quot.mk _ (Pushout.inlPath p))
    (fun _ _ hp =>
      Quot.sound (rweqProp_of_rweq (rweq_congrArg_of_rweq Pushout.inl (rweq_of_rweqProp hp))))

/-- Right injection of π₁(B) into π₁(Pushout), conjugated by `glue` to match basepoint `inl (f c₀)`. -/
noncomputable def pushoutPiOneInr :
    π₁(B, g c₀) → π₁(Pushout A B C f g, Pushout.inl (f c₀)) :=
  Quot.lift
    (fun q => Quot.mk _ (Path.trans
        (Pushout.glue c₀)
        (Path.trans (Pushout.inrPath q)
          (Path.symm (Pushout.glue c₀)))))
    (fun _ _ hq => Quot.sound (rweqProp_of_rweq (
      rweq_trans_congr_right _ (rweq_trans_congr_left _
        (rweq_congrArg_of_rweq Pushout.inr (rweq_of_rweqProp hq))))))

theorem pushoutPiOneInl_mul (α β : π₁(A, f c₀)) :
    pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (piOneMul α β) =
      piOneMul
        (pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ α)
        (pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ β) := by
  induction α using Quot.ind with
  | _ p =>
    induction β using Quot.ind with
    | _ q =>
      change Quot.mk _ (Pushout.inlPath (Path.trans p q)) =
        Quot.mk _ (Path.trans (Pushout.inlPath p) (Pushout.inlPath q))
      apply Quot.sound
      simp [Pushout.inlPath]
      exact rweqProp_of_rweq (RwEq.refl _)

theorem pushoutPiOneInl_zero :
    pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (0 : π₁(A, f c₀)) =
      Quot.mk _ (Path.refl (Pushout.inl (f c₀))) := by
  change Quot.mk _ (Pushout.inlPath (Path.refl (f c₀))) =
    Quot.mk _ (Path.refl (Pushout.inl (f c₀)))
  apply Quot.sound
  exact rweqProp_of_rweq (RwEq.refl _)

theorem pushoutPiOneInr_mul (β₁ β₂ : π₁(B, g c₀)) :
    pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (piOneMul β₁ β₂) =
      piOneMul
        (pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ β₁)
        (pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ β₂) := by
  induction β₁ using Quot.ind with
  | _ p =>
    induction β₂ using Quot.ind with
    | _ q =>
      let glue₀ := Pushout.glue (A := A) (B := B) (C := C) (f := f) (g := g) c₀
      change Quot.mk _ (Path.trans glue₀
        (Path.trans
          (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) (Path.trans p q))
          (Path.symm glue₀))) =
        Quot.mk _ (Path.trans
          (Path.trans glue₀
            (Path.trans
              (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
              (Path.symm glue₀)))
          (Path.trans glue₀
            (Path.trans
              (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
              (Path.symm glue₀))))
      apply Quot.sound
      -- Expand conjugation and reassociate/cancel to match the conjugate of `p ⋅ q`.
      -- This is standard: (g p g⁻¹) ⋅ (g q g⁻¹) = g (p ⋅ q) g⁻¹.
      -- Use congrArg on trans plus associativity and inverse cancellation.
      -- First, rewrite `inrPath (p ⋅ q)` to `inrPath p ⋅ inrPath q`.
      have hinr :
          RwEq
            (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) (Path.trans p q))
            (Path.trans
              (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
              (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)) := by
        simp [Pushout.inrPath]
        exact RwEq.refl _

      -- Now compare the two conjugation composites up to RwEq.
      -- Right side is:
      -- (glue ⋅ inrPath p ⋅ glue⁻¹) ⋅ (glue ⋅ inrPath q ⋅ glue⁻¹)
      -- = glue ⋅ inrPath p ⋅ (glue⁻¹ ⋅ glue) ⋅ inrPath q ⋅ glue⁻¹
      -- = glue ⋅ (inrPath p ⋅ inrPath q) ⋅ glue⁻¹
      -- = glue ⋅ inrPath (p ⋅ q) ⋅ glue⁻¹
      -- by `hinr`.
      -- We prove this with associativity + inverse cancellation.
      have hcancel :
          RwEq
            (Path.trans (Path.symm glue₀) glue₀)
            (Path.refl (Pushout.inr (A := A) (B := B) (C := C) (f := f) (g := g) (g c₀))) := by
        simpa using rweq_cmpA_inv_left glue₀

      -- Start from the RHS composite and rewrite to the LHS form.
      -- We'll build the chain in the direction needed by `Quot.sound`.
      -- (Since `RwEq` is symmetric/transitive, direction is flexible.)
      -- Target:
      -- glue ⋅ inrPath (p ⋅ q) ⋅ glue⁻¹
      -- ≈ (glue ⋅ inrPath p ⋅ glue⁻¹) ⋅ (glue ⋅ inrPath q ⋅ glue⁻¹)
      -- We show the latter rewrites to the former.
      -- Note: `rweq_tt` is associativity of `Path.trans`.
      have hassoc1 :
          RwEq
            (Path.trans
              (Path.trans glue₀
                (Path.trans (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                  (Path.symm glue₀)))
              (Path.trans glue₀
                (Path.trans (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                  (Path.symm glue₀))))
            (Path.trans glue₀
              (Path.trans
                (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                (Path.trans (Path.symm glue₀)
                  (Path.trans glue₀
                    (Path.trans
                      (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                      (Path.symm glue₀)))))) := by
        -- pull out the leading `glue₀`, then reassociate inside
        have h₁ :=
          (rweq_tt
            glue₀
            (Path.trans (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p) (Path.symm glue₀))
            (Path.trans glue₀
              (Path.trans (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                (Path.symm glue₀))))
        have h₂ :=
          (rweq_tt
            (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
            (Path.symm glue₀)
            (Path.trans glue₀
              (Path.trans (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                (Path.symm glue₀))))
        exact RwEq.trans h₁ (rweq_trans_congr_right glue₀ h₂)

      have hassoc2 :
          RwEq
            (Path.trans glue₀
              (Path.trans
                (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                (Path.trans (Path.symm glue₀)
                  (Path.trans glue₀
                    (Path.trans
                      (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                      (Path.symm glue₀))))))
            (Path.trans glue₀
              (Path.trans
                (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                (Path.trans
                  (Path.trans (Path.symm glue₀) glue₀)
                  (Path.trans
                    (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                    (Path.symm glue₀))))) := by
        -- reassociate the middle `symm glue₀ ⋅ (glue₀ ⋅ ...)`
        have h :=
          (rweq_tt
            (Path.symm glue₀)
            glue₀
            (Path.trans
              (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
              (Path.symm glue₀))).symm
        exact rweq_trans_congr_right glue₀ (rweq_trans_congr_right
          (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p) h)

      have hmid :
          RwEq
            (Path.trans glue₀
              (Path.trans
                (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                (Path.trans
                  (Path.trans (Path.symm glue₀) glue₀)
                  (Path.trans
                    (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                    (Path.symm glue₀)))))
            (Path.trans glue₀
              (Path.trans
                (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                (Path.trans
                  (Path.refl _)
                  (Path.trans
                    (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                    (Path.symm glue₀))))) := by
        -- replace `(symm glue₀ ⋅ glue₀)` by `refl` inside the composite
        have h₁ :
            RwEq
              (Path.trans
                (Path.trans (Path.symm glue₀) glue₀)
                (Path.trans
                  (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                  (Path.symm glue₀)))
              (Path.trans
                (Path.refl _)
                (Path.trans
                  (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                  (Path.symm glue₀))) :=
          rweq_trans_congr_left _ hcancel
        exact rweq_trans_congr_right glue₀ (rweq_trans_congr_right
          (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p) h₁)

      have hmid2 :
          RwEq
            (Path.trans glue₀
              (Path.trans
                (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                (Path.trans
                  (Path.refl _)
                  (Path.trans
                    (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                    (Path.symm glue₀)))))
            (Path.trans glue₀
              (Path.trans
                (Path.trans
                  (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                  (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q))
                (Path.symm glue₀))) := by
        -- remove the middle `refl`, then reassociate
        have h₁ :
            RwEq
              (Path.trans
                (Path.refl _)
                (Path.trans
                  (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                  (Path.symm glue₀)))
              (Path.trans
                (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                (Path.symm glue₀)) :=
          rweq_cmpA_refl_left _
        have h₁' :
            RwEq
              (Path.trans
                (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                (Path.trans
                  (Path.refl _)
                  (Path.trans
                    (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                    (Path.symm glue₀))))
              (Path.trans
                (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                (Path.trans
                  (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
                  (Path.symm glue₀))) :=
          rweq_trans_congr_right _ h₁
        have h₂ :=
          (rweq_tt
            (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
            (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q)
            (Path.symm glue₀)).symm
        exact RwEq.trans (rweq_trans_congr_right glue₀ h₁') (rweq_trans_congr_right glue₀ h₂)

      -- Finally replace `inrPath p ⋅ inrPath q` by `inrPath (p ⋅ q)`.
      have hfin :
          RwEq
            (Path.trans glue₀
              (Path.trans
                (Path.trans
                  (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) p)
                  (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) q))
                (Path.symm glue₀)))
            (Path.trans glue₀
              (Path.trans
                (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) (Path.trans p q))
                (Path.symm glue₀))) := by
        exact rweq_trans_congr_right glue₀ (rweq_trans_congr_left _ (rweq_symm hinr))
      -- Chain everything together.
      -- The chain above rewrites the product of conjugates into the conjugate of `p ⋅ q`,
      -- so we take `symm` to match the goal's direction.
      exact rweqProp_of_rweq <|
        (RwEq.trans hassoc1
            (RwEq.trans hassoc2
              (RwEq.trans hmid (RwEq.trans hmid2 hfin)))).symm

theorem pushoutDecode_consLeft (α : π₁(A, f c₀)) (rest : PushoutCode A B C f g c₀) :
    pushoutDecode (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (.consLeft α rest) =
      piOneMul
        (pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ α)
        (pushoutDecode (A := A) (B := B) (C := C) (f := f) (g := g) c₀ rest) := by
  simp [pushoutDecode, pushoutPiOneInl]

theorem pushoutDecode_consRight (β : π₁(B, g c₀)) (rest : PushoutCode A B C f g c₀) :
    pushoutDecode (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (.consRight β rest) =
      piOneMul
        (pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ β)
        (pushoutDecode (A := A) (B := B) (C := C) (f := f) (g := g) c₀ rest) := by
  simp [pushoutDecode, pushoutPiOneInr]

theorem pushoutPiOneInr_zero :
    pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (0 : π₁(B, g c₀)) =
      Quot.mk _ (Path.refl (Pushout.inl (f c₀))) := by
  change Quot.mk _ (Path.trans
      (Pushout.glue (A := A) (B := B) (C := C) (f := f) (g := g) c₀)
      (Path.trans
        (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) (Path.refl (g c₀)))
        (Path.symm (Pushout.glue (A := A) (B := B) (C := C) (f := f) (g := g) c₀)))) =
    Quot.mk _ (Path.refl (Pushout.inl (f c₀)))
  -- Conjugation of the identity loop is the identity.
  apply Quot.sound
  let glue₀ := Pushout.glue (A := A) (B := B) (C := C) (f := f) (g := g) c₀
  have hinr :
      RwEq
        (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) (Path.refl (g c₀)))
        (Path.refl (Pushout.inr (A := A) (B := B) (C := C) (f := f) (g := g) (g c₀))) := by
    simp [Pushout.inrPath]
    exact RwEq.refl _
  -- Reduce glue ⋅ refl ⋅ glue⁻¹ to refl.
  have hstep :
      RwEq
        (Path.trans glue₀
          (Path.trans
            (Pushout.inrPath (A := A) (B := B) (C := C) (f := f) (g := g) (Path.refl (g c₀)))
            (Path.symm glue₀)))
        (Path.trans glue₀ (Path.symm glue₀)) := by
    exact rweq_trans_congr_right _ (rweq_trans_congr_left _ hinr)
  exact rweqProp_of_rweq (RwEq.trans hstep (rweq_cmpA_inv_right glue₀))

theorem pushoutDecode_respects_freeGroupStep
    {w₁ w₂ : PushoutCode A B C f g c₀}
    (h : FreeProductWord.FreeGroupStep w₁ w₂) :
    pushoutDecode (A := A) (B := B) (C := C) (f := f) (g := g) c₀ w₁ =
      pushoutDecode (A := A) (B := B) (C := C) (f := f) (g := g) c₀ w₂ := by
  induction h with
  | combineLeft x y rest =>
      -- decode(x · (y · rest)) = decode((x+y) · rest)
      rw [pushoutDecode_consLeft (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x (.consLeft y rest)]
      rw [pushoutDecode_consLeft (A := A) (B := B) (C := C) (f := f) (g := g) c₀ y rest]
      rw [pushoutDecode_consLeft (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (x + y) rest]
      have hx :
          pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (x + y) =
            piOneMul
              (pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x)
              (pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ y) := by
        -- `x + y` is `piOneMul x y` by the local `Add` instance.
        exact (pushoutPiOneInl_mul (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x y)
      rw [hx]
      exact (piOneMul_assoc _ _ _).symm
  | combineRight x y rest =>
      rw [pushoutDecode_consRight (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x (.consRight y rest)]
      rw [pushoutDecode_consRight (A := A) (B := B) (C := C) (f := f) (g := g) c₀ y rest]
      rw [pushoutDecode_consRight (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (x + y) rest]
      have hx :
          pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (x + y) =
            piOneMul
              (pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x)
              (pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ y) := by
        exact (pushoutPiOneInr_mul (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x y)
      rw [hx]
      exact (piOneMul_assoc _ _ _).symm
  | removeLeftZero rest =>
      rw [pushoutDecode_consLeft (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (0 : π₁(A, f c₀)) rest]
      have hz :
          pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (0 : π₁(A, f c₀)) =
            Quot.mk _ (Path.refl (Pushout.inl (f c₀))) :=
        pushoutPiOneInl_zero (A := A) (B := B) (C := C) (f := f) (g := g) c₀
      rw [hz]
      exact piOneMul_refl_left _
  | removeRightZero rest =>
      rw [pushoutDecode_consRight (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (0 : π₁(B, g c₀)) rest]
      have hz :
          pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (0 : π₁(B, g c₀)) =
            Quot.mk _ (Path.refl (Pushout.inl (f c₀))) :=
        pushoutPiOneInr_zero (A := A) (B := B) (C := C) (f := f) (g := g) c₀
      rw [hz]
      exact piOneMul_refl_left _
  | congrLeft x _ ih =>
      simpa [pushoutDecode_consLeft] using
        _root_.congrArg
          (piOneMul (pushoutPiOneInl (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x)) ih
  | congrRight y _ ih =>
      simpa [pushoutDecode_consRight] using
        _root_.congrArg
          (piOneMul (pushoutPiOneInr (A := A) (B := B) (C := C) (f := f) (g := g) c₀ y)) ih

set_option maxHeartbeats 400000 in
/-- Decode at the *full* amalgamated free product level (amalgamation + free group reduction). -/
noncomputable def pushoutDecodeFullAmalg
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀] :
    FullAmalgamatedFreeProduct (π₁(A, f c₀)) (π₁(B, g c₀)) (π₁(C, c₀))
      (piOneFmap c₀) (piOneGmap c₀) →
    π₁(Pushout A B C f g, Pushout.inl (f c₀)) :=
  Quot.lift (pushoutDecode (A := A) (B := B) (C := C) (f := f) (g := g) c₀) (by
    intro w₁ w₂ h
    induction h with
    | refl _ => rfl
    | amalg hr =>
        cases hr with
        | amalgLeftToRight hh pre suf =>
            have hl : FreeProductWord.concat (FreeProductWord.consLeft (piOneFmap c₀ hh) .nil) suf =
                      FreeProductWord.consLeft (piOneFmap c₀ hh) suf := rfl
            have hr' : FreeProductWord.concat (FreeProductWord.consRight (piOneGmap c₀ hh) .nil) suf =
                       FreeProductWord.consRight (piOneGmap c₀ hh) suf := rfl
            simp only [FreeProductWord.singleLeft, FreeProductWord.singleRight, hl, hr']
            rw [pushoutDecode_concat, pushoutDecode_concat]
            apply _root_.congrArg (piOneMul (pushoutDecode c₀ pre))
            exact pushoutDecode_respects_amalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀ hh suf
        | amalgRightToLeft hh pre suf =>
            have hl : FreeProductWord.concat (FreeProductWord.consRight (piOneGmap c₀ hh) .nil) suf =
                      FreeProductWord.consRight (piOneGmap c₀ hh) suf := rfl
            have hr' : FreeProductWord.concat (FreeProductWord.consLeft (piOneFmap c₀ hh) .nil) suf =
                       FreeProductWord.consLeft (piOneFmap c₀ hh) suf := rfl
            simp only [FreeProductWord.singleLeft, FreeProductWord.singleRight, hl, hr']
            rw [pushoutDecode_concat, pushoutDecode_concat]
            apply _root_.congrArg (piOneMul (pushoutDecode c₀ pre))
            exact (pushoutDecode_respects_amalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀ hh suf).symm
    | freeGroup hs =>
        exact pushoutDecode_respects_freeGroupStep (A := A) (B := B) (C := C) (f := f) (g := g) c₀ hs
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2)

/-- Encode into the full amalgamated free product by quotienting the word-level encode. -/
noncomputable def pushoutEncodeFullAmalg
    [HasPushoutSVKEncodeQuot A B C f g c₀] :
    π₁(Pushout A B C f g, Pushout.inl (f c₀)) →
      PushoutFullAmalgamatedFreeProduct (A := A) (B := B) (C := C) (f := f) (g := g) c₀ :=
  fun α => FullAmalgamatedFreeProduct.ofWord (pushoutEncodeQuot (A := A) (B := B) (C := C) (f := f) (g := g) c₀ α)

/-- Round-trip law: `encode ∘ decode` gives a *full-amalgamation-equivalent* word. -/
class HasPushoutSVKEncodeDecodeFull (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C) [HasPushoutSVKEncodeQuot A B C f g c₀] : Prop where
  encode_decode_full :
    ∀ w : PushoutCode A B C f g c₀,
      FullAmalgEquiv (piOneFmap c₀) (piOneGmap c₀)
        (pushoutEncodeQuotAxiom A B C f g c₀ (pushoutDecode c₀ w)) w

noncomputable instance (priority := 100) hasPushoutSVKEncodeDecodeFull_of_encodeDecode
    (A : Type u) (B : Type u) (C : Type u) (f : C → A) (g : C → B) (c₀ : C)
    [HasPushoutSVKEncodeQuot A B C f g c₀] [HasPushoutSVKEncodeDecode A B C f g c₀] :
    HasPushoutSVKEncodeDecodeFull A B C f g c₀ where
  encode_decode_full := by
    intro w
    exact FullAmalgEquiv.of_amalgEquiv (pushoutEncodeDecodeAxiom (A := A) (B := B) (C := C) (f := f) (g := g) c₀ w)

/-- The equivalence between π₁(Pushout) and `FullAmalgamatedFreeProduct`, given an
encode map and the two round-trip laws.

**Degenerate**: `π₁` is the quotient `PathRwQuot`, whose loop classes are all equal, so
both sides have exactly one element for every pushout.  The hypotheses hold for that
reason alone
(`PushoutSVKInstances.CollapsedFullTarget.seifertVanKampenFullEquiv_collapsed`).  The
Seifert-van Kampen theorem with nontrivial groups is
`PresentedSeifertVanKampen.presentedSeifertVanKampenEquiv`. -/
noncomputable def seifertVanKampenFullEquiv
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKEncodeQuot A B C f g c₀]
    [HasPushoutSVKDecodeEncode A B C f g c₀]
    [HasPushoutSVKEncodeDecodeFull A B C f g c₀] :
    SimpleEquiv
      (π₁(Pushout A B C f g, Pushout.inl (f c₀)))
      (PushoutFullAmalgamatedFreeProduct (A := A) (B := B) (C := C) (f := f) (g := g) c₀) where
  toFun := pushoutEncodeFullAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀
  invFun := pushoutDecodeFullAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀
  left_inv := by
    intro α
    induction α using Quot.ind with
    | _ p =>
      simp only [pushoutEncodeFullAmalg, pushoutEncodeQuot, pushoutDecodeFullAmalg,
        FullAmalgamatedFreeProduct.ofWord]
      exact pushoutDecodeEncodeAxiom A B C f g c₀ p
  right_inv := by
    intro x
    induction x using Quot.ind with
    | _ w =>
      simp only [pushoutDecodeFullAmalg, pushoutEncodeFullAmalg, pushoutEncodeQuot,
        FullAmalgamatedFreeProduct.ofWord]
      apply Quot.sound
      exact HasPushoutSVKEncodeDecodeFull.encode_decode_full (A := A) (B := B) (C := C) (f := f) (g := g)
        (c₀ := c₀) w

end FullSVK

/-- Prop-level SVK interface: the *full* decode map (amalgamation + free reduction) is bijective.

This is an "encode-free" assumption: given bijectivity of `pushoutDecodeFullAmalg`,
we can construct an `encode` map by classical choice and recover the full SVK equivalence. -/
class HasPushoutSVKDecodeFullAmalgBijective (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀] : Prop where
  bijective :
    Function.Injective
        (pushoutDecodeFullAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) ∧
      Function.Surjective
      (pushoutDecodeFullAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀)

noncomputable instance (priority := 200) hasPushoutSVKDecodeFullAmalgBijective_of_encode
    (A : Type u) (B : Type u) (C : Type u) (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKEncodeQuot A B C f g c₀]
    [HasPushoutSVKDecodeEncode A B C f g c₀]
    [HasPushoutSVKEncodeDecodeFull A B C f g c₀] :
    HasPushoutSVKDecodeFullAmalgBijective A B C f g c₀ where
  bijective := by
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ h
      let e :=
        seifertVanKampenFullEquiv (A := A) (B := B) (C := C) (f := f) (g := g) c₀
      calc
        x₁ = e.toFun (e.invFun x₁) := (e.right_inv x₁).symm
        _ = e.toFun (e.invFun x₂) := _root_.congrArg e.toFun h
        _ = x₂ := e.right_inv x₂
    · intro α
      let e :=
        seifertVanKampenFullEquiv (A := A) (B := B) (C := C) (f := f) (g := g) c₀
      refine ⟨e.toFun α, e.left_inv α⟩

/-- Choice-based full SVK equivalence: requires only Prop-level bijectivity of full
decode.  Both sides have one element, as for `seifertVanKampenFullEquiv`. -/
noncomputable def seifertVanKampenFullEquiv_of_decodeFullAmalg_bijective
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKDecodeFullAmalgBijective A B C f g c₀] :
    SimpleEquiv
      (π₁(Pushout A B C f g, Pushout.inl (f c₀)))
      (PushoutFullAmalgamatedFreeProduct (A := A) (B := B) (C := C) (f := f) (g := g) c₀) where
  toFun := by
    classical
    intro α
    exact
      Classical.choose
        ((HasPushoutSVKDecodeFullAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f)
              (g := g) (c₀ := c₀)).2
          α)
  invFun := pushoutDecodeFullAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀
  left_inv := by
    classical
    intro α
    simpa using
      Classical.choose_spec
        ((HasPushoutSVKDecodeFullAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f)
              (g := g) (c₀ := c₀)).2
          α)
  right_inv := by
    classical
    intro x
    have hinj :
        Function.Injective
          (pushoutDecodeFullAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) :=
      (HasPushoutSVKDecodeFullAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f) (g := g)
            (c₀ := c₀)).1
    apply hinj
    simpa using
      Classical.choose_spec
        ((HasPushoutSVKDecodeFullAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f)
              (g := g) (c₀ := c₀)).2
          (pushoutDecodeFullAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x))

/-- Left inverse on words up to amalgamation:
`pushoutDecodeAmalg c₀ (pushoutEncodeAmalg c₀ α) = α`. -/
theorem pushoutDecodeAmalg_encodeAmalg (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKEncodeQuot A B C f g c₀] [HasPushoutSVKDecodeEncode A B C f g c₀]
    (α : π₁(Pushout A B C f g, Pushout.inl (f c₀))) :
    pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀
      (pushoutEncodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀ α) = α := by
  induction α using Quot.ind with
  | _ p =>
    simp only [pushoutEncodeAmalg, pushoutEncodeQuot, pushoutDecodeAmalg,
      AmalgamatedWords.ofWord]
    exact pushoutDecodeEncodeAxiom A B C f g c₀ p

/-- `pushoutDecodeAmalg` is surjective assuming only the `decode ∘ encode` law. -/
theorem pushoutDecodeAmalg_surjective (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKEncodeQuot A B C f g c₀] [HasPushoutSVKDecodeEncode A B C f g c₀] :
    Function.Surjective
      (pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) := by
  intro α
  refine ⟨pushoutEncodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀ α, ?_⟩
  exact pushoutDecodeAmalg_encodeAmalg A B C f g c₀ α

/-- `pushoutEncodeAmalg` is injective assuming only the `decode ∘ encode` law. -/
theorem pushoutEncodeAmalg_injective (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKEncodeQuot A B C f g c₀] [HasPushoutSVKDecodeEncode A B C f g c₀] :
    Function.Injective
      (pushoutEncodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) := by
  -- `decode` is a left inverse of `encode`.
  refine (fun α₁ α₂ h => ?_)
  have h' :=
    _root_.congrArg
      (pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) h
  simpa [pushoutDecodeAmalg_encodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) (c₀ := c₀)]
    using h'

/-- Right inverse on words up to amalgamation:
`pushoutEncodeAmalg c₀ (pushoutDecodeAmalg c₀ x) = x`. -/
theorem pushoutEncodeAmalg_decodeAmalg (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKEncodeQuot A B C f g c₀] [HasPushoutSVKEncodeDecode A B C f g c₀]
    (x :
      AmalgamatedWords (π₁(A, f c₀)) (π₁(B, g c₀)) (π₁(C, c₀))
        (piOneFmap c₀) (piOneGmap c₀)) :
    pushoutEncodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀
        (pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x) =
      x := by
  induction x using Quot.ind with
  | _ w =>
    simp only [pushoutDecodeAmalg, pushoutEncodeAmalg, pushoutEncodeQuot,
      AmalgamatedWords.ofWord]
    apply Quot.sound
    exact pushoutEncodeDecodeAxiom A B C f g c₀ w

/-- `pushoutEncodeAmalg` is surjective assuming only the `encode ∘ decode` law. -/
theorem pushoutEncodeAmalg_surjective (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKEncodeQuot A B C f g c₀] [HasPushoutSVKEncodeDecode A B C f g c₀] :
    Function.Surjective
      (pushoutEncodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) := by
  intro x
  refine ⟨pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x, ?_⟩
  exact pushoutEncodeAmalg_decodeAmalg A B C f g c₀ x

/-- `pushoutDecodeAmalg` is injective assuming only the `encode ∘ decode` law. -/
theorem pushoutDecodeAmalg_injective (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKEncodeQuot A B C f g c₀] [HasPushoutSVKEncodeDecode A B C f g c₀] :
    Function.Injective
      (pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) := by
  refine (fun x₁ x₂ h => ?_)
  have h' :=
    _root_.congrArg
      (pushoutEncodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) h
  simpa [pushoutEncodeAmalg_decodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) (c₀ := c₀)]
    using h'

/-- Prop-level SVK interface: the *decode* map on words up to amalgamation is bijective.

**DEPRECATED**: This class is provably unsatisfiable for all types.
`AmalgEquiv` preserves word length, so `Quot.mk nil` and
`Quot.mk (consLeft 0 nil)` are distinct amalgam classes (word lengths 0 vs 1),
yet both decode to the identity in π₁. Therefore `pushoutDecodeAmalg` is never
injective and the bijectivity requirement cannot be satisfied.

Use `HasPushoutSVKDecodeFullAmalgBijective` instead, which quotients by
`FullAmalgEquiv` (amalgamation + free group reduction), collapsing
`consLeft 0 nil` to `nil`.

See
`PushoutSVKInstances.AmalgamationOnlyObstruction.hasPushoutSVKDecodeAmalgBijective_impossible`
for the formal impossibility proof. -/
-- DEPRECATED: Provably unsatisfiable — AmalgEquiv preserves word length.
class HasPushoutSVKDecodeAmalgBijective (A : Type u) (B : Type u) (C : Type u)
    (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀] : Prop where
  bijective :
    Function.Injective
        (pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) ∧
      Function.Surjective
      (pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀)

noncomputable instance (priority := 200) hasPushoutSVKDecodeAmalgBijective_of_encode
    (A : Type u) (B : Type u) (C : Type u) (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKEncodeQuot A B C f g c₀]
    [HasPushoutSVKDecodeEncode A B C f g c₀]
    [HasPushoutSVKEncodeDecode A B C f g c₀] :
    HasPushoutSVKDecodeAmalgBijective A B C f g c₀ where
  bijective :=
    ⟨pushoutDecodeAmalg_injective (A := A) (B := B) (C := C) (f := f) (g := g) c₀,
      pushoutDecodeAmalg_surjective (A := A) (B := B) (C := C) (f := f) (g := g) c₀⟩

/-- Choice-based equivalence with words up to amalgamation, from Prop-level bijectivity
of decode.
**Vacuous**: `HasPushoutSVKDecodeAmalgBijective` is false for all types. -/
noncomputable def seifertVanKampenEquiv_of_decodeAmalg_bijective
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKDecodeAmalgBijective A B C f g c₀] :
    SimpleEquiv
      (π₁(Pushout A B C f g, Pushout.inl (f c₀)))
      (AmalgamatedWords
        (π₁(A, f c₀))
        (π₁(B, g c₀))
        (π₁(C, c₀))
        (piOneFmap c₀)
        (piOneGmap c₀)) where
  toFun := by
    classical
    intro α
    exact
      Classical.choose
        ((HasPushoutSVKDecodeAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f)
              (g := g) (c₀ := c₀)).2
          α)
  invFun := pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀
  left_inv := by
    classical
    intro α
    simpa using
      Classical.choose_spec
        ((HasPushoutSVKDecodeAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f)
              (g := g) (c₀ := c₀)).2
          α)
  right_inv := by
    classical
    intro x
    -- Use injectivity of decode and the chosen preimage equation.
    have hinj :
        Function.Injective
          (pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) :=
      (HasPushoutSVKDecodeAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f) (g := g)
            (c₀ := c₀)).1
    apply hinj
    simpa using
      Classical.choose_spec
        ((HasPushoutSVKDecodeAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f)
              (g := g) (c₀ := c₀)).2
          (pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x))

private noncomputable def quotRel {α : Sort u} (r : α → α → Prop) (hr : Equivalence r) : Quot r → Quot r → Prop :=
  fun q₁ q₂ =>
    Quot.liftOn q₁
      (fun a₁ =>
        Quot.liftOn q₂
          (fun a₂ => r a₁ a₂)
          (fun a₂ b₂ hab =>
            propext
              ⟨fun ha => Equivalence.trans hr ha hab,
               fun hb => Equivalence.trans hr hb (Equivalence.symm hr hab)⟩))
      (fun a₁ b₁ hab => by
        induction q₂ using Quot.inductionOn with
        | _ a₂ =>
            apply propext
            constructor
            · intro ha
              exact Equivalence.trans hr (Equivalence.symm hr hab) ha
            · intro hb
              exact Equivalence.trans hr hab hb)


private theorem rel_of_quot_mk_eq {α : Sort u} {r : α → α → Prop} (hr : Equivalence r) {a b : α} :
    Quot.mk r a = Quot.mk r b → r a b := by
  intro h
  have hrefl : quotRel r hr (Quot.mk r a) (Quot.mk r a) := by
    simpa [quotRel] using Equivalence.refl hr a
  have hab : quotRel r hr (Quot.mk r a) (Quot.mk r b) := by
    simpa [h] using hrefl
  simpa [quotRel] using hab

private theorem amalgEquiv_equivalence {G₁ G₂ H : Type u} (i₁ : H → G₁) (i₂ : H → G₂) :
    Equivalence (AmalgEquiv i₁ i₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    exact AmalgEquiv.refl w
  · intro w₁ w₂ h
    exact AmalgEquiv.symm h
  · intro w₁ w₂ w₃ h₁ h₂
    exact AmalgEquiv.trans h₁ h₂

/-- Choice-based encode into words up to amalgamation, derived from bijectivity of decode. -/
noncomputable def pushoutEncodeAmalg_of_decodeAmalg_bijective
    (A : Type u) (B : Type u) (C : Type u) (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKDecodeAmalgBijective A B C f g c₀] :
    π₁(Pushout A B C f g, Pushout.inl (f c₀)) →
      AmalgamatedWords
        (π₁(A, f c₀))
        (π₁(B, g c₀))
        (π₁(C, c₀))
        (piOneFmap c₀)
        (piOneGmap c₀) := by
  classical
  intro α
  exact
    Classical.choose
      ((HasPushoutSVKDecodeAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f)
            (g := g) (c₀ := c₀)).2
        α)

/-- Round-trip: decode after the choice-based encode (at amalgam level) gives back the original. -/
theorem pushoutDecodeAmalg_encodeAmalg_of_decodeAmalg_bijective
    (A : Type u) (B : Type u) (C : Type u) (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKDecodeAmalgBijective A B C f g c₀]
    (α : π₁(Pushout A B C f g, Pushout.inl (f c₀))) :
    pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀
        (pushoutEncodeAmalg_of_decodeAmalg_bijective A B C f g c₀ α) =
      α := by
  classical
  simpa [pushoutEncodeAmalg_of_decodeAmalg_bijective] using
    Classical.choose_spec
      ((HasPushoutSVKDecodeAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f)
            (g := g) (c₀ := c₀)).2
        α)

/-- Choice-based encode at word level, derived from bijectivity of `pushoutDecodeAmalg`. -/
noncomputable def pushoutEncodeQuot_of_decodeAmalg_bijective
    (A : Type u) (B : Type u) (C : Type u) (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKDecodeAmalgBijective A B C f g c₀] :
    π₁(Pushout A B C f g, Pushout.inl (f c₀)) →
      PushoutCode A B C f g c₀ := by
  classical
  intro α
  exact
    Classical.choose
      (Quot.exists_rep
        (pushoutEncodeAmalg_of_decodeAmalg_bijective A B C f g c₀ α))

/-- Round-trip: decode after the choice-based word-level encode gives back the original. -/
theorem pushoutDecode_encodeQuot_of_decodeAmalg_bijective
    (A : Type u) (B : Type u) (C : Type u) (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKDecodeAmalgBijective A B C f g c₀]
    (α : π₁(Pushout A B C f g, Pushout.inl (f c₀))) :
    pushoutDecode (A := A) (B := B) (C := C) (f := f) (g := g) c₀
        (pushoutEncodeQuot_of_decodeAmalg_bijective A B C f g c₀ α) =
      α := by
  classical
  let x :
      AmalgamatedWords
        (π₁(A, f c₀))
        (π₁(B, g c₀))
        (π₁(C, c₀))
        (piOneFmap c₀)
        (piOneGmap c₀) :=
    pushoutEncodeAmalg_of_decodeAmalg_bijective A B C f g c₀ α
  have hx :
      pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x = α :=
    pushoutDecodeAmalg_encodeAmalg_of_decodeAmalg_bijective A B C f g c₀ α
  have hw :
      (Quot.mk _ (pushoutEncodeQuot_of_decodeAmalg_bijective A B C f g c₀ α) :
          AmalgamatedWords
            (π₁(A, f c₀))
            (π₁(B, g c₀))
            (π₁(C, c₀))
            (piOneFmap c₀)
            (piOneGmap c₀)) =
        x := by
    simpa [pushoutEncodeQuot_of_decodeAmalg_bijective, x] using
      (Classical.choose_spec (Quot.exists_rep x))
  have h := hx
  rw [← hw] at h
  simpa [pushoutDecodeAmalg] using h

/-- Round-trip: the choice-based word-level encode is an amalgamation representative. -/
theorem pushoutEncodeQuot_decode_of_decodeAmalg_bijective
    (A : Type u) (B : Type u) (C : Type u) (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKDecodeAmalgBijective A B C f g c₀]
    (w : PushoutCode A B C f g c₀) :
    AmalgEquiv (piOneFmap c₀) (piOneGmap c₀)
      (pushoutEncodeQuot_of_decodeAmalg_bijective A B C f g c₀
          (pushoutDecode (A := A) (B := B) (C := C) (f := f) (g := g) c₀ w))
      w := by
  classical
  let α : π₁(Pushout A B C f g, Pushout.inl (f c₀)) :=
    pushoutDecode (A := A) (B := B) (C := C) (f := f) (g := g) c₀ w
  let x :
      AmalgamatedWords
        (π₁(A, f c₀))
        (π₁(B, g c₀))
        (π₁(C, c₀))
        (piOneFmap c₀)
        (piOneGmap c₀) :=
    pushoutEncodeAmalg_of_decodeAmalg_bijective A B C f g c₀ α
  let w' : PushoutCode A B C f g c₀ :=
    pushoutEncodeQuot_of_decodeAmalg_bijective A B C f g c₀ α
  have hw' :
      (Quot.mk _ w' :
          AmalgamatedWords
            (π₁(A, f c₀))
            (π₁(B, g c₀))
            (π₁(C, c₀))
            (piOneFmap c₀)
            (piOneGmap c₀)) =
        x := by
    simpa [pushoutEncodeQuot_of_decodeAmalg_bijective, w', x] using
      (Classical.choose_spec (Quot.exists_rep x))
  have hx :
      pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀ x = α :=
    pushoutDecodeAmalg_encodeAmalg_of_decodeAmalg_bijective A B C f g c₀ α
  have hx0 :
      pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀ (Quot.mk _ w) = α := by
    simp [pushoutDecodeAmalg, α]
  have hinj :
      Function.Injective
        (pushoutDecodeAmalg (A := A) (B := B) (C := C) (f := f) (g := g) c₀) :=
    (HasPushoutSVKDecodeAmalgBijective.bijective (A := A) (B := B) (C := C) (f := f) (g := g)
          (c₀ := c₀)).1
  have hxEq :
      x =
        (Quot.mk _ w :
          AmalgamatedWords
            (π₁(A, f c₀))
            (π₁(B, g c₀))
            (π₁(C, c₀))
            (piOneFmap c₀)
            (piOneGmap c₀)) := by
    apply hinj
    exact hx.trans hx0.symm
  have hquot :
      (Quot.mk _ w' :
          AmalgamatedWords
            (π₁(A, f c₀))
            (π₁(B, g c₀))
            (π₁(C, c₀))
            (piOneFmap c₀)
            (piOneGmap c₀)) =
        Quot.mk _ w :=
    hw'.trans hxEq
  exact
    rel_of_quot_mk_eq
      (r := AmalgEquiv (piOneFmap c₀) (piOneGmap c₀))
      (hr := amalgEquiv_equivalence (piOneFmap c₀) (piOneGmap c₀))
      hquot

/-- Recover the full SVK encode/decode package from Prop-level bijectivity of decode. -/
@[instance_reducible]
noncomputable def hasPushoutSVKEncodeData_of_decodeAmalg_bijective
    (A : Type u) (B : Type u) (C : Type u) (f : C → A) (g : C → B) (c₀ : C)
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKDecodeAmalgBijective A B C f g c₀] :
    HasPushoutSVKEncodeData A B C f g c₀ where
  encodeQuot := pushoutEncodeQuot_of_decodeAmalg_bijective A B C f g c₀
  decode_encode := by
    intro p
    simpa using
      pushoutDecode_encodeQuot_of_decodeAmalg_bijective A B C f g c₀ (Quot.mk _ p)
  encode_decode := by
    intro w
    simpa using pushoutEncodeQuot_decode_of_decodeAmalg_bijective A B C f g c₀ w

/-- Pushout equivalence for the genuine quotient, without free reduction.
**Vacuous**: `HasPushoutSVKEncodeDecode` is false for all types, by
`PushoutSVKInstances.AmalgamationOnlyObstruction.hasPushoutSVKEncodeDecode_impossible`.
The Seifert-van Kampen theorem with content is
`PresentedSeifertVanKampen.presentedSeifertVanKampenEquiv`. -/
noncomputable def seifertVanKampenEquiv
    [HasGlueNaturalLoopRwEq (A := A) (B := B) (C := C) (f := f) (g := g) c₀]
    [HasPushoutSVKEncodeQuot A B C f g c₀]
    [HasPushoutSVKDecodeEncode A B C f g c₀]
    [HasPushoutSVKEncodeDecode A B C f g c₀] :
    SimpleEquiv
      (π₁(Pushout A B C f g, Pushout.inl (f c₀)))
      (AmalgamatedWords
        (π₁(A, f c₀))
        (π₁(B, g c₀))
        (π₁(C, c₀))
        (piOneFmap c₀)
        (piOneGmap c₀)) where
  toFun := pushoutEncodeAmalg c₀
  invFun := pushoutDecodeAmalg c₀
  left_inv := by
    intro α
    induction α using Quot.ind with
    | _ p =>
      simp only [pushoutEncodeAmalg, pushoutEncodeQuot, pushoutDecodeAmalg,
                 AmalgamatedWords.ofWord]
      exact pushoutDecodeEncodeAxiom A B C f g c₀ p
  right_inv := by
    intro x
    induction x using Quot.ind with
    | _ w =>
      simp only [pushoutDecodeAmalg, pushoutEncodeAmalg, pushoutEncodeQuot,
                 AmalgamatedWords.ofWord]
      apply Quot.sound
      exact pushoutEncodeDecodeAxiom A B C f g c₀ w

end SVK

/-! ## Special Case: Wedge Sum (Free Product)

When C is a point, the amalgamated free product of groups is the ordinary free
product, since π₁(pt) is trivial.  As above, `π₁` is the quotient `PathRwQuot`, and the
interfaces of this section ask for a bijection with unreduced words, which is
impossible.
-/

section WedgeSVK

variable {A : Type u} {B : Type u}
variable (a₀ : A) (b₀ : B)

/-! ### Wedge Sum Fundamental Group

Classically, the fundamental group of the wedge sum A ∨ B is the free product
π₁(A) * π₁(B).  The encode-decode method has three parts:

1. **Decode**: Convert a word in π₁(A) and π₁(B) to a loop in A ∨ B
2. **Encode**: Extract the word structure from a loop in A ∨ B
3. **Round-trip**: Show encode ∘ decode and decode ∘ encode are identity

Only the decode map is constructed here.  Decoding is not injective on words
(`wedgeFreeProductDecode_not_injective` in `PushoutSVKInstances.lean`), so part 3
cannot hold for words without the group laws.
-/

/-- The code type for wedge loops at the π₁ level: unreduced words of loop classes,
not the free product of the two groups. -/
abbrev WedgeFreeProductCode : Type u :=
  FreeProductWord (π₁(A, a₀)) (π₁(B, b₀))

/-- Decode: Map a word to a fundamental group element of the wedge.
Each π₁ element is sent to its image in π₁(Wedge). -/
noncomputable def wedgeFreeProductDecode :
    WedgeFreeProductCode a₀ b₀ → π₁(Wedge A B a₀ b₀, Wedge.basepoint)
  | .nil => Quot.mk _ (Path.refl _)
  | .consLeft α rest =>
      -- α : π₁(A, a₀), map α to π₁(Wedge) via inl, then multiply with rest
       let αInWedge : π₁(Wedge A B a₀ b₀, Wedge.basepoint) :=
         Quot.lift
          (fun p => Quot.mk _ (Pushout.inlPath p))
          (fun _ _ hp =>
            Quot.sound (rweqProp_of_rweq (rweq_congrArg_of_rweq Pushout.inl (rweq_of_rweqProp hp))))
          α
       piOneMul αInWedge (wedgeFreeProductDecode rest)
  | .consRight β rest =>
      -- β : π₁(B, b₀), wrap with glue path: glue ⋅ inrPath ⋅ glue⁻¹ ⋅ rest
        let βInWedge : π₁(Wedge A B a₀ b₀, Wedge.basepoint) :=
          Quot.lift
           (fun p => Quot.mk _ (Path.trans
               (Wedge.glue (A := A) (B := B) (a₀ := a₀) (b₀ := b₀))
               (Path.trans (Pushout.inrPath p)
                 (Path.symm (Wedge.glue (A := A) (B := B) (a₀ := a₀) (b₀ := b₀))))))
          (fun _ _ hp => Quot.sound (rweqProp_of_rweq (
            rweq_trans_congr_right _ (rweq_trans_congr_left _
              (rweq_congrArg_of_rweq Pushout.inr (rweq_of_rweqProp hp))))))
           β
       piOneMul βInWedge (wedgeFreeProductDecode rest)

/-- Prop-level wedge interface: the *decode* map from unreduced words is bijective.

This would allow constructing an `encode` map by classical choice.  It has no
instances: the empty word and the word with one identity letter decode to the
same class.  See
`PushoutSVKInstances.AmalgamationOnlyObstruction.hasWedgeSVKDecodeBijective_impossible`. -/
-- DEPRECATED: Provably unsatisfiable — nil vs consLeft(0,nil) obstruction.
class HasWedgeSVKDecodeBijective (A : Type u) (B : Type u) (a₀ : A) (b₀ : B) : Prop where
  bijective :
    Function.Injective (wedgeFreeProductDecode (A := A) (B := B) a₀ b₀) ∧
      Function.Surjective (wedgeFreeProductDecode (A := A) (B := B) a₀ b₀)

/-- Choice-based wedge equivalence from Prop-level bijectivity of decode.
**Vacuous**: `HasWedgeSVKDecodeBijective` has no instances. -/
noncomputable def wedgeFundamentalGroupEquiv_of_decode_bijective
    [HasWedgeSVKDecodeBijective A B a₀ b₀] :
    SimpleEquiv
      (π₁(Wedge A B a₀ b₀, Wedge.basepoint))
      (WedgeFreeProductCode (A := A) (B := B) a₀ b₀) where
  toFun := by
    classical
    intro α
    exact
      Classical.choose
        ((HasWedgeSVKDecodeBijective.bijective (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)).2
          α)
  invFun := wedgeFreeProductDecode (A := A) (B := B) a₀ b₀
  left_inv := by
    classical
    intro α
    simpa using
      Classical.choose_spec
        ((HasWedgeSVKDecodeBijective.bijective (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)).2
          α)
  right_inv := by
    classical
    intro w
    have hinj :
        Function.Injective (wedgeFreeProductDecode (A := A) (B := B) a₀ b₀) :=
      (HasWedgeSVKDecodeBijective.bijective (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)).1
    apply hinj
    simpa using
      Classical.choose_spec
        ((HasWedgeSVKDecodeBijective.bijective (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)).2
          (wedgeFreeProductDecode (A := A) (B := B) a₀ b₀ w))

/-- The decode map respects concatenation of words.
This follows from the associativity of path composition (rweq_tt) and the
identity law (rweq_cmpA_refl_left). -/
theorem wedgeFreeProductDecode_concat (w₁ w₂ : WedgeFreeProductCode a₀ b₀) :
    wedgeFreeProductDecode a₀ b₀ (FreeProductWord.concat w₁ w₂) =
    piOneMul (wedgeFreeProductDecode a₀ b₀ w₁) (wedgeFreeProductDecode a₀ b₀ w₂) := by
  induction w₁ with
  | nil =>
      -- concat nil w₂ = w₂, decode nil = Quot.mk _ (refl _)
      -- Need: decode w₂ = piOneMul (Quot.mk _ refl) (decode w₂)
      simp only [FreeProductWord.concat, wedgeFreeProductDecode]
      exact (piOneMul_refl_left _).symm
  | consLeft α rest ih =>
      -- concat (consLeft α rest) w₂ = consLeft α (concat rest w₂)
      -- decode(consLeft α (concat rest w₂)) = piOneMul αInWedge (decode(concat rest w₂))
      -- By ih: decode(concat rest w₂) = piOneMul (decode rest) (decode w₂)
      -- So decode(consLeft α (concat rest w₂)) = piOneMul αInWedge (piOneMul (decode rest) (decode w₂))
      -- By associativity: = piOneMul (piOneMul αInWedge (decode rest)) (decode w₂)
      --                  = piOneMul (decode(consLeft α rest)) (decode w₂)
      simp only [FreeProductWord.concat, wedgeFreeProductDecode]
      rw [ih]
      exact (piOneMul_assoc _ _ _).symm
  | consRight β rest ih =>
      -- Same pattern: use ih and associativity
      simp only [FreeProductWord.concat, wedgeFreeProductDecode]
      rw [ih]
      exact (piOneMul_assoc _ _ _).symm

/-! Encode function for wedge loops.

The encode function extracts word structure from a loop. The key insight is that
any loop at the basepoint is RwEq-equivalent to one built from:
- Paths within inl(A) → left letters
- Glue-inrPath-glue⁻¹ sequences → right letters

Since we work with π₁ (quotient by RwEq), encode only needs to be well-defined
on equivalence classes, which follows from RwEq implying equal underlying equality.

**Implementation**: We define encode directly using the property that RwEq-equivalent
paths have equal underlying equality (p.toEq = q.toEq), so any reasonable encoding
function is well-defined on the quotient.

 The actual word extraction would normally use a code family. In this codebase we
 expose the missing encode direction for wedge sums via the explicit typeclass
`WedgeSVKInstances.HasWedgeSVKEncodeData` (see the `WedgeEncodeAPI` re-export near
the end of this file). -/

/-- `wedgeFreeProductDecode` is `pushoutDecode` specialised to `PUnit'`. -/
theorem wedgeFreeProductDecode_eq_pushoutDecode (a₀ : A) (b₀ : B) :
    wedgeFreeProductDecode (A := A) (B := B) a₀ b₀ =
      pushoutDecode (A := A) (B := B) (C := PUnit')
        (f := fun _ : PUnit' => a₀)
        (g := fun _ : PUnit' => b₀)
        PUnit'.unit := by
  funext w
  induction w with
  | nil => rfl
  | consLeft α rest ih =>
      simp [wedgeFreeProductDecode, pushoutDecode_consLeft, pushoutPiOneInl, ih,
        Wedge.inl, Wedge.basepoint, Wedge.wedgeBasepoint]
  | consRight β rest ih =>
      simp [wedgeFreeProductDecode, pushoutDecode_consRight, pushoutPiOneInr, ih,
        Wedge.inl, Wedge.inr, Wedge.glue, Wedge.basepoint, Wedge.wedgeBasepoint]

/-! Decode after encode gives back the original loop (at π₁ level).

This is the key round-trip property: encoding a loop extracts its word structure,
and decoding that word reconstructs a loop in the same equivalence class.

In the code family approach, this follows from:
1. Transport along refl is identity
2. Transport along inlPath α corresponds to prepending a left letter
3. Transport along glue sequences corresponds to prepending a right letter
4. decode reverses these operations exactly -/
-- (The round-trip property is re-stated later as `wedgeDecodeEncodeAxiom`,
-- now under the minimal wedge-specific assumptions.)

/-! Classically, the fundamental group of a wedge sum is the free product.

This is the simplest case of SVK, where the gluing space is a point.  It is
proved for presented loops in `PresentedSeifertVanKampen.lean`; the interface
`HasWedgeSVKDecodeBijective` above cannot be satisfied. -/

end WedgeSVK


/-! ## SVK Interfaces for Wedge Sums

The typeclasses of the general case, restated for wedge sums (C = PUnit'), and the
instances that derive one from another.  `HasWedgeSVKEncodeDecode` and
`HasWedgeSVKEncodeData` have no instances at all, so everything that assumes them is
vacuous.
-/

namespace WedgeSVKInstances

variable {A : Type u} {B : Type u} (a₀ : A) (b₀ : B)

/-- An encode map for wedge sums, as an explicit assumption.  This is any function from
loop classes to words; the round-trip conditions are the classes below. -/
class HasWedgeSVKEncodeQuot (A : Type u) (B : Type u) (a₀ : A) (b₀ : B) : Type u where
  /-- Encode at the quotient level: π₁(Wedge) → FreeProductWord. -/
  encodeQuot :
      π₁(Wedge A B a₀ b₀, Wedge.basepoint) →
      FreeProductWord (π₁(A, a₀)) (π₁(B, b₀))

/-- Encode at the quotient level (from `HasWedgeSVKEncodeQuot`). -/
noncomputable def wedgeEncodeQuotPrim [HasWedgeSVKEncodeQuot A B a₀ b₀] :
    π₁(Wedge A B a₀ b₀, Wedge.basepoint) →
    FreeProductWord (π₁(A, a₀)) (π₁(B, b₀)) :=
  HasWedgeSVKEncodeQuot.encodeQuot (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)

/-- Round-trip law: `decode ∘ encode = id` (at π₁ level). -/
class HasWedgeSVKDecodeEncode (A : Type u) (B : Type u) (a₀ : A) (b₀ : B)
    [HasWedgeSVKEncodeQuot A B a₀ b₀] : Prop where
  decode_encode :
    ∀ p : LoopSpace (Wedge A B a₀ b₀) Wedge.basepoint,
      pushoutDecode (A := A) (B := B) (C := PUnit')
          (f := fun _ => a₀) (g := fun _ => b₀) PUnit'.unit
          (wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀ (Quot.mk _ p)) = Quot.mk _ p

/-- Round-trip law: `encode ∘ decode = id` on words (wedge case).

**DEPRECATED**: This class is provably unsatisfiable for all types.
The strict word-level round-trip `encodeQuot (pushoutDecode w) = w` requires
`pushoutDecode` to be injective on raw `FreeProductWord`s, but `nil` and
`consLeft 0 nil` both decode to the identity in π₁ while being structurally
distinct words. Therefore no `encodeQuot` can return `nil` for one and
`consLeft 0 nil` for the other.

Use the general-pushout `HasPushoutSVKEncodeDecodeFull` interface instead,
which uses `FullAmalgEquiv`.

See
`PushoutSVKInstances.AmalgamationOnlyObstruction.hasPushoutSVKEncodeDecode_impossible`
for the formal obstruction after specializing the pushout to `PUnit'`. -/
-- DEPRECATED: Provably unsatisfiable — nil vs consLeft(0,nil) obstruction.
class HasWedgeSVKEncodeDecode (A : Type u) (B : Type u) (a₀ : A) (b₀ : B)
    [HasWedgeSVKEncodeQuot A B a₀ b₀] : Prop where
  encode_decode :
    ∀ w : FreeProductWord (π₁(A, a₀)) (π₁(B, b₀)),
      wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀
          (pushoutDecode (A := A) (B := B) (C := PUnit')
            (f := fun _ => a₀) (g := fun _ => b₀) PUnit'.unit w) = w

/-- Full encode/decode data for wedge sums (both round-trip laws).

**Vacuous**: the field `encode_decode` is false for all types, by
`PushoutSVKInstances.AmalgamationOnlyObstruction.hasWedgeSVKEncodeData_impossible`. -/
-- DEPRECATED: Contains impossible field (encode_decode); see HasWedgeSVKEncodeDecode.
class HasWedgeSVKEncodeData (A : Type u) (B : Type u) (a₀ : A) (b₀ : B) : Type u extends
    HasWedgeSVKEncodeQuot A B a₀ b₀ where
  /-- `decode ∘ encode = id` on loop representatives (hence on π₁). -/
  decode_encode :
      ∀ p : LoopSpace (Wedge A B a₀ b₀) Wedge.basepoint,
        pushoutDecode (A := A) (B := B) (C := PUnit')
          (f := fun _ => a₀) (g := fun _ => b₀) PUnit'.unit
          (encodeQuot (Quot.mk _ p)) = Quot.mk _ p

  /-- `encode ∘ decode = id` as an equality on words (wedge case). -/
  encode_decode :
      ∀ w : FreeProductWord (π₁(A, a₀)) (π₁(B, b₀)),
        encodeQuot
          (pushoutDecode (A := A) (B := B) (C := PUnit')
            (f := fun _ => a₀) (g := fun _ => b₀) PUnit'.unit w) = w

noncomputable instance (priority := 100) hasWedgeSVKDecodeEncode_of_encodeData
    (A : Type u) (B : Type u) (a₀ : A) (b₀ : B) [HasWedgeSVKEncodeData A B a₀ b₀] :
    HasWedgeSVKDecodeEncode A B a₀ b₀ where
  decode_encode :=
    HasWedgeSVKEncodeData.decode_encode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)

noncomputable instance (priority := 100) hasWedgeSVKEncodeDecode_of_encodeData
    (A : Type u) (B : Type u) (a₀ : A) (b₀ : B) [HasWedgeSVKEncodeData A B a₀ b₀] :
    HasWedgeSVKEncodeDecode A B a₀ b₀ where
  encode_decode :=
    HasWedgeSVKEncodeData.encode_decode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)

/-- `decode ∘ encode = id` on loop representatives (from `HasWedgeSVKEncodeData`). -/
theorem wedgeDecodeEncodePrim
    [HasWedgeSVKEncodeQuot A B a₀ b₀] [HasWedgeSVKDecodeEncode A B a₀ b₀]
    (p : LoopSpace (Wedge A B a₀ b₀) Wedge.basepoint) :
    pushoutDecode (A := A) (B := B) (C := PUnit')
      (f := fun _ => a₀) (g := fun _ => b₀) PUnit'.unit
      (wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀ (Quot.mk _ p)) = Quot.mk _ p :=
  HasWedgeSVKDecodeEncode.decode_encode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀) p

/-- `encode ∘ decode = id` on words (from `HasWedgeSVKEncodeData`). -/
theorem wedgeEncodeDecodeQuotPrim
    [HasWedgeSVKEncodeQuot A B a₀ b₀] [HasWedgeSVKEncodeDecode A B a₀ b₀]
    (w : FreeProductWord (π₁(A, a₀)) (π₁(B, b₀))) :
    wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀
      (pushoutDecode (A := A) (B := B) (C := PUnit')
        (f := fun _ => a₀) (g := fun _ => b₀) PUnit'.unit w) = w :=
  HasWedgeSVKEncodeDecode.encode_decode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀) w

/-- Wedge decode is bijective, derived from the explicit wedge encode/decode assumptions. -/
noncomputable instance (priority := 200) instHasWedgeSVKDecodeBijective_of_encode
    [HasWedgeSVKEncodeQuot A B a₀ b₀]
    [HasWedgeSVKDecodeEncode A B a₀ b₀]
    [HasWedgeSVKEncodeDecode A B a₀ b₀] :
    HasWedgeSVKDecodeBijective A B a₀ b₀ where
  bijective := by
    refine ⟨?_, ?_⟩
    · intro w₁ w₂ h
      have h' :=
        _root_.congrArg (wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀) h
      have hw₁ :
          wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀ (wedgeFreeProductDecode a₀ b₀ w₁) = w₁ := by
        simpa [wedgeFreeProductDecode_eq_pushoutDecode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)]
          using wedgeEncodeDecodeQuotPrim (A := A) (B := B) (a₀ := a₀) (b₀ := b₀) w₁
      have hw₂ :
          wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀ (wedgeFreeProductDecode a₀ b₀ w₂) = w₂ := by
        simpa [wedgeFreeProductDecode_eq_pushoutDecode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)]
          using wedgeEncodeDecodeQuotPrim (A := A) (B := B) (a₀ := a₀) (b₀ := b₀) w₂
      simpa [hw₁, hw₂] using h'
    · intro α
      induction α using Quot.ind with
      | _ p =>
        refine ⟨wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀ (Quot.mk _ p), ?_⟩
        rw [wedgeFreeProductDecode_eq_pushoutDecode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)]
        exact wedgeDecodeEncodePrim (A := A) (B := B) (a₀ := a₀) (b₀ := b₀) p

/-- AmalgEquiv version of wedgeEncodeDecodeQuotPrim for HasPushoutSVKEncodeData. -/
theorem wedgeEncodeDecodeQuotPrim_amalg
    [HasWedgeSVKEncodeQuot A B a₀ b₀] [HasWedgeSVKEncodeDecode A B a₀ b₀]
    (w : FreeProductWord (π₁(A, a₀)) (π₁(B, b₀))) :
    AmalgEquiv
      (piOneFmap (A := A) (C := PUnit') (f := fun _ => a₀) PUnit'.unit)
      (piOneGmap (B := B) (C := PUnit') (g := fun _ => b₀) PUnit'.unit)
      (wedgeEncodeQuotPrim a₀ b₀
        (pushoutDecode (A := A) (B := B) (C := PUnit')
          (f := fun _ => a₀) (g := fun _ => b₀) PUnit'.unit w))
      w := by
  rw [wedgeEncodeDecodeQuotPrim]
  exact AmalgEquiv.refl w

/-- `HasPushoutSVKEncodeData` for wedge sums, from `HasWedgeSVKEncodeData`.  Neither
class has an instance without hypotheses, since both are false for all types. -/
noncomputable instance hasPushoutSVKEncodeData [HasWedgeSVKEncodeData A B a₀ b₀] :
    HasPushoutSVKEncodeData A B PUnit'
      (fun _ => a₀) (fun _ => b₀) PUnit'.unit where
  encodeQuot := wedgeEncodeQuotPrim a₀ b₀
  decode_encode := fun p => by
    simp only [wedgeEncodeQuotPrim]
    exact wedgeDecodeEncodePrim a₀ b₀ p
  encode_decode := fun w => wedgeEncodeDecodeQuotPrim_amalg a₀ b₀ w

/- The wedge equivalence is obtained directly from
`wedgeFundamentalGroupEquiv_of_decode_bijective` or the wedge encode/decode
assumptions; no wrapper instance is needed. -/
end WedgeSVKInstances

/-! ## Wedge Encode API (minimal assumptions)

The legacy wedge-encode helpers in the `WedgeSVK` section used the generic
`HasPushoutSVKEncodeData` specialization to `PUnit'`. Now that wedge encoding is
packaged explicitly as `WedgeSVKInstances.HasWedgeSVKEncodeData`, we provide a
small API that depends only on this wedge-specific class.  That class is false for all
types, so these declarations never apply.
-/

section WedgeEncodeAPI

variable {A : Type u} {B : Type u} (a₀ : A) (b₀ : B)

/-- Encode on loop representatives, using the wedge-specific encode data. -/
noncomputable def wedgeEncodeAxiom (A : Type u) (B : Type u) (a₀ : A) (b₀ : B)
    [WedgeSVKInstances.HasWedgeSVKEncodeData A B a₀ b₀] :
    LoopSpace (Wedge A B a₀ b₀) Wedge.basepoint →
      FreeProductWord (π₁(A, a₀)) (π₁(B, b₀)) :=
  fun p =>
    WedgeSVKInstances.wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀ (Quot.mk _ p)

/-- Encode respects RwEq (as it factors through π₁). -/
noncomputable def wedgeEncodeAxiom_respects_rweq (A : Type u) (B : Type u) (a₀ : A) (b₀ : B)
    [WedgeSVKInstances.HasWedgeSVKEncodeData A B a₀ b₀]
    {p q : LoopSpace (Wedge A B a₀ b₀) Wedge.basepoint}
    (h : RwEq p q) :
    wedgeEncodeAxiom A B a₀ b₀ p = wedgeEncodeAxiom A B a₀ b₀ q := by
  unfold wedgeEncodeAxiom
  exact
    _root_.congrArg (WedgeSVKInstances.wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀)
      (Quot.sound h)

/-- Encode at the quotient level: π₁(Wedge) → FreeProductWord. -/
noncomputable def wedgeEncodeQuot
    [WedgeSVKInstances.HasWedgeSVKEncodeData A B a₀ b₀] :
    π₁(Wedge A B a₀ b₀, Wedge.basepoint) → WedgeFreeProductCode a₀ b₀ :=
  WedgeSVKInstances.wedgeEncodeQuotPrim (A := A) (B := B) a₀ b₀

/-- Computation rule for `wedgeEncodeQuot` on representatives. -/
@[simp] theorem wedgeEncodeQuot_mk
    [WedgeSVKInstances.HasWedgeSVKEncodeData A B a₀ b₀]
    (p : LoopSpace (Wedge A B a₀ b₀) Wedge.basepoint) :
    wedgeEncodeQuot (A := A) (B := B) a₀ b₀ (Quot.mk _ p) =
      wedgeEncodeAxiom A B a₀ b₀ p :=
  rfl

/-- Decode after encode gives back the original loop (at π₁ level). -/
theorem wedgeDecodeEncodeAxiom (A : Type u) (B : Type u) (a₀ : A) (b₀ : B)
    [WedgeSVKInstances.HasWedgeSVKEncodeData A B a₀ b₀]
    (p : LoopSpace (Wedge A B a₀ b₀) Wedge.basepoint) :
    wedgeFreeProductDecode a₀ b₀ (wedgeEncodeAxiom A B a₀ b₀ p) = Quot.mk _ p := by
  -- Reduce to the corresponding statement phrased with `pushoutDecode`.
  rw [wedgeFreeProductDecode_eq_pushoutDecode (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)]
  exact
    WedgeSVKInstances.wedgeDecodeEncodePrim (A := A) (B := B) a₀ b₀ p

end WedgeEncodeAPI

/-! ## Summary

**Words and their quotients.**

1. `FreeProductWord`: unreduced words with letters in two types, with `concat`,
   `inverse` and `length`.  `isReduced` says that the sides alternate.
2. `AmalgamatedWords`: words up to `i₁ h = i₂ h` alone.  It is a monoid, and
   `one_ne_inl` and `mul_inv_eq_one_iff` show that it is not a group.
3. `FullAmalgamatedFreeProduct`: words up to `i₁ h = i₂ h` and the group laws of the
   factors.  This is the amalgamated free product of groups: the group laws are
   `mul_assoc'`, `one_mul'`, `mul_one'`, `mul_inv_cancel` and `inv_mul_cancel`, and the
   universal property is `lift`, `lift_mul`, `lift_inl`, `lift_inr` and `lift_unique`.
4. `GeneratorWord`, with `OneGeneratorWord` and `TwoGeneratorWord`: unreduced words in
   generators and their inverses.  The free group is the quotient `FreeGroupOn`, and
   `OneGeneratorWord.freeGroupOnUnitEquivInt` identifies the one on one generator with `ℤ`.

**Decoding.**  `wedgeDecode`, `wedgeFreeProductDecode` and `pushoutDecode` turn a word
into a loop, and `piOneInl` and `piOneInr` are the maps induced by the injections.
`pushoutDecodeAmalg` and `pushoutDecodeFullAmalg` descend to the two quotients.

**Equivalences for `PathRwQuot`.**  None of these computes a nontrivial group.

- Vacuous, because their hypotheses are false for all types: `seifertVanKampenEquiv`
  (`HasPushoutSVKEncodeDecode`), `seifertVanKampenEquiv_of_decodeAmalg_bijective`
  (`HasPushoutSVKDecodeAmalgBijective`) and
  `wedgeFundamentalGroupEquiv_of_decode_bijective` (`HasWedgeSVKDecodeBijective`).
  Everything that assumes `HasPushoutSVKEncodeData` or `HasWedgeSVKEncodeData` is
  vacuous too.  `PushoutSVKInstances.AmalgamationOnlyObstruction` has the proofs.
- Between types with one element: `seifertVanKampenFullEquiv` and
  `seifertVanKampenFullEquiv_of_decodeFullAmalg_bijective`.
  `PushoutSVKInstances.CollapsedFullTarget` has the proof.
- True by the definition of its relation: `WedgeProvenance.wedgeProvenanceEquiv`.

The Seifert-van Kampen theorem with nontrivial groups is
`PresentedSeifertVanKampen.presentedSeifertVanKampenEquiv`, whose target is
`FullAmalgamatedFreeProduct`.
-/

/-! ## Former names

The declarations of `AmalgamatedWords` and `OneGeneratorWord` under the former names of the
two namespaces.  Those of the types themselves stand next to the types. -/

@[deprecated AmalgamatedWords.ofWord (since := "2026-12-23"), reducible]
alias AmalgamatedFreeProduct.ofWord := AmalgamatedWords.ofWord
@[deprecated AmalgamatedWords.one (since := "2026-12-23"), reducible]
alias AmalgamatedFreeProduct.one := AmalgamatedWords.one
@[deprecated AmalgamatedWords.inl (since := "2026-12-23"), reducible]
alias AmalgamatedFreeProduct.inl := AmalgamatedWords.inl
@[deprecated AmalgamatedWords.inr (since := "2026-12-23"), reducible]
alias AmalgamatedFreeProduct.inr := AmalgamatedWords.inr
@[deprecated AmalgamatedWords.amalgamate (since := "2026-12-23")]
alias AmalgamatedFreeProduct.amalgamate := AmalgamatedWords.amalgamate
@[deprecated AmalgamatedWords.mulWord (since := "2026-12-23"), reducible]
alias AmalgamatedFreeProduct.mulWord := AmalgamatedWords.mulWord
@[deprecated AmalgamatedWords.concat_respects_left (since := "2026-12-23")]
alias AmalgamatedFreeProduct.concat_respects_left := AmalgamatedWords.concat_respects_left
@[deprecated AmalgamatedWords.concat_respects_right (since := "2026-12-23")]
alias AmalgamatedFreeProduct.concat_respects_right := AmalgamatedWords.concat_respects_right
@[deprecated AmalgamatedWords.mulWordRight (since := "2026-12-23"), reducible]
alias AmalgamatedFreeProduct.mulWordRight := AmalgamatedWords.mulWordRight
@[deprecated AmalgamatedWords.mul (since := "2026-12-23"), reducible]
alias AmalgamatedFreeProduct.mul := AmalgamatedWords.mul
@[deprecated AmalgamatedWords.one_mul' (since := "2026-12-23")]
alias AmalgamatedFreeProduct.one_mul' := AmalgamatedWords.one_mul'
@[deprecated AmalgamatedWords.mul_one' (since := "2026-12-23")]
alias AmalgamatedFreeProduct.mul_one' := AmalgamatedWords.mul_one'
@[deprecated AmalgamatedWords.mul_assoc' (since := "2026-12-23")]
alias AmalgamatedFreeProduct.mul_assoc' := AmalgamatedWords.mul_assoc'
@[deprecated AmalgamatedWords.inverse_respects_amalg (since := "2026-12-23")]
alias AmalgamatedFreeProduct.inverse_respects_amalg := AmalgamatedWords.inverse_respects_amalg
@[deprecated AmalgamatedWords.inv (since := "2026-12-23"), reducible]
alias AmalgamatedFreeProduct.inv := AmalgamatedWords.inv
@[deprecated AmalgamatedWords.inv_one (since := "2026-12-23")]
alias AmalgamatedFreeProduct.inv_one := AmalgamatedWords.inv_one
@[deprecated AmalgamatedWords.inv_mul (since := "2026-12-23")]
alias AmalgamatedFreeProduct.inv_mul := AmalgamatedWords.inv_mul
@[deprecated AmalgamatedWords.length (since := "2026-12-23"), reducible]
alias AmalgamatedFreeProduct.length := AmalgamatedWords.length
@[deprecated AmalgamatedWords.length_one (since := "2026-12-23")]
alias AmalgamatedFreeProduct.length_one := AmalgamatedWords.length_one
@[deprecated AmalgamatedWords.length_inl (since := "2026-12-23")]
alias AmalgamatedFreeProduct.length_inl := AmalgamatedWords.length_inl
@[deprecated AmalgamatedWords.length_inr (since := "2026-12-23")]
alias AmalgamatedFreeProduct.length_inr := AmalgamatedWords.length_inr
@[deprecated AmalgamatedWords.length_mul (since := "2026-12-23")]
alias AmalgamatedFreeProduct.length_mul := AmalgamatedWords.length_mul
@[deprecated AmalgamatedWords.length_eq_zero_iff (since := "2026-12-23")]
alias AmalgamatedFreeProduct.length_eq_zero_iff := AmalgamatedWords.length_eq_zero_iff
@[deprecated AmalgamatedWords.one_ne_inl (since := "2026-12-23")]
alias AmalgamatedFreeProduct.one_ne_inl := AmalgamatedWords.one_ne_inl
@[deprecated AmalgamatedWords.one_ne_inr (since := "2026-12-23")]
alias AmalgamatedFreeProduct.one_ne_inr := AmalgamatedWords.one_ne_inr
@[deprecated AmalgamatedWords.eq_one_of_mul_eq_one (since := "2026-12-23")]
alias AmalgamatedFreeProduct.eq_one_of_mul_eq_one := AmalgamatedWords.eq_one_of_mul_eq_one
@[deprecated AmalgamatedWords.mul_inv_eq_one_iff (since := "2026-12-23")]
alias AmalgamatedFreeProduct.mul_inv_eq_one_iff := AmalgamatedWords.mul_inv_eq_one_iff
@[deprecated AmalgamatedWords.toFull (since := "2026-12-23"), reducible]
alias AmalgamatedFreeProduct.toFull := AmalgamatedWords.toFull
@[deprecated AmalgamatedWords.toFull_surjective (since := "2026-12-23")]
alias AmalgamatedFreeProduct.toFull_surjective := AmalgamatedWords.toFull_surjective
@[deprecated AmalgamatedWords.toFull_not_injective (since := "2026-12-23")]
alias AmalgamatedFreeProduct.toFull_not_injective := AmalgamatedWords.toFull_not_injective

@[deprecated OneGeneratorWord.toInt (since := "2026-12-23"), reducible]
alias FreeGroupOne.toInt := OneGeneratorWord.toInt
@[deprecated OneGeneratorWord.ofNat (since := "2026-12-23"), reducible]
alias FreeGroupOne.ofNat := OneGeneratorWord.ofNat
@[deprecated OneGeneratorWord.ofNegNat (since := "2026-12-23"), reducible]
alias FreeGroupOne.ofNegNat := OneGeneratorWord.ofNegNat
@[deprecated OneGeneratorWord.toInt_gen (since := "2026-12-23")]
alias FreeGroupOne.toInt_gen := OneGeneratorWord.toInt_gen
@[deprecated OneGeneratorWord.toInt_genInv (since := "2026-12-23")]
alias FreeGroupOne.toInt_genInv := OneGeneratorWord.toInt_genInv
@[deprecated OneGeneratorWord.toInt_concat (since := "2026-12-23")]
alias FreeGroupOne.toInt_concat := OneGeneratorWord.toInt_concat
@[deprecated OneGeneratorWord.toInt_mul (since := "2026-12-23")]
alias FreeGroupOne.toInt_mul := OneGeneratorWord.toInt_mul
@[deprecated OneGeneratorWord.toInt_ofNat (since := "2026-12-23")]
alias FreeGroupOne.toInt_ofNat := OneGeneratorWord.toInt_ofNat
@[deprecated OneGeneratorWord.toInt_ofNegNat (since := "2026-12-23")]
alias FreeGroupOne.toInt_ofNegNat := OneGeneratorWord.toInt_ofNegNat
@[deprecated OneGeneratorWord.toInt_not_injective (since := "2026-12-23")]
alias FreeGroupOne.toInt_not_injective := OneGeneratorWord.toInt_not_injective
@[deprecated OneGeneratorWord.ofInt (since := "2026-12-23"), reducible]
alias FreeGroupOne.ofInt := OneGeneratorWord.ofInt
@[deprecated OneGeneratorWord.toInt_ofInt (since := "2026-12-23")]
alias FreeGroupOne.toInt_ofInt := OneGeneratorWord.toInt_ofInt
@[deprecated OneGeneratorWord.toInt_cancel (since := "2026-12-23")]
alias FreeGroupOne.toInt_cancel := OneGeneratorWord.toInt_cancel
@[deprecated OneGeneratorWord.ofWord_eq_ofInt (since := "2026-12-23")]
alias FreeGroupOne.ofWord_eq_ofInt := OneGeneratorWord.ofWord_eq_ofInt
@[deprecated OneGeneratorWord.freeGroupOnUnitEquivInt (since := "2026-12-23"), reducible]
alias FreeGroupOne.freeGroupOnUnitEquivInt := OneGeneratorWord.freeGroupOnUnitEquivInt
@[deprecated OneGeneratorWord.freeGroupOnUnitEquivInt_mul (since := "2026-12-23")]
alias FreeGroupOne.freeGroupOnUnitEquivInt_mul := OneGeneratorWord.freeGroupOnUnitEquivInt_mul
@[deprecated OneGeneratorWord.toInt_eq_iff (since := "2026-12-23")]
alias FreeGroupOne.toInt_eq_iff := OneGeneratorWord.toInt_eq_iff
@[deprecated OneGeneratorWord.eq_ofInt_of_isFreelyReduced (since := "2026-12-23")]
alias FreeGroupOne.eq_ofInt_of_isFreelyReduced := OneGeneratorWord.eq_ofInt_of_isFreelyReduced
@[deprecated OneGeneratorWord.eq_of_toInt_eq (since := "2026-12-23")]
alias FreeGroupOne.eq_of_toInt_eq := OneGeneratorWord.eq_of_toInt_eq

end CompPath
end Path
end ComputationalPaths
