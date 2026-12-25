/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.PushoutCompPath
import ComputationalPaths.Path.Homotopy.FundamentalGroup
import ComputationalPaths.Path.Rewrite.Quot
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Rewrite.PathTactic
import Batteries.Tactic.Alias

/-!
# Words in a free product

Words that alternate between two groups, their concatenation and reduction.
-/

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

/-- The other side. -/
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
1. Combines adjacent elements from the same side:
   `consLeft x (consLeft y rest) ≈ consLeft (x + y) rest`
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
      -- inverse (consLeft x (consLeft y rest)) = concat (concat (inverse rest)
      -- (singleLeft (-y))) (singleLeft (-x))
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
      apply FreeGroupEq.trans (concat_freeGroupEq_right (inverse rest)
        (FreeGroupEq.removeLeftZero nil))
      simp only [concat_nil_right]
      exact FreeGroupEq.refl _
  | removeRightZero rest =>
      simp only [inverse]
      rw [hnegZeroG₂]
      simp only [singleRight]
      -- Goal: FreeGroupEq (concat (inverse rest) (consRight 0 nil)) (inverse rest)
      apply FreeGroupEq.trans (concat_freeGroupEq_right (inverse rest)
        (FreeGroupEq.removeRightZero nil))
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
end CompPath
end Path
end ComputationalPaths
