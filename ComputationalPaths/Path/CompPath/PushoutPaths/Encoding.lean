/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.PushoutPaths.FreeGroup

/-!
# Loops of pushouts and their words

The Seifert-van Kampen interfaces for the quotient `PathRwQuot`, and the encoding of path
expressions of a pushout.
-/

namespace ComputationalPaths
namespace Path
namespace CompPath

open Pushout
open Wedge
universe u v
variable {A : Type u} {B : Type u} {C : Type u}
variable {f : C → A} {g : C → B}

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
      -- wedgeDecode (consLeft p (concat rest w₂)) = trans (inlPath p)
      -- (wedgeDecode (concat rest w₂))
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
      (inlPath (congrArg f p)).symm.trans ((Pushout.glue c₀).trans (inrPath (congrArg g p)
        |>.trans (Pushout.glue c₀).symm))

    -- The naturality lemma is: symm(f*p) . glue c₀ . g*p ≈ glue c₀
    -- But `p` here is a loop at c₀, so `c = c₀` and `glue c = glue c₀`.
    -- `HasGlueNaturalLoopRwEq.eq` gives:
    -- RwEq (symm (f*p) . glue c₀ . g*p) (glue c₀)

    have h :
      RwEq ((inlPath (congrArg f p)).symm.trans ((Pushout.glue c₀).trans (inrPath (congrArg g p))))
        (Pushout.glue c₀) :=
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

    have h_final : RwEq (inlPath (congrArg f p))
      ((Pushout.glue c₀).trans ((inrPath (congrArg g p)).trans (Pushout.glue c₀).symm)) := by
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

/-- The encode map supplied by `HasPushoutSVKEncodeQuot`. -/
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

noncomputable instance (priority := 100) hasPushoutSVKDecodeEncode_of_encodeData (A : Type u)
    (B : Type u)
    (C : Type u) (f : C → A) (g : C → B) (c₀ : C) [HasPushoutSVKEncodeData A B C f g c₀] :
    HasPushoutSVKDecodeEncode A B C f g c₀ where
  decode_encode := HasPushoutSVKEncodeData.decode_encode (A := A) (B := B) (C := C) (f := f)
    (g := g) (c₀ := c₀)

noncomputable instance (priority := 100) hasPushoutSVKEncodeDecode_of_encodeData (A : Type u)
    (B : Type u)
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
theorem pushoutEncodeAxiom_respects_rweq (A : Type u) (B : Type u) (C : Type u)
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
            have hr' :
              FreeProductWord.concat (FreeProductWord.consRight (piOneGmap c₀ hh) .nil) suf =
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
            have hl :
              FreeProductWord.concat (FreeProductWord.consRight (piOneGmap c₀ hh) .nil) suf =
                      FreeProductWord.consRight (piOneGmap c₀ hh) suf := rfl
            have hr' :
              FreeProductWord.concat (FreeProductWord.consLeft (piOneFmap c₀ hh) .nil) suf =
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

end SVK
end CompPath
end Path
end ComputationalPaths
