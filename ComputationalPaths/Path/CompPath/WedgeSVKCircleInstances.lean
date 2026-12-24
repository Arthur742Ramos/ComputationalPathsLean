/-
# Wedge SVK Circle Instances

Maps in and out of the genuine quotient of a wedge.  The two injections are
unconditional.  `wedge_circle_wordLift` and its computation rule assume
`HasWedgeSVKDecodeBijective`, which has no instances
(`PushoutSVKInstances.AmalgamationOnlyObstruction.hasWedgeSVKDecodeBijective_impossible`),
so they are vacuous.
-/

import ComputationalPaths.Path.CompPath.WedgeFreeProductUniversal
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Maps into and out of the fundamental group of a wedge

`wedge_circle_inl` and `wedge_circle_inr` are the maps induced by the two
inclusions, and they preserve multiplication.  `wedge_circle_wordLift` and
`wedge_circle_wordLift_decode` assume `HasWedgeSVKDecodeBijective`, which cannot
be satisfied, so they are vacuous.

The types are arbitrary (no circle is used), and `π₁` here is a quotient of
`Path` loops by `RwEq`, which has a single element.
-/

namespace ComputationalPaths.Path.CompPath.WedgeSVKCircleInstances

universe u

section

variable {A : Type u} {B : Type u} {H : Type u}
variable (a₀ : A) (b₀ : B)

noncomputable def wedge_circle_wordLift
    [HasWedgeSVKDecodeBijective A B a₀ b₀] [One H] [Mul H]
    (φ₁ : π₁(A, a₀) → H) (φ₂ : π₁(B, b₀) → H) :
    π₁(Wedge A B a₀ b₀, Wedge.basepoint) → H :=
  WedgeFreeProductUniversal.wedgePiOneWordLift
    (A := A) (B := B) (H := H) a₀ b₀ φ₁ φ₂

theorem wedge_circle_wordLift_decode
    [HasWedgeSVKDecodeBijective A B a₀ b₀] [One H] [Mul H]
    (φ₁ : π₁(A, a₀) → H) (φ₂ : π₁(B, b₀) → H)
    (w : WedgeFreeProductCode (A := A) (B := B) a₀ b₀) :
    wedge_circle_wordLift (A := A) (B := B) (H := H) a₀ b₀ φ₁ φ₂
      (wedgeFreeProductDecode (A := A) (B := B) a₀ b₀ w) =
    FreeProductUniversal.wordLift
      (G₁ := π₁(A, a₀)) (G₂ := π₁(B, b₀)) (H := H) φ₁ φ₂ w := by
  simpa [wedge_circle_wordLift] using
    (WedgeFreeProductUniversal.wedgePiOneWordLift_decode
      (A := A) (B := B) (H := H) (a₀ := a₀) (b₀ := b₀) φ₁ φ₂ w)

noncomputable def wedge_circle_inl :
    π₁(A, a₀) → π₁(Wedge A B a₀ b₀, Wedge.basepoint) :=
  pushoutPiOneInl (A := A) (B := B) (C := PUnit')
    (f := fun _ : PUnit' => a₀) (g := fun _ : PUnit' => b₀) PUnit'.unit

noncomputable def wedge_circle_inr :
    π₁(B, b₀) → π₁(Wedge A B a₀ b₀, Wedge.basepoint) :=
  pushoutPiOneInr (A := A) (B := B) (C := PUnit')
    (f := fun _ : PUnit' => a₀) (g := fun _ : PUnit' => b₀) PUnit'.unit

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem wedge_circle_inl_mul (α β : π₁(A, a₀)) :
    wedge_circle_inl (A := A) (B := B) a₀ b₀ (piOneMul α β) =
      piOneMul
        (wedge_circle_inl (A := A) (B := B) a₀ b₀ α)
        (wedge_circle_inl (A := A) (B := B) a₀ b₀ β) := by
  simpa [wedge_circle_inl] using
    (pushoutPiOneInl_mul (A := A) (B := B) (C := PUnit')
      (f := fun _ : PUnit' => a₀) (g := fun _ : PUnit' => b₀) PUnit'.unit α β)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem wedge_circle_inr_mul (β₁ β₂ : π₁(B, b₀)) :
    wedge_circle_inr (A := A) (B := B) a₀ b₀ (piOneMul β₁ β₂) =
      piOneMul
        (wedge_circle_inr (A := A) (B := B) a₀ b₀ β₁)
        (wedge_circle_inr (A := A) (B := B) a₀ b₀ β₂) := by
  simpa [wedge_circle_inr] using
    (pushoutPiOneInr_mul (A := A) (B := B) (C := PUnit')
      (f := fun _ : PUnit' => a₀) (g := fun _ : PUnit' => b₀) PUnit'.unit β₁ β₂)

end

end ComputationalPaths.Path.CompPath.WedgeSVKCircleInstances
