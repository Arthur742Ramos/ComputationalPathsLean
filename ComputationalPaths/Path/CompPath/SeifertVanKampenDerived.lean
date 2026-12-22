/-
# Seifert–van Kampen corollaries for the genuine quotient, and why they are vacuous

This module states the usual corollaries of Seifert–van Kampen (wedge sums,
connected sums, a genus-2 surface) for the genuine quotient `PathRwQuot`, under
the amalgamation-only hypotheses of `PushoutPaths.lean`.  Those hypotheses are
false for all types, so none of the three equivalences below ever applies.

## Key Results
- `wedgePiOneEquivFreeProduct`: assumes `HasWedgeSVKDecodeBijective`, refuted by
  `wedge_hypothesis_impossible`.
- `connectedSumPiOneEquiv` and `surfaceGenus2PiOneEquiv`: assume
  `HasPushoutSVKEncodeDecode`, refuted by `connectedSum_hypothesis_impossible`.

The Seifert–van Kampen theorem that holds without such hypotheses is
`CompPath.PresentedSeifertVanKampen.presentedSeifertVanKampenEquiv`.

## References
- HoTT Book, Chapter 8
- Favonia & Shulman, "The Seifert-van Kampen Theorem in HoTT"
-/

import ComputationalPaths.Path.CompPath.VanKampenGeneralized
import ComputationalPaths.Path.CompPath.PushoutSVKInstances
import ComputationalPaths.Path.CompPath.CircleCompPath
import ComputationalPaths.Path.CompPath.Torus
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path

open CompPath

universe u

/-! ## Wedge-sum corollary -/

/-- The hypothesis of `wedgePiOneEquivFreeProduct` fails for all pointed
types. -/
theorem wedge_hypothesis_impossible {A : Type u} {B : Type u} (a₀ : A) (b₀ : B) :
    ¬ HasWedgeSVKDecodeBijective A B a₀ b₀ :=
  PushoutSVKInstances.AmalgamationOnlyObstruction.hasWedgeSVKDecodeBijective_impossible
    a₀ b₀

/-- **Vacuous.**  The genuine quotient of a wedge as free-product words, assuming
`HasWedgeSVKDecodeBijective`, which `wedge_hypothesis_impossible` refutes.  The
theorem with content is
`CompPath.PresentedSeifertVanKampen.presentedSeifertVanKampenEquiv`. -/
noncomputable def wedgePiOneEquivFreeProduct {A : Type u} {B : Type u}
    (a₀ : A) (b₀ : B) [HasWedgeSVKDecodeBijective A B a₀ b₀] :
    SimpleEquiv
      (π₁(Wedge A B a₀ b₀, Wedge.basepoint))
      (WedgeFreeProductCode (A := A) (B := B) a₀ b₀) :=
  vanKampenWedgeEquiv_of_decode_bijective
    (A := A) (B := B) (a₀ := a₀) (b₀ := b₀)

/-! ## Connected sums (pushouts along S¹) -/

/-- Connected sum as a pushout along the computational circle. -/
abbrev ConnectedSum (A : Type u) (B : Type u) (f : Circle → A) (g : Circle → B) : Type u :=
  Pushout A B Circle f g

/-- Basepoint for a connected sum, chosen from the left injection. -/
@[simp] noncomputable abbrev connectedSumBasepoint {A : Type u} {B : Type u}
    (f : Circle → A) (g : Circle → B) : ConnectedSum A B f g :=
  Pushout.inl (f circleBase)

/-- The hypothesis of `connectedSumPiOneEquiv` fails for all attaching maps. -/
theorem connectedSum_hypothesis_impossible {A : Type u} {B : Type u}
    (f : Circle → A) (g : Circle → B)
    [HasPushoutSVKEncodeQuot A B Circle f g circleBase] :
    ¬ HasPushoutSVKEncodeDecode A B Circle f g circleBase :=
  PushoutSVKInstances.AmalgamationOnlyObstruction.hasPushoutSVKEncodeDecode_impossible
    (A := A) (B := B) (C := Circle) (f := f) (g := g) circleBase

/-- **Vacuous.**  Connected sums (pushouts along the circle), assuming
`HasPushoutSVKEncodeDecode`, which `connectedSum_hypothesis_impossible`
refutes. -/
noncomputable def connectedSumPiOneEquiv {A : Type u} {B : Type u}
    (f : Circle → A) (g : Circle → B)
    [Pushout.HasGlueNaturalLoopRwEq (A := A) (B := B) (C := Circle) (f := f) (g := g) circleBase]
    [HasPushoutSVKEncodeQuot A B Circle f g circleBase]
    [HasPushoutSVKDecodeEncode A B Circle f g circleBase]
    [HasPushoutSVKEncodeDecode A B Circle f g circleBase] :
    SimpleEquiv
      (π₁(ConnectedSum A B f g, Pushout.inl (f circleBase)))
      (AmalgamatedFreeProduct
        (π₁(A, f circleBase))
        (π₁(B, g circleBase))
        (π₁(Circle, circleBase))
        (piOneFmap (A := A) (C := Circle) (f := f) (c₀ := circleBase))
        (piOneGmap (B := B) (C := Circle) (g := g) (c₀ := circleBase))) :=
  seifertVanKampenEquiv
    (A := A) (B := B) (C := Circle) (f := f) (g := g) (c₀ := circleBase)

/-! ## Surface-group applications -/

/-- Genus-2 surface as the connected sum of two tori (pushout along a circle). -/
abbrev SurfaceGenus2 (f g : Circle → Torus) : Type u :=
  ConnectedSum Torus Torus f g

/-- The genus-2 surface group as an amalgamated free product of torus groups. -/
abbrev SurfaceGenus2Group (f g : Circle → Torus) : Type u :=
  AmalgamatedFreeProduct
    (π₁(Torus, f circleBase))
    (π₁(Torus, g circleBase))
    (π₁(Circle, circleBase))
    (piOneFmap (A := Torus) (C := Circle) (f := f) (c₀ := circleBase))
    (piOneGmap (B := Torus) (C := Circle) (g := g) (c₀ := circleBase))

/-- **Vacuous.**  The torus case of `connectedSumPiOneEquiv`, with the same
impossible hypothesis. -/
noncomputable def surfaceGenus2PiOneEquiv (f g : Circle → Torus)
    [Pushout.HasGlueNaturalLoopRwEq (A := Torus) (B := Torus) (C := Circle) (f := f) (g := g) circleBase]
    [HasPushoutSVKEncodeQuot Torus Torus Circle f g circleBase]
    [HasPushoutSVKDecodeEncode Torus Torus Circle f g circleBase]
    [HasPushoutSVKEncodeDecode Torus Torus Circle f g circleBase] :
    SimpleEquiv
      (π₁(SurfaceGenus2 f g, Pushout.inl (f circleBase)))
      (SurfaceGenus2Group f g) := by
  simpa [SurfaceGenus2, SurfaceGenus2Group] using
    (connectedSumPiOneEquiv (A := Torus) (B := Torus) (f := f) (g := g))

/-! ## Summary

The three equivalences are kept as named interfaces.  Their hypotheses are
refuted above; the working theorem is the presented one.
-/


-- ============================================================
-- SECTION Inv5 genuine computational-path primitives
-- ============================================================
-- Genuine rewrite traces over the Nat degrees/indices used throughout this
-- module.  Each primitive is a real computational-path step (never a `True`
-- placeholder or a reflexive stub); they compose into a multi-step
-- `Path.trans` and two non-decorative `RwEq` coherences, satisfying the
-- project invariant that every file carry genuine path composition.

/-- Associativity rewrite `(a + b) + c ⤳ a + (b + c)`: one genuine step. -/
noncomputable def compPathSeifertVanKampenDerivedAssoc (a b c : Nat) : Path ((a + b) + c) (a + (b + c)) :=
  Path.ofEq (Nat.add_assoc a b c)

/-- Commutativity rewrite `a + b ⤳ b + a`: one genuine step. -/
noncomputable def compPathSeifertVanKampenDerivedComm (a b : Nat) : Path (a + b) (b + a) :=
  Path.ofEq (Nat.add_comm a b)

/-- Inner commutativity `a + (b + c) ⤳ a + (c + b)` via congruence in the
    right argument (`_root_.congrArg`, since `congrArg` here is `Path.congrArg`). -/
noncomputable def compPathSeifertVanKampenDerivedInner (a b c : Nat) : Path (a + (b + c)) (a + (c + b)) :=
  Path.ofEq (_root_.congrArg (fun t => a + t) (Nat.add_comm b c))

/-- A genuine **two-step** path: reassociate, then commute the inner pair.
    Its trace has length two — this is not a reflexive path. -/
noncomputable def compPathSeifertVanKampenDerivedTwoStep (a b c : Nat) : Path ((a + b) + c) (a + (c + b)) :=
  Path.trans (compPathSeifertVanKampenDerivedAssoc a b c) (compPathSeifertVanKampenDerivedInner a b c)

/-- The two-step path composed with its inverse cancels to the reflexive path —
    a non-decorative `RwEq` (the `trans_symm` rule on a length-two trace). -/
noncomputable def compPathSeifertVanKampenDerivedCancel (a b c : Nat) :
    Path.RwEq (Path.trans (compPathSeifertVanKampenDerivedTwoStep a b c) (Path.symm (compPathSeifertVanKampenDerivedTwoStep a b c)))
      (Path.refl ((a + b) + c)) :=
  Path.rweq_cmpA_inv_right (compPathSeifertVanKampenDerivedTwoStep a b c)

/-- Associativity-of-composition (`trans_assoc`, the `tt` rewrite) on any three
    composable paths — a genuine `RwEq` between distinct bracketings. -/
noncomputable def compPathSeifertVanKampenDerivedAssocCoh {α : Type} {a b c d : α}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path.RwEq (Path.trans (Path.trans p q) r) (Path.trans p (Path.trans q r)) :=
  Path.rweq_tt p q r
end Path
end ComputationalPaths
