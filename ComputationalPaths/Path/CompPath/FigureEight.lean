/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.CompPath.CircleCompPath
import ComputationalPaths.Path.CompPath.PushoutCompPath
import ComputationalPaths.Path.CompPath.PushoutPaths
import ComputationalPaths.Path.CompPath.PushoutSVKInstances

/-!
# The Figure-Eight Space (S¹ ∨ S¹)

This module formalizes the figure-eight space as the wedge sum of two circles
and records its basic loops and fundamental group elements.

## Main Results

- `FigureEight`: The figure-eight space as `Wedge Circle Circle`
- `loopA`, `loopB`: The two fundamental loops (computational paths)
- `loopAClass`, `loopBClass`: The corresponding π₁ classes (rewrite-quotiented paths)
- `figureEightProvenanceEquiv`: a quotient of provenance-tagged loops is
  equivalent to free-product words
- `figureEightPiOne_eq`: the genuine rewrite quotient has only one element
- `not_hasWedgeSVKDecodeBijective_circle`: the hypothesis of
  `figureEightPiOneEquiv` cannot be satisfied

## Mathematical Background

The classical figure-eight has fundamental group free on two generators.  That
theorem is proved here for presented loops, in `PresentedSeifertVanKampen.lean`:

- `figureEightPresentedPiOneEquiv`: the group is the free product `ℤ * ℤ`;
- `figureEightPresented_noncommutative`: its two generators do not commute.

This module works with the genuine quotient `PathRwQuot` of the Lean type
`Wedge Circle Circle` instead.  That quotient is contractible, so
`figureEightPiOneEquiv` is vacuous and is kept only as a named interface.

## References

- HoTT Book, Chapter 8.6 (The van Kampen theorem)
- de Veras et al., "On the Calculation of Fundamental Groups..."
-/

namespace ComputationalPaths
namespace Path

open CompPath

universe u v w

/-! ## The Figure-Eight Space -/

/-- The figure-eight space: wedge sum of two circles sharing a common basepoint.
Topologically, this is two circles joined at a single point, forming an "8" shape. -/
noncomputable def FigureEight : Type u := Wedge Circle.{u} Circle.{u} circleBase circleBase

namespace FigureEight

/-! ## Path-Based Equivalences -/

/-- Path-based equivalence structure (inverse laws witnessed by `Path`). -/
structure PathSimpleEquiv (α : Type u) (β : Type v) where
  /-- Forward map. -/
  toFun : α → β
  /-- Inverse map. -/
  invFun : β → α
  /-- Inverse after forward map is the identity, as a `Path`. -/
  left_inv : ∀ x : α, Path (invFun (toFun x)) x
  /-- Forward after inverse map is the identity, as a `Path`. -/
  right_inv : ∀ y : β, Path (toFun (invFun y)) y

/-- Convert a `SimpleEquiv` into a `PathSimpleEquiv`. -/
noncomputable def simpleEquivToPathSimpleEquiv {α : Type u} {β : Type v} (e : SimpleEquiv α β) :
    PathSimpleEquiv α β :=
  { toFun := e.toFun
    invFun := e.invFun
    left_inv := fun x => Path.stepChain (e.left_inv x)
    right_inv := fun y => Path.stepChain (e.right_inv y) }

/-! ## Basic Structure -/

/-- The basepoint of the figure-eight (the junction where the two circles meet). -/
noncomputable def base : FigureEight := Wedge.basepoint

/-- Injection of the left circle into the figure-eight. -/
noncomputable def inlCircle (x : Circle) : FigureEight := Wedge.inl x

/-- Injection of the right circle into the figure-eight. -/
noncomputable def inrCircle (x : Circle) : FigureEight := Wedge.inr x

/-- The glue path identifying the two basepoints. -/
noncomputable def glue : Path (inlCircle circleBase) (inrCircle circleBase) :=
  Wedge.glue (A := Circle) (B := Circle) (a₀ := circleBase) (b₀ := circleBase)

/-! ## Two legacy raw loop paths

The construction supplies two named raw paths:
- Loop A: goes around the left circle
- Loop B: goes around the right circle (conjugated by glue)

No freeness or nontriviality follows for the current carriers: every loop class
is trivial (`figureEightPiOne_eq`).
-/

/-- Loop A: the legacy raw circle loop embedded in the left summand. -/
noncomputable def loopA : Path (A := FigureEight) base base :=
  Pushout.inlPath (A := Circle) (B := Circle) (C := PUnit') (f := fun _ => circleBase)
    (g := fun _ => circleBase) circleLoop

/-- Loop B: the legacy raw loop of the right circle, conjugated to be based at
the figure-eight basepoint.

Since the right circle's basepoint is identified with the left via glue,
we must conjugate: loopB = glue ⋅ circleLoop ⋅ glue⁻¹ -/
noncomputable def loopB : Path (A := FigureEight) base base :=
  Path.trans
    (Wedge.glue (A := Circle) (B := Circle) (a₀ := circleBase) (b₀ := circleBase))
    (Path.trans (Pushout.inrPath (A := Circle) (B := Circle) (C := PUnit')
      (f := fun _ => circleBase) (g := fun _ => circleBase) circleLoop)
      (Path.symm (Wedge.glue (A := Circle) (B := Circle) (a₀ := circleBase) (b₀ := circleBase))))

/-! ## Loop Space and Fundamental Group -/

/-- Loop space of the figure-eight at its basepoint (raw computational paths). -/
abbrev FigureEightLoopSpace : Type u := Path (A := FigureEight) base base

/-- Fundamental group π₁(figure-eight, base) as a rewrite quotient of paths. -/
abbrev FigureEightPiOne : Type u := PathRwQuot FigureEight base base

/-- Loop A as an element of the fundamental group. -/
noncomputable def loopAClass : FigureEightPiOne := PiOne.ofLoop loopA

/-- Loop B as an element of the fundamental group. -/
noncomputable def loopBClass : FigureEightPiOne := PiOne.ofLoop loopB

/-! ## Provenance-Based SVK Data -/

/-- Provenance encoding data for the figure-eight wedge (Circle ∨ Circle). -/
noncomputable instance instHasWedgeProvenanceEncode_FigureEight :
    WedgeProvenance.HasWedgeProvenanceEncode Circle Circle circleBase circleBase where
  encodeInl := by
    intro a a' p
    cases a <;> cases a'
    exact Quot.mk _ p
  encodeInr := by
    intro b b' p
    cases b <;> cases b'
    exact Quot.mk _ p
  encodeInl_loop := by
    intro p
    rfl
  encodeInr_loop := by
    intro p
    rfl

/-- Provenance-based SVK equivalence for the figure-eight. -/
noncomputable def figureEightProvenanceEquiv :
    PathSimpleEquiv
      (WedgeProvenance.WedgeProvenanceQuot
        (A := Circle) (B := Circle) (a₀ := circleBase) (b₀ := circleBase))
      (FreeProductWord (π₁(Circle, circleBase)) (π₁(Circle, circleBase))) :=
  simpleEquivToPathSimpleEquiv
    (WedgeProvenance.wedgeProvenanceEquiv
      (A := Circle) (B := Circle) (a₀ := circleBase) (b₀ := circleBase))

/-- The word-level decoder of the figure-eight is not bijective: the empty word
and the word with one identity letter decode to the same class. -/
theorem not_hasWedgeSVKDecodeBijective_circle :
    ¬ HasWedgeSVKDecodeBijective Circle.{u} Circle.{u} circleBase circleBase :=
  PushoutSVKInstances.AmalgamationOnlyObstruction.hasWedgeSVKDecodeBijective_impossible
    circleBase circleBase

/-- **Vacuous.**  An equivalence between the genuine figure-eight quotient and
unreduced free-product words, assuming `HasWedgeSVKDecodeBijective`.  That
hypothesis is false (`not_hasWedgeSVKDecodeBijective_circle`), so this never
applies.  The theorem with content is
`CompPath.PresentedSeifertVanKampen.figureEightPresentedPiOneEquiv`. -/
noncomputable def figureEightPiOneEquiv
    [HasWedgeSVKDecodeBijective Circle Circle circleBase circleBase] :
    PathSimpleEquiv FigureEightPiOne
      (FreeProductWord (π₁(Circle, circleBase)) (π₁(Circle, circleBase))) := by
  refine simpleEquivToPathSimpleEquiv ?_
  simpa [FigureEight, FigureEight.base, FigureEightPiOne, WedgeFreeProductCode] using
    (wedgeFundamentalGroupEquiv_of_decode_bijective
      (A := Circle) (B := Circle) (a₀ := circleBase) (b₀ := circleBase))

/-! ## Deeper properties -/

/-- The genuine rewrite quotient of figure-eight loops has only one element, so
no nontriviality or non-commutativity statement about it can hold.  For those,
see `figureEightPresented_nontrivial` and `figureEightPresented_noncommutative`
in `PresentedSeifertVanKampen.lean`. -/
theorem figureEightPiOne_eq (x y : FigureEightPiOne) : x = y :=
  Subsingleton.elim x y

/-- Loop A composed with itself is a double loop. -/
noncomputable def loopA_double : FigureEightLoopSpace :=
  Path.trans loopA loopA

/-- Loop B composed with itself is a double loop. -/
noncomputable def loopB_double : FigureEightLoopSpace :=
  Path.trans loopB loopB

/-- The loop space is nonempty. -/
theorem figureEightLoopSpace_nonempty :
    Nonempty FigureEightLoopSpace :=
  ⟨Path.refl base⟩

/-- The reverse of loop A. -/
noncomputable def loopA_inv : FigureEightLoopSpace :=
  Path.symm loopA

/-- loopA composed with its inverse is trivial in π₁. -/
theorem loopA_mul_inv_trivial :
    (Quot.mk _ (Path.trans loopA (Path.symm loopA)) : FigureEightPiOne) =
      Quot.mk _ (Path.refl base) := by
  apply Quot.sound
  exact rweqProp_of_rweq (rweq_of_step (Step.trans_symm loopA))

/-- loopB composed with its inverse is trivial in π₁. -/
theorem loopB_mul_inv_trivial :
    (Quot.mk _ (Path.trans loopB (Path.symm loopB)) : FigureEightPiOne) =
      Quot.mk _ (Path.refl base) := by
  apply Quot.sound
  exact rweqProp_of_rweq (rweq_of_step (Step.trans_symm loopB))

/-- Every class of the genuine quotient is decoded from a word of circle-loop
classes.  This holds because the quotient has one element. -/
theorem loopAB_generate (c : FigureEightPiOne) :
    ∃ w : FreeProductWord (π₁(Circle, circleBase)) (π₁(Circle, circleBase)),
      wedgeFreeProductDecode (A := Circle) (B := Circle) circleBase circleBase w = c :=
  ⟨.nil, figureEightPiOne_eq _ _⟩

/-- The injection of the left circle has a retraction. -/
theorem inlCircle_section :
    ∃ r : FigureEight → Circle, ∀ x : Circle, r (FigureEight.inlCircle x) = x :=
  ⟨fun _ => circleBase, fun x => by cases x; rfl⟩

end FigureEight

/-! ## Summary

This module establishes:

1. **Figure-Eight Definition**: `FigureEight := Wedge Circle Circle`

2. **Two Generators**:
   - `loopA`: the left summand's legacy raw loop
   - `loopB`: the right summand's legacy raw loop (conjugated by glue)

3. **Loop-quotient elements**:
   - `loopAClass` and `loopBClass` are the quotient classes of the two raw paths.
     They are equal, because the quotient has one element.

4. **Vacuous quotient equivalence**:
    - `figureEightPiOneEquiv` assumes decode-bijectivity, which
      `not_hasWedgeSVKDecodeBijective_circle` refutes.

5. **Provenance SVK Equivalence**:
    - `figureEightProvenanceEquiv` provides the constructive SVK-style equivalence
      on provenance loops (inverse laws witnessed by `Path`).
-/

end Path
end ComputationalPaths
