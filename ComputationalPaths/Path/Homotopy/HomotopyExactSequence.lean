/-
# Long Exact Sequence of Homotopy Groups for Fibrations

This module packages the long exact sequence on homotopy groups (at the π₁ level)
for a type-family fibration, reusing the constructions already available in
`Fibration` and `LongExactSequence` inside the computational-paths framework.

## Key Results

- `longExactSequencePi1`: the π₁ long exact sequence for a fibration
- `Fibration.connectingMapPi1`: the boundary map in the sequence, a map of pointed sets
- `exact_at_totalSpace`, `exact_at_base`: Path witnesses that the composites are trivial,
  which is the half image ⊆ kernel of exactness at the middle terms.  The other half is in
  the fields `ker_sub_im_E` and `ker_sub_im_B` of `longExactSequencePi1`.

## References

- HoTT Book, Chapter 8.4
- May, "A Concise Course in Algebraic Topology"
-/

import ComputationalPaths.Path.Homotopy.Fibration
import ComputationalPaths.Path.Homotopy.LongExactSequence
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace HomotopyExactSequence

open Fibration LongExactSequence

universe u

/-! ## Long exact sequence -/

/-- The π₁ long exact sequence associated to a type-family fibration. -/
noncomputable def longExactSequencePi1 {B : Type u} {P : B → Type u} (b : B) (x₀ : P b) :
    Fibration.LongExactSequencePi1 (P := P) b x₀ :=
  Fibration.longExactSequence (P := P) b x₀

/-! The former name of the boundary map: its target is a fiber, which is not a group. -/

@[deprecated Fibration.connectingMapPi1 (since := "2026-12-23"), reducible]
alias connectingHomomorphism := Fibration.connectingMapPi1

/-- The composite at the total space term is trivial (image ⊆ kernel).  The other half of
exactness is `(longExactSequencePi1 b x₀).ker_sub_im_E`. -/
noncomputable def exact_at_totalSpace {B : Type u} {P : B → Type u} (b : B) (x₀ : P b) :
    ∀ α : π₁(P b, x₀),
      Path
        ((longExactSequencePi1 (P := P) b x₀).proj_star
          ((longExactSequencePi1 (P := P) b x₀).incl_star α))
        (Quot.mk _ (Path.refl b)) := by
  intro α
  exact Path.stepChain ((longExactSequencePi1 (P := P) b x₀).exact_at_E α)

/-- The composite at the base term is trivial (image ⊆ kernel).  The other half of
exactness is `(longExactSequencePi1 b x₀).ker_sub_im_B`. -/
noncomputable def exact_at_base {B : Type u} {P : B → Type u} (b : B) (x₀ : P b) :
    ∀ β : π₁(Total (P := P), ⟨b, x₀⟩),
      Path
        ((longExactSequencePi1 (P := P) b x₀).boundary
          ((longExactSequencePi1 (P := P) b x₀).proj_star β))
        x₀ := by
  intro β
  exact Path.stepChain ((longExactSequencePi1 (P := P) b x₀).exact_at_B β)

/-! ## Summary

This module re-exports the π₁ segment of the long exact sequence for a
type-family fibration, together with the boundary map.  Exactness at the total-space and
base terms is in the fields of `longExactSequencePi1`; `exact_at_totalSpace` and
`exact_at_base` give only the half image ⊆ kernel.
-/
end HomotopyExactSequence
end Homotopy
end Path
end ComputationalPaths
