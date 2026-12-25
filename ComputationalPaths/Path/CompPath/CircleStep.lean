/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.CircleCompPath
import ComputationalPaths.Path.Homotopy.FundamentalGroup
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# Synthetic circle winding quotient `≃ ℤ`

This module packages the winding-number encode/decode data from
`CompPath/CircleCompPath.lean` into a `SimpleEquiv` between the synthetic
loop-expression quotient and `ℤ`.  It does not identify that quotient with the
genuine `PathRwQuot` loop fiber of the current one-constructor carrier.

The quotient here identifies loops with equal winding number by definition.  For
a computation from generators and the groupoid laws, use
`CirclePresented.OneGenerator.piOneEquivInt` in `CirclePresented.lean`.
-/

set_option maxHeartbeats 1000000

namespace ComputationalPaths
namespace Path
open CompPath

open SimpleEquiv

universe u

/-! ## Winding-number interface -/

/-- A discharge-friendly interface for the synthetic winding quotient
`≃ ℤ`. -/
class HasCirclePiOneEncode : Type u where
  /-- Winding-number map from the synthetic expression quotient to `ℤ`. -/
  encode : circlePiOne → Int
  /-- Encoding after decoding is the identity on `ℤ`. -/
  encode_circleDecode : ∀ z : Int, Path (encode (circleDecode z)) z
  /-- Decoding after encoding is the identity on the synthetic quotient. -/
  circleDecode_encode : ∀ x : circlePiOne, Path (circleDecode (encode x)) x

/-- Canonical instance for the circle computation. -/
noncomputable instance instHasCirclePiOneEncode : HasCirclePiOneEncode where
  encode := circlePiOneEncode
  encode_circleDecode := fun z => Path.stepChain (circlePiOneEncode_circleDecode z)
  circleDecode_encode := fun x => Path.stepChain (circleDecode_circlePiOneEncode x)

/-- Winding-number map specialised to the synthetic circle presentation. -/
@[simp] noncomputable def circlePiOneEncode' [HasCirclePiOneEncode] : circlePiOne → Int :=
  HasCirclePiOneEncode.encode

/-- Encoding the loop decoded from `z` gives `z`, for any encoding. -/
noncomputable def circlePiOneEncode_circleDecode' [HasCirclePiOneEncode] (z : Int) :
    Path (circlePiOneEncode' (circleDecode z)) z :=
  HasCirclePiOneEncode.encode_circleDecode z

/-- Decoding the encoding of a class gives the class, for any encoding. -/
noncomputable def circleDecode_circlePiOneEncode' [HasCirclePiOneEncode] (x : circlePiOne) :
    Path (circleDecode (circlePiOneEncode' x)) x :=
  HasCirclePiOneEncode.circleDecode_encode x

/-! ## Synthetic quotient equivalence -/

/-- The legacy equivalence name packages only the synthetic expression
quotient, whose relation is "same winding number".  No map to or from the
genuine `PathRwQuot` is constructed here.  The version whose relation comes from
the groupoid laws is `CompPath.CirclePresented.OneGenerator.piOneEquivInt`. -/
noncomputable def circlePiOneEquivInt :
    SimpleEquiv circlePiOne Int :=
  circleCompPathPiOneEquivInt

/-- Encoding the loop decoded from `z` gives `z`. -/
noncomputable def circlePiOneEncode_decode (z : Int) :
    Path (circlePiOneEncode (circleDecode z)) z :=
  Path.stepChain (circlePiOneEncode_circleDecode z)

end Path
end ComputationalPaths
