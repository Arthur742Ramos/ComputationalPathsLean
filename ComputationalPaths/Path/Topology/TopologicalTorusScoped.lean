/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.CircleTopologicalRealization
import ComputationalPaths.Path.Topology.ConcreteTorusWinding

/-!
# The actual topological torus in the scoped-path semantics

The torus is the product of two copies of the additive circle
`AddCircle (1 : ℝ)`.  The product winding theorem for ordinary interval paths
is proved in `ConcreteTorusWinding`; this file re-exports it and records it as
computational-path data.  It is deliberately separate from the older
synthetic `torusPiOne` carrier: the quotient here is the quotient of genuine
continuous torus loops by endpoint-fixed homotopy.
-/

namespace ComputationalPaths
namespace Path
namespace GeometricTopology

open scoped ContinuousMap Topology

namespace TopologicalTorus

open ComputationalPaths.Path.CompPath
open ComputationalPaths.Path.CompPath.CircleTopologicalRealization

attribute [local instance] _root_.Path.Homotopic.setoid

/-! `ConcreteTorusWinding` proves the classification. The names are re-exported
here, so both namespaces refer to the same torus and the same winding pair. -/

export ConcreteTorusWinding (
  Carrier base Loop coordinateFst coordinateSnd standardLoop winding
  coordinateFst_standardLoop coordinateSnd_standardLoop winding_standardLoop
  winding_eq_of_homotopic coordinate_product_eq coordinateFst_trans coordinateSnd_trans
  winding_trans winding_identity firstFactorLoop secondFactorLoop sequentialLoop
  winding_firstFactorLoop winding_secondFactorLoop winding_sequentialLoop
  standardLoop_homotopic standardLoop_homotopic_sequentialLoop LoopQuot encode
  encode_identity encode_trans decode encode_decode decode_encode equivIntProd)

/-! The product classification is retained as explicit computational data. -/

/-- Decoding the encoding of a class gives the class. -/
noncomputable def roundTripPath (x : LoopQuot) :
    ComputationalPaths.Path (decode (encode x)) x :=
  ComputationalPaths.Path.stepChain (decode_encode x)

/-- The reflexive path at `0`, composed with itself, is reflexive. -/
noncomputable def productUnitRewrite :
    ComputationalPaths.Path.RwEq
      (ComputationalPaths.Path.trans
        (ComputationalPaths.Path.refl (0 : Nat))
        (ComputationalPaths.Path.refl 0))
      (ComputationalPaths.Path.refl 0) :=
  ComputationalPaths.Path.RwEq.step
    (ComputationalPaths.Path.Step.trans_refl_right
      (ComputationalPaths.Path.refl 0))

/-- The winding numbers classify the loops of the torus up to homotopy. -/
structure Certificate where
  winding_standard : ∀ m n : ℤ, winding (standardLoop m n) = (m, n)
  standard_representative : ∀ γ : Loop,
    (standardLoop (winding γ).1 (winding γ).2).Homotopic γ
  loop_equiv : LoopQuot ≃ (ℤ × ℤ)
  round_trip : ∀ x : LoopQuot, ComputationalPaths.Path (decode (encode x)) x

/-- The proof of `Certificate`. -/
noncomputable def certificate : Certificate where
  winding_standard := winding_standardLoop
  standard_representative := standardLoop_homotopic
  loop_equiv := equivIntProd
  round_trip := roundTripPath

end TopologicalTorus
end GeometricTopology
end Path
end ComputationalPaths
