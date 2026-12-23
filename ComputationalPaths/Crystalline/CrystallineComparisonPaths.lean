import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Crystalline.DeRhamWittPaths

/-!
# Crystalline cohomology paths: crystalline comparison

This module records the form of a comparison between two families of classes in the
first level of a de Rham-Witt tower, with computational paths.

`CrystallineComparisonPathData` consists of two functions `Nat → X → W.level 1`, called
`crystallineClass` and `deRhamWittClass`, and a path between their values that is natural
in `x`. So it says that the two functions are equal. Neither function is defined from a
scheme: crystalline cohomology, the cohomology of the de Rham-Witt complex and the
comparison isomorphism between them are not constructed here. The only example is the
one-point model.
-/

namespace ComputationalPaths
namespace Crystalline
namespace CrystallineComparisonPaths

open Path
open DeRhamWittPaths

universe u v

/-- Domain-specific rewrite tags for crystalline comparison coherence moves. -/
inductive CrystallineComparisonStep : Type
  | naturality
  | frobeniusCompatibility
  | filtrationCompatibility

/-- Two families of classes in `W.level 1`, indexed by a degree and a point, with paths between
their values. The names say which classes are meant; no field ties them to cohomology. -/
structure CrystallineComparisonPathData {Ring : Type u} [CommRing Ring]
    (W : DeRhamWittPathData Ring) (X : Type v) where
  crystallineClass : Nat → X → W.level 1
  deRhamWittClass : Nat → X → W.level 1
  crystallineMap :
    {x y : X} → Path x y → (n : Nat) →
      Path (crystallineClass n x) (crystallineClass n y)
  deRhamWittMap :
    {x y : X} → Path x y → (n : Nat) →
      Path (deRhamWittClass n x) (deRhamWittClass n y)
  comparisonPath :
    ∀ n : Nat, ∀ x : X,
      Path (crystallineClass n x) (deRhamWittClass n x)
  comparisonNaturality :
    {x y : X} → (p : Path x y) → (n : Nat) →
      Path
        (Path.trans (comparisonPath n x) (deRhamWittMap p n))
        (Path.trans (crystallineMap p n) (comparisonPath n y))

namespace CrystallineComparisonPathData

variable {Ring : Type u} [CommRing Ring] {X : Type v}
variable {W : DeRhamWittPathData Ring}
variable (C : CrystallineComparisonPathData W X)

/-- Comparison map transported along a base path. -/
noncomputable def comparisonAlong {x y : X} (p : Path x y) (n : Nat) :
    Path (C.crystallineClass n x) (C.deRhamWittClass n y) :=
  Path.trans (C.comparisonPath n x) (C.deRhamWittMap p n)

/-- Naturality path between transported comparison maps. -/
noncomputable def comparisonNaturalityAlong {x y : X} (p : Path x y) (n : Nat) :
    Path
      (C.comparisonAlong p n)
      (Path.trans (C.crystallineMap p n) (C.comparisonPath n y)) :=
  C.comparisonNaturality p n

/-- Frobenius transport of the crystalline comparison path. -/
noncomputable def frobeniusComparison (n : Nat) (x : X) :
    Path
      (W.frobenius 0 (C.crystallineClass n x))
      (W.frobenius 0 (C.deRhamWittClass n x)) :=
  Path.congrArg (W.frobenius 0) (C.comparisonPath n x)

/-- Step witness: right-unit normalization for comparison paths. -/
noncomputable def comparison_step (n : Nat) (x : X) :
    Path.Step
      (Path.trans (C.comparisonPath n x) (Path.refl (C.deRhamWittClass n x)))
      (C.comparisonPath n x) :=
  Path.Step.trans_refl_right (C.comparisonPath n x)

noncomputable def comparison_rweq (n : Nat) (x : X) :
    RwEq
      (Path.trans (C.comparisonPath n x) (Path.refl (C.deRhamWittClass n x)))
      (C.comparisonPath n x) :=
  rweq_of_step (C.comparison_step n x)

/-- Step witness: right-unit normalization for transported comparisons. -/
noncomputable def comparisonAlong_step {x y : X} (p : Path x y) (n : Nat) :
    Path.Step
      (Path.trans (C.comparisonAlong p n) (Path.refl (C.deRhamWittClass n y)))
      (C.comparisonAlong p n) :=
  Path.Step.trans_refl_right (C.comparisonAlong p n)

noncomputable def comparisonAlong_rweq {x y : X} (p : Path x y) (n : Nat) :
    RwEq
      (Path.trans (C.comparisonAlong p n) (Path.refl (C.deRhamWittClass n y)))
      (C.comparisonAlong p n) :=
  rweq_of_step (C.comparisonAlong_step p n)

noncomputable def comparisonAlong_cancel_rweq {x y : X} (p : Path x y) (n : Nat) :
    RwEq
      (Path.trans (Path.symm (C.comparisonAlong p n)) (C.comparisonAlong p n))
      (Path.refl (C.deRhamWittClass n y)) :=
  rweq_cmpA_inv_left (C.comparisonAlong p n)

/-- Step witness: right-unit normalization for naturality paths. -/
noncomputable def comparisonNaturality_step {x y : X} (p : Path x y) (n : Nat) :
    Path.Step
      (Path.trans (C.comparisonNaturalityAlong p n)
        (Path.refl (Path.trans (C.crystallineMap p n) (C.comparisonPath n y))))
      (C.comparisonNaturalityAlong p n) :=
  Path.Step.trans_refl_right (C.comparisonNaturalityAlong p n)

noncomputable def comparisonNaturality_rweq {x y : X} (p : Path x y) (n : Nat) :
    RwEq
      (Path.trans (C.comparisonNaturalityAlong p n)
        (Path.refl (Path.trans (C.crystallineMap p n) (C.comparisonPath n y))))
      (C.comparisonNaturalityAlong p n) :=
  rweq_of_step (C.comparisonNaturality_step p n)

/-- Step witness: right-unit normalization for Frobenius compatibility transport. -/
noncomputable def frobeniusComparison_step (n : Nat) (x : X) :
    Path.Step
      (Path.trans (C.frobeniusComparison n x)
        (Path.refl (W.frobenius 0 (C.deRhamWittClass n x))))
      (C.frobeniusComparison n x) :=
  Path.Step.trans_refl_right (C.frobeniusComparison n x)

noncomputable def frobeniusComparison_rweq (n : Nat) (x : X) :
    RwEq
      (Path.trans (C.frobeniusComparison n x)
        (Path.refl (W.frobenius 0 (C.deRhamWittClass n x))))
      (C.frobeniusComparison n x) :=
  rweq_of_step (C.frobeniusComparison_step n x)

end CrystallineComparisonPathData

/-- Trivial crystalline comparison package over the trivial de Rham-Witt model. -/
noncomputable def trivialCrystallineComparisonPathData (Ring : Type u) [CommRing Ring] :
    CrystallineComparisonPathData
      (W := DeRhamWittPaths.trivialDeRhamWittPathData Ring) PUnit where
  crystallineClass := fun _ _ => PUnit.unit
  deRhamWittClass := fun _ _ => PUnit.unit
  crystallineMap := fun _ _ => Path.refl PUnit.unit
  deRhamWittMap := fun _ _ => Path.refl PUnit.unit
  comparisonPath := fun _ _ => Path.refl PUnit.unit
  comparisonNaturality := fun _ _ =>
    Path.refl (Path.trans (Path.refl PUnit.unit) (Path.refl PUnit.unit))

end CrystallineComparisonPaths
end Crystalline
end ComputationalPaths
