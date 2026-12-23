import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.GeometricSatake.SphericalHeckePaths

/-!
# Geometric Satake paths: weight functors

Computational-path coherence for weight functors on spherical Hecke objects.
This tracks tensor compatibility and reassociation of three factors with
explicit `Path` and `RwEq` witnesses.
-/

namespace ComputationalPaths
namespace GeometricSatake
namespace WeightFunctorPaths

open Path
open SphericalHeckePaths

/-- Domain-specific rewrite tags for weight-functor coherence. -/
inductive WeightFunctorStep : Type
  | tensor
  | unit
  | reassociate

/-- A function on `HeckeObject` that is additive for `leadingConvolution`, which keeps
only the summand of highest weight. -/
structure WeightFunctorPathData where
  weight : HeckeObject → Nat
  tensorPath :
    ∀ X Y : HeckeObject,
      Path (weight (leadingConvolution X Y)) (weight X + weight Y)
  unitPath :
    Path (weight unitObj) 0

/-- Domain-specific rewrite relation induced by a weight functor. -/
inductive WeightFunctorRewrite (W : WeightFunctorPathData) : Nat → Nat → Type
  | tensor (X Y : HeckeObject) :
      WeightFunctorRewrite W (W.weight (leadingConvolution X Y)) (W.weight X + W.weight Y)
  | unit :
      WeightFunctorRewrite W (W.weight unitObj) 0
  | reassociate (X Y Z : HeckeObject) :
      WeightFunctorRewrite W
        ((W.weight X + W.weight Y) + W.weight Z)
        (W.weight X + (W.weight Y + W.weight Z))

namespace WeightFunctorRewrite

/-- Interpret a weight-functor rewrite as a computational path. -/
noncomputable def toPath {W : WeightFunctorPathData} {a b : Nat}
    (r : WeightFunctorRewrite W a b) : Path a b := by
  cases r with
  | tensor X Y =>
      exact W.tensorPath X Y
  | unit =>
      exact W.unitPath
  | reassociate X Y Z =>
      exact Path.stepChain (Nat.add_assoc (W.weight X) (W.weight Y) (W.weight Z))

/-- Primitive right-unit normalization step for any weight rewrite path. -/
noncomputable def normalizeStep {W : WeightFunctorPathData} {a b : Nat}
    (r : WeightFunctorRewrite W a b) :
    Path.Step (Path.trans r.toPath (Path.refl b)) r.toPath :=
  Path.Step.trans_refl_right r.toPath

noncomputable def normalize_rweq {W : WeightFunctorPathData} {a b : Nat}
    (r : WeightFunctorRewrite W a b) :
    RwEq (Path.trans r.toPath (Path.refl b)) r.toPath :=
  rweq_of_step (normalizeStep r)

noncomputable def cancel_rweq {W : WeightFunctorPathData} {a b : Nat}
    (r : WeightFunctorRewrite W a b) :
    RwEq (Path.trans (Path.symm r.toPath) r.toPath) (Path.refl b) :=
  rweq_cmpA_inv_left r.toPath

end WeightFunctorRewrite

namespace WeightFunctorPathData

variable (W : WeightFunctorPathData)

/-- Weight path for `((X ⋆ Y) ⋆ Z)` via two tensor-compatibility witnesses. -/
noncomputable def tripleTensorLeft (X Y Z : HeckeObject) :
    Path (W.weight (leadingConvolution (leadingConvolution X Y) Z))
      ((W.weight X + W.weight Y) + W.weight Z) :=
  Path.trans (W.tensorPath (leadingConvolution X Y) Z)
    (Path.congrArg (fun n => n + W.weight Z) (W.tensorPath X Y))

/-- Weight path for `(X ⋆ (Y ⋆ Z))` via two tensor-compatibility witnesses. -/
noncomputable def tripleTensorRight (X Y Z : HeckeObject) :
    Path (W.weight (leadingConvolution X (leadingConvolution Y Z)))
      (W.weight X + (W.weight Y + W.weight Z)) :=
  Path.trans (W.tensorPath X (leadingConvolution Y Z))
    (Path.congrArg (fun n => W.weight X + n) (W.tensorPath Y Z))

/-- Arithmetic reassociation path on weight sums. -/
noncomputable def reassociatePath (X Y Z : HeckeObject) :
    Path ((W.weight X + W.weight Y) + W.weight Z)
      (W.weight X + (W.weight Y + W.weight Z)) :=
  WeightFunctorRewrite.toPath (WeightFunctorRewrite.reassociate (W := W) X Y Z)

/-- Weight comparison path from left-associated triple convolution to right-associated sums. -/
noncomputable def leftToRightViaSatake (X Y Z : HeckeObject) :
    Path (W.weight (leadingConvolution (leadingConvolution X Y) Z))
      (W.weight X + (W.weight Y + W.weight Z)) :=
  Path.trans (tripleTensorLeft W X Y Z) (reassociatePath W X Y Z)

/-- Compare the two triple-convolution weight evaluations. -/
noncomputable def rightComparison (X Y Z : HeckeObject) :
    Path (W.weight (leadingConvolution (leadingConvolution X Y) Z))
      (W.weight (leadingConvolution X (leadingConvolution Y Z))) :=
  Path.trans (leftToRightViaSatake W X Y Z) (Path.symm (tripleTensorRight W X Y Z))

noncomputable def tensor_rweq (X Y : HeckeObject) :
    RwEq
      (Path.trans (W.tensorPath X Y) (Path.refl (W.weight X + W.weight Y)))
      (W.tensorPath X Y) :=
  rweq_cmpA_refl_right (W.tensorPath X Y)

noncomputable def rightComparison_assoc_rweq (X Y Z : HeckeObject) :
    RwEq
      (Path.trans
        (Path.trans (tripleTensorLeft W X Y Z) (reassociatePath W X Y Z))
        (Path.symm (tripleTensorRight W X Y Z)))
      (Path.trans
        (tripleTensorLeft W X Y Z)
        (Path.trans (reassociatePath W X Y Z) (Path.symm (tripleTensorRight W X Y Z)))) :=
  rweq_tt (tripleTensorLeft W X Y Z) (reassociatePath W X Y Z) (Path.symm (tripleTensorRight W X Y Z))

noncomputable def rightComparison_cancel_rweq (X Y Z : HeckeObject) :
    RwEq
      (Path.trans (Path.symm (rightComparison W X Y Z)) (rightComparison W X Y Z))
      (Path.refl (W.weight (leadingConvolution X (leadingConvolution Y Z)))) :=
  rweq_cmpA_inv_left (rightComparison W X Y Z)

end WeightFunctorPathData

/-- Tensor compatibility path for the dominant-coweight weight functor. -/
noncomputable def dominantTensorPath (X Y : HeckeObject) :
    Path ((leadingConvolution X Y).dominantCoweight)
      (X.dominantCoweight + Y.dominantCoweight) := by
  refine Path.stepChain ?_
  cases X
  cases Y
  simp [leadingConvolution]

/-- Unit path for the dominant-coweight weight functor. -/
noncomputable def dominantUnitPath : Path unitObj.dominantCoweight 0 := by
  refine Path.stepChain ?_
  simp [unitObj]

/-- Canonical dominant-coweight weight functor for geometric Satake paths. -/
noncomputable def dominantWeightFunctor : WeightFunctorPathData where
  weight := fun X => X.dominantCoweight
  tensorPath := fun X Y => by
    simpa using dominantTensorPath X Y
  unitPath := dominantUnitPath

noncomputable def dominant_tensor_rweq (X Y : HeckeObject) :
    RwEq
      (Path.trans
        (dominantWeightFunctor.tensorPath X Y)
        (Path.refl (dominantWeightFunctor.weight X + dominantWeightFunctor.weight Y)))
      (dominantWeightFunctor.tensorPath X Y) :=
  WeightFunctorPathData.tensor_rweq (W := dominantWeightFunctor) X Y

/-- Image under the dominant-weight functor of the spherical fusion normalization path. -/
noncomputable def dominantOnFusionNormalizePath (X Y : HeckeObject) :
    Path
      (dominantWeightFunctor.weight (leadingConvolution (leadingConvolution X unitObj) Y))
      (dominantWeightFunctor.weight (leadingConvolution X Y)) :=
  Path.congrArg dominantWeightFunctor.weight (fusionNormalizePath X Y)

noncomputable def dominantOnFusionNormalize_cancel_rweq (X Y : HeckeObject) :
    RwEq
      (Path.trans
        (Path.symm (dominantOnFusionNormalizePath X Y))
        (dominantOnFusionNormalizePath X Y))
      (Path.refl (dominantWeightFunctor.weight (leadingConvolution X Y))) :=
  rweq_cmpA_inv_left (dominantOnFusionNormalizePath X Y)

noncomputable def dominant_rightComparison_cancel_rweq (X Y Z : HeckeObject) :
    RwEq
      (Path.trans
        (Path.symm (WeightFunctorPathData.rightComparison dominantWeightFunctor X Y Z))
        (WeightFunctorPathData.rightComparison dominantWeightFunctor X Y Z))
      (Path.refl
        (dominantWeightFunctor.weight (leadingConvolution X (leadingConvolution Y Z)))) :=
  WeightFunctorPathData.rightComparison_cancel_rweq (W := dominantWeightFunctor) X Y Z

end WeightFunctorPaths
end GeometricSatake
end ComputationalPaths
