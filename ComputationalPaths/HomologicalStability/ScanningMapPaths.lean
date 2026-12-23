import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Logic.Function.Iterate

/-!
# Homological stability paths: scanning maps

A scanning map sends configurations of points to a space on which stabilization, the
addition of a point, becomes a shift. The data here are the square that says so, and its
normalizations by `Path.Step`. Homology and the stable range aren't part of it.

The example are finite configurations with labels. Their scan is the number of points,
which is the component of the target.

## Key Results

- `iteratedScanningPath`: after `n` stabilizations the scan is shifted `n` times
- `sourceStabilize_ne`: if the shift has no fixed point, neither has the stabilization
- `labelled`: the example, and `no_constant_target`: its target can't have the identity as shift
- `scan_surjective`: if the shifts of one scan reach every point, the scan is onto
-/

namespace ComputationalPaths
namespace HomologicalStability
namespace ScanningMapPaths

open Path

universe u v

/-- Domain-specific rewrite steps for scanning-map coherence moves. -/
inductive ScanningStep {Y : Type v} :
    {a b : Y} → Path a b → Path a b → Type v where
  | right_unit {a b : Y} (p : Path a b) :
      ScanningStep (Path.trans p (Path.refl b)) p
  | left_unit {a b : Y} (p : Path a b) :
      ScanningStep (Path.trans (Path.refl a) p) p
  | cancel {a b : Y} (p : Path a b) :
      ScanningStep (Path.trans (Path.symm p) p) (Path.refl b)

/-- Interpret scanning-specific steps as primitive path rewrite steps. -/
noncomputable def ScanningStep.toStep {Y : Type v} {a b : Y} {p q : Path a b}
    (s : ScanningStep p q) : Path.Step p q :=
  match s with
  | .right_unit p => Path.Step.trans_refl_right p
  | .left_unit p => Path.Step.trans_refl_left p
  | .cancel p => Path.Step.symm_trans p

/-- Lift a domain-specific scanning step to rewrite equivalence. -/
noncomputable def rweq_of_scanning_step {Y : Type v} {a b : Y}
    {p q : Path a b} (s : ScanningStep p q) : RwEq p q :=
  rweq_of_step (ScanningStep.toStep s)

/-- Computational-path package for a scanning map in a stabilization sequence. -/
structure ScanningMapData (X : Type u) (Y : Type v) where
  sourceStabilize : X → X
  targetShift : Y → Y
  scan : X → Y
  commutationPath :
    ∀ x : X, Path (scan (sourceStabilize x)) (targetShift (scan x))
  commutationStep :
    ∀ x : X,
      ScanningStep
        (Path.trans (commutationPath x) (Path.refl (targetShift (scan x))))
        (commutationPath x)

namespace ScanningMapData

variable {X : Type u} {Y : Type v}
variable (S : ScanningMapData X Y)

noncomputable def commutation_rweq (x : X) :
    RwEq
      (Path.trans (S.commutationPath x) (Path.refl (S.targetShift (S.scan x))))
      (S.commutationPath x) :=
  rweq_of_scanning_step (S.commutationStep x)

/-- Left-unit normalization packaged as a domain-specific scanning step. -/
noncomputable def commutation_left_unit_step (x : X) :
    ScanningStep
      (Path.trans (Path.refl (S.scan (S.sourceStabilize x))) (S.commutationPath x))
      (S.commutationPath x) :=
  ScanningStep.left_unit (S.commutationPath x)

noncomputable def commutation_left_unit_rweq (x : X) :
    RwEq
      (Path.trans (Path.refl (S.scan (S.sourceStabilize x))) (S.commutationPath x))
      (S.commutationPath x) :=
  rweq_of_scanning_step (S.commutation_left_unit_step x)

noncomputable def commutation_cancel_rweq (x : X) :
    RwEq
      (Path.trans (Path.symm (S.commutationPath x)) (S.commutationPath x))
      (Path.refl (S.targetShift (S.scan x))) :=
  rweq_cmpA_inv_left (S.commutationPath x)

/-- Two-step scanning comparison path along two stabilization stages. -/
noncomputable def twoStepScanningPath (x : X) :
    Path
      (S.scan (S.sourceStabilize (S.sourceStabilize x)))
      (S.targetShift (S.targetShift (S.scan x))) :=
  Path.trans
    (S.commutationPath (S.sourceStabilize x))
    (Path.congrArg S.targetShift (S.commutationPath x))

noncomputable def two_step_rweq (x : X) :
    RwEq
      (Path.trans
        (S.twoStepScanningPath x)
        (Path.refl (S.targetShift (S.targetShift (S.scan x)))))
      (S.twoStepScanningPath x) :=
  rweq_cmpA_refl_right (S.twoStepScanningPath x)

/-- After `n` stabilizations the scan is shifted `n` times. -/
noncomputable def iteratedScanningPath : (n : Nat) → (x : X) →
    Path (S.scan (S.sourceStabilize^[n] x)) (S.targetShift^[n] (S.scan x))
  | 0, _ => Path.refl _
  | n + 1, x => Path.trans (iteratedScanningPath n (S.sourceStabilize x))
      (Path.congrArg (S.targetShift^[n]) (S.commutationPath x))

/-- If the shift moves the scan of a configuration, stabilization changes the configuration. -/
theorem sourceStabilize_ne {x : X} (h : S.targetShift (S.scan x) ≠ S.scan x) :
    S.sourceStabilize x ≠ x := fun e =>
  h ((S.commutationPath x).toEq.symm.trans (_root_.congrArg S.scan e))

/-- If the shifts of the scan of one configuration reach every point, the scan is onto. -/
theorem scan_surjective (x : X) (h : ∀ y, ∃ n, S.targetShift^[n] (S.scan x) = y) (y : Y) :
    ∃ x', S.scan x' = y := by
  obtain ⟨n, rfl⟩ := h y
  exact ⟨S.sourceStabilize^[n] x, (S.iteratedScanningPath n x).toEq⟩

end ScanningMapData

/-- Finite configurations with labels: stabilization adds a point with the label `a`, and the
scan counts the points. -/
noncomputable def labelled {A : Type u} (a : A) : ScanningMapData (List A) Nat where
  sourceStabilize := fun l => a :: l
  targetShift := Nat.succ
  scan := List.length
  commutationPath := fun _ => Path.refl _
  commutationStep := fun _ => ScanningStep.right_unit _

/-- The target of this scan can't have the identity as shift. -/
theorem no_constant_target {A : Type u} (a : A) :
    ¬ ∃ S : ScanningMapData (List A) Nat, S.scan = List.length ∧
      S.sourceStabilize = (fun l => a :: l) ∧ S.targetShift = id := by
  rintro ⟨S, h1, h2, h3⟩
  have h := (S.commutationPath []).toEq
  rw [h1, h2, h3] at h
  exact absurd h (by simp)

/-- The scan doesn't determine a configuration with two different labels. -/
theorem labelled_not_injective {A : Type u} {a b : A} (h : a ≠ b) :
    (labelled a).scan [a] = (labelled a).scan [b] ∧ [a] ≠ [b] :=
  ⟨rfl, fun e => h (List.cons.inj e).1⟩

/-- Trivial model instantiating the scanning-map computational-path interface. -/
noncomputable def trivialScanningMapData : ScanningMapData PUnit PUnit where
  sourceStabilize := fun _ => PUnit.unit
  targetShift := fun _ => PUnit.unit
  scan := fun _ => PUnit.unit
  commutationPath := fun _ => Path.refl PUnit.unit
  commutationStep := fun _ => ScanningStep.right_unit (Path.refl PUnit.unit)

end ScanningMapPaths
end HomologicalStability
end ComputationalPaths
