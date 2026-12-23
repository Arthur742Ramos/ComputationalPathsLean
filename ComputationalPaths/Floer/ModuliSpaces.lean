import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Floer.GradedPaths
import ComputationalPaths.Floer.FukayaCategoryPaths
import ComputationalPaths.Floer.PseudoHolomorphicCurves

/-!
# Floer theory paths: moduli spaces

This module records a map from the morphisms of a Fukaya category to the chains of a graded
Floer complex, with equations between them. The equations are given by `Path`s, normalized by
`Path.Step`, and compared by `RwEq`. They are named after the boundary and gluing of moduli
spaces, but no moduli space is defined, and the equations admit only the zero map
(`ModuliSpacePathData.chordOf_eq_zero`).
-/

namespace ComputationalPaths
namespace Floer
namespace ModuliSpaces

open ComputationalPaths.Path
open GradedPaths
open FukayaCategoryPaths
open PseudoHolomorphicCurves

universe u v w

/-- Domain-specific rewrite tags for moduli-space coherence moves. -/
inductive ModuliStep : Type
  | stripBoundary
  | pseudoStripBoundary
  | gluing
  | identityDegeneracy
  | dimensionDrop
  | boundaryAfterGluing

/-- A map `chordOf` from the morphisms of a Fukaya category to the group of a graded Floer complex,
with laws named after boundaries and gluing. The laws are too strong: `gluingPath` keeps nothing of
the first factor, so together with `identityDegeneracyPath` it makes every value of `chordOf`
zero (`ModuliSpacePathData.chordOf_eq_zero`). No moduli space occurs. -/
structure ModuliSpacePathData (Obj : Type v) (Mor : Obj → Obj → Type u)
    [∀ X Y, AddCommGroup (Mor X Y)] (Gen : Type w) [AddCommGroup Gen] where
  fukaya : FukayaCategoryPathData Obj Mor
  graded : GradedFloerPathData Gen
  pseudo : PseudoHolomorphicPathData Gen
  chordOf : {X Y : Obj} → Mor X Y → Gen
  stripBoundaryPath :
    ∀ {X Y : Obj} (f : Mor X Y),
      Path (chordOf (fukaya.mu1 f)) (graded.complex.differential (chordOf f))
  pseudoCurvePath :
    ∀ {X Y : Obj} (f : Mor X Y),
      Path (pseudo.strip (chordOf f)) (chordOf f)
  gluingPath :
    ∀ {X Y Z : Obj} (f : Mor X Y) (g : Mor Y Z),
      Path (chordOf (fukaya.mu2 f g)) (graded.complex.continuation (chordOf g))
  identityDegeneracyPath :
    ∀ X : Obj,
      Path (chordOf (fukaya.idMor X)) graded.complex.zero
  dimensionDropPath :
    ∀ {X Y : Obj} (f : Mor X Y), chordOf (fukaya.mu1 f) ≠ 0 →
      Path
        (graded.grading (chordOf (fukaya.mu1 f)) + 1)
        (graded.grading (chordOf f))

namespace ModuliSpacePathData

variable {Obj : Type v} {Mor : Obj → Obj → Type u} [∀ X Y, AddCommGroup (Mor X Y)]
variable {Gen : Type w} [AddCommGroup Gen] (M : ModuliSpacePathData Obj Mor Gen)

/-- The laws force every value of `chordOf` to be zero, since `f` is the composite of `f` and a
unit. -/
theorem chordOf_eq_zero {X Y : Obj} (f : Mor X Y) : M.chordOf f = 0 := by
  have h := (M.gluingPath f (M.fukaya.idMor Y)).toEq
  rw [(M.fukaya.unitRightPath f).toEq, (M.identityDegeneracyPath Y).toEq] at h
  exact h.trans (map_zero _)

/-- Boundary transport induced by gluing, under differential application. -/
noncomputable def boundaryAfterGluingPath {X Y Z : Obj} (f : Mor X Y) (g : Mor Y Z) :
    Path
      (M.graded.complex.differential (M.chordOf (M.fukaya.mu2 f g)))
      (M.graded.complex.differential (M.graded.complex.continuation (M.chordOf g))) :=
  Path.congrArg M.graded.complex.differential (M.gluingPath f g)

/-- Pseudo-holomorphic strip transport into the strip-boundary equation. -/
noncomputable def stripToBoundaryPath {X Y : Obj} (f : Mor X Y) :
    Path
      (M.pseudo.strip (M.chordOf (M.fukaya.mu1 f)))
      (M.graded.complex.differential (M.chordOf f)) :=
  Path.trans
    (M.pseudoCurvePath (M.fukaya.mu1 f))
    (M.stripBoundaryPath f)

/-- Step witness: right-unit normalization for strip-boundary paths. -/
noncomputable def stripBoundary_step {X Y : Obj} (f : Mor X Y) :
    Path.Step
      (Path.trans
        (M.stripBoundaryPath f)
        (Path.refl (M.graded.complex.differential (M.chordOf f))))
      (M.stripBoundaryPath f) :=
  Path.Step.trans_refl_right (M.stripBoundaryPath f)

noncomputable def stripBoundary_rweq {X Y : Obj} (f : Mor X Y) :
    RwEq
      (Path.trans
        (M.stripBoundaryPath f)
        (Path.refl (M.graded.complex.differential (M.chordOf f))))
      (M.stripBoundaryPath f) :=
  rweq_of_step (M.stripBoundary_step f)

/-- Step witness: right-unit normalization for pseudo strip-boundary transport. -/
noncomputable def stripToBoundary_step {X Y : Obj} (f : Mor X Y) :
    Path.Step
      (Path.trans
        (M.stripToBoundaryPath f)
        (Path.refl (M.graded.complex.differential (M.chordOf f))))
      (M.stripToBoundaryPath f) :=
  Path.Step.trans_refl_right (M.stripToBoundaryPath f)

noncomputable def stripToBoundary_rweq {X Y : Obj} (f : Mor X Y) :
    RwEq
      (Path.trans
        (M.stripToBoundaryPath f)
        (Path.refl (M.graded.complex.differential (M.chordOf f))))
      (M.stripToBoundaryPath f) :=
  rweq_of_step (M.stripToBoundary_step f)

/-- Step witness: right-unit normalization for gluing paths. -/
noncomputable def gluing_step {X Y Z : Obj} (f : Mor X Y) (g : Mor Y Z) :
    Path.Step
      (Path.trans
        (M.gluingPath f g)
        (Path.refl (M.graded.complex.continuation (M.chordOf g))))
      (M.gluingPath f g) :=
  Path.Step.trans_refl_right (M.gluingPath f g)

noncomputable def gluing_rweq {X Y Z : Obj} (f : Mor X Y) (g : Mor Y Z) :
    RwEq
      (Path.trans
        (M.gluingPath f g)
        (Path.refl (M.graded.complex.continuation (M.chordOf g))))
      (M.gluingPath f g) :=
  rweq_of_step (M.gluing_step f g)

/-- Step witness: right-unit normalization for identity-degeneracy paths. -/
noncomputable def identityDegeneracy_step (X : Obj) :
    Path.Step
      (Path.trans (M.identityDegeneracyPath X) (Path.refl M.graded.complex.zero))
      (M.identityDegeneracyPath X) :=
  Path.Step.trans_refl_right (M.identityDegeneracyPath X)

noncomputable def identityDegeneracy_rweq (X : Obj) :
    RwEq
      (Path.trans (M.identityDegeneracyPath X) (Path.refl M.graded.complex.zero))
      (M.identityDegeneracyPath X) :=
  rweq_of_step (M.identityDegeneracy_step X)

/-- Step witness: left-unit normalization for expected dimension drop. -/
noncomputable def dimensionDrop_step {X Y : Obj} (f : Mor X Y)
    (hf : M.chordOf (M.fukaya.mu1 f) ≠ 0) :
    Path.Step
      (Path.trans
        (Path.refl (M.graded.grading (M.chordOf (M.fukaya.mu1 f)) + 1))
        (M.dimensionDropPath f hf))
      (M.dimensionDropPath f hf) :=
  Path.Step.trans_refl_left (M.dimensionDropPath f hf)

noncomputable def dimensionDrop_rweq {X Y : Obj} (f : Mor X Y)
    (hf : M.chordOf (M.fukaya.mu1 f) ≠ 0) :
    RwEq
      (Path.trans
        (Path.refl (M.graded.grading (M.chordOf (M.fukaya.mu1 f)) + 1))
        (M.dimensionDropPath f hf))
      (M.dimensionDropPath f hf) :=
  rweq_of_step (M.dimensionDrop_step f hf)

/-- Step witness: right-unit normalization for boundary-after-gluing paths. -/
noncomputable def boundaryAfterGluing_step {X Y Z : Obj} (f : Mor X Y) (g : Mor Y Z) :
    Path.Step
      (Path.trans
        (M.boundaryAfterGluingPath f g)
        (Path.refl
          (M.graded.complex.differential (M.graded.complex.continuation (M.chordOf g)))))
      (M.boundaryAfterGluingPath f g) :=
  Path.Step.trans_refl_right (M.boundaryAfterGluingPath f g)

noncomputable def boundaryAfterGluing_rweq {X Y Z : Obj} (f : Mor X Y) (g : Mor Y Z) :
    RwEq
      (Path.trans
        (M.boundaryAfterGluingPath f g)
        (Path.refl
          (M.graded.complex.differential (M.graded.complex.continuation (M.chordOf g)))))
      (M.boundaryAfterGluingPath f g) :=
  rweq_of_step (M.boundaryAfterGluing_step f g)

noncomputable def identityDegeneracy_cancel_rweq (X : Obj) :
    RwEq
      (Path.trans (Path.symm (M.identityDegeneracyPath X)) (M.identityDegeneracyPath X))
      (Path.refl M.graded.complex.zero) :=
  rweq_cmpA_inv_left (M.identityDegeneracyPath X)

noncomputable def pseudoCurve_cancel_rweq {X Y : Obj} (f : Mor X Y) :
    RwEq
      (Path.trans (Path.symm (M.pseudoCurvePath f)) (M.pseudoCurvePath f))
      (Path.refl (M.chordOf f)) :=
  rweq_cmpA_inv_left (M.pseudoCurvePath f)

end ModuliSpacePathData

/-- Trivial model instantiating the moduli-space computational-path interface. -/
noncomputable def trivialModuliSpacePathData :
    ModuliSpacePathData PUnit.{v + 1} (fun _ _ => PUnit.{u + 1}) PUnit.{w + 1} where
  fukaya := FukayaCategoryPaths.trivialFukayaCategoryPathData
  graded := GradedPaths.trivialGradedFloerPathData
  pseudo := PseudoHolomorphicCurves.trivialPseudoHolomorphicPathData
  chordOf := fun _ => PUnit.unit
  stripBoundaryPath := fun _ => Path.refl PUnit.unit
  pseudoCurvePath := fun _ => Path.refl PUnit.unit
  gluingPath := fun _ _ => Path.refl PUnit.unit
  identityDegeneracyPath := fun _ => Path.refl PUnit.unit
  dimensionDropPath := fun _ h => (h rfl).elim

end ModuliSpaces
end Floer
end ComputationalPaths
