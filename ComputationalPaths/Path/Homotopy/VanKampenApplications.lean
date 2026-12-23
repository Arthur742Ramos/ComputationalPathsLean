import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.CompPath.FigureEightStep
import ComputationalPaths.Path.CompPath.PresentedSeifertVanKampen
import ComputationalPaths.Path.CompPath.KleinBottleStep
import ComputationalPaths.Path.CompPath.ProjectivePlaneStep
/-!
# Van Kampen applications in computational paths

This module packages three standard fundamental-group computations with explicit
path decompositions and `RwEq` identifications:

1. `π₁(S¹ ∨ S¹) = F₂`: `figureEightPiOneEquivF2_presented`, for presented loops.
   The older `figureEightPiOneEquivF2_vanKampen` is vacuous.
2. The group presented by `⟨a, b | a b a⁻¹ b⟩`, the presentation of `π₁(Klein bottle)`:
   `KleinBottlePresented.piOneGroupEquiv` is the computation from the relator, and
   `kleinBottlePiOneEquiv_vanKampen` the older quotient by normal forms, which identifies
   the same loops (`KleinBottlePresented.kleinBottleRel_iff_homotopy`).
3. The group presented by `⟨loop | loop²⟩`, the presentation of `π₁(RP²)`:
   `rp2PiOneEquiv_vanKampen`.

In the last two cases the presentation is the definition.  No van Kampen theorem is
applied to a space.
-/

namespace ComputationalPaths
namespace Homotopy

open ComputationalPaths
open ComputationalPaths.Path
open ComputationalPaths.Path.CompPath

/-! ## π₁(S¹ ∨ S¹) = F₂ via van Kampen -/

/-- Free group on two generators, represented as free-product words. -/
abbrev FigureEightF2 : Type :=
  ComputationalPaths.Path.FigureEightFreeGroup

/-- **`π₁(S¹ ∨ S¹) = F₂`** for the presented figure-eight: its group is the free
product of two copies of `ℤ`, by the presented van Kampen theorem. -/
noncomputable def figureEightPiOneEquivF2_presented :
    SimpleEquiv PresentedSeifertVanKampen.FigureEightPiOne
      PresentedSeifertVanKampen.FigureEightTarget :=
  PresentedSeifertVanKampen.figureEightPresentedPiOneEquiv

/-- **Vacuous.**  The wedge equivalence for the genuine quotient assumes
`HasWedgeSVKDecodeBijective`, which has no instances.  Use
`figureEightPiOneEquivF2_presented`. -/
noncomputable def figureEightPiOneEquivF2_vanKampen
    [HasWedgeSVKDecodeBijective Circle Circle circleBase circleBase] :
    SimpleEquiv FigureEight.FigureEightPiOne FigureEightF2 :=
  FigureEight.figureEightPiOneEquivFreeGroup

/-- Explicit loop decomposition `ab` in the figure-eight. -/
noncomputable def figureEightLoopABDecomposition :
    Path FigureEight.base FigureEight.base :=
  Path.trans FigureEight.loopA FigureEight.loopB

theorem figureEightLoopABDecomposition_eq :
    figureEightLoopABDecomposition = FigureEight.loopAB :=
  rfl

/-- Explicit `RwEq` identification: `a · a⁻¹ ≈ refl`. -/
noncomputable def figureEightGeneratorCancelRwEq :
    RwEq (Path.trans FigureEight.loopA (Path.symm FigureEight.loopA))
      (Path.refl FigureEight.base) := by
  simpa [FigureEight.loopAInv] using FigureEight.loopA_inv_cancel

/-! ## π₁(Klein bottle) via van Kampen decomposition -/

/-- Relator decomposition `a b a⁻¹ b`. -/
noncomputable def kleinRelatorDecomposition :
    Path kleinBottleBase kleinBottleBase :=
  Path.trans (Path.trans (Path.trans kleinBottleLoopA kleinBottleLoopB)
    (Path.symm kleinBottleLoopA)) kleinBottleLoopB

def kleinRelatorDecomposition_eq :
    kleinRelatorDecomposition = KleinBottleStep.kleinRelatorWord :=
  rfl

/-- Explicit `RwEq` identification of a normalized relator expression. -/
noncomputable def kleinRelatorNormalizationRwEq :
    RwEq
      (Path.trans (Path.trans (Path.refl kleinBottleBase) kleinRelatorDecomposition)
        (Path.refl kleinBottleBase))
      kleinRelatorDecomposition := by
  exact KleinBottleStep.kleinRelatorNorm_rweq

/-- Explicit `RwEq` identification: `a · a⁻¹ ≈ refl`. -/
noncomputable def kleinGeneratorCancelRwEq :
    RwEq (Path.trans kleinBottleLoopA (Path.symm kleinBottleLoopA))
      (Path.refl kleinBottleBase) :=
  rweq_of_rw KleinBottleStep.kleinLoopA_cancel

/-- Loop expressions of the Klein bottle up to equal normal form are `ℤ × ℤ`, as a set. -/
noncomputable def kleinBottlePiOneEquiv_vanKampen :
    SimpleEquiv kleinBottlePiOne (Int × Int) :=
  kleinBottlePiOneEquivIntProd

/-! ## π₁(RP²) via van Kampen decomposition -/

abbrev rp2Basepoint : RealProjective2 :=
  ProjectivePlaneStep.rp2Base

/-- Explicit decomposition of the order-two generator as `loop · loop`. -/
noncomputable def rp2LoopSquaredDecomposition :
    Path (A := RealProjective2) rp2Basepoint rp2Basepoint :=
  Path.trans ProjectivePlaneStep.rp2Loop ProjectivePlaneStep.rp2Loop

def rp2LoopSquaredDecomposition_eq :
    rp2LoopSquaredDecomposition = ProjectivePlaneStep.rp2LoopSquared :=
  rfl

/-- Explicit `RwEq` identification from step normalization in RP². -/
noncomputable def rp2NormalizationRwEq :
    RwEq
      (Path.trans
        (Path.trans (Path.refl rp2Basepoint) ProjectivePlaneStep.rp2Loop)
        (Path.refl rp2Basepoint))
      ProjectivePlaneStep.rp2Loop := by
  simpa [rp2Basepoint] using ProjectivePlaneStep.rp2Normalization_rweq

/-- Explicit `RwEq` identification: `loop · loop⁻¹ ≈ refl`. -/
noncomputable def rp2GeneratorCancelRwEq :
    RwEq
      (Path.trans ProjectivePlaneStep.rp2Loop (Path.symm ProjectivePlaneStep.rp2Loop))
      (Path.refl rp2Basepoint) := by
  simpa [rp2Basepoint] using rweq_of_rw ProjectivePlaneStep.rp2LoopCancel

/-- The group presented by `⟨loop | loop²⟩` is ℤ/2. -/
noncomputable def rp2PiOneEquiv_vanKampen :
    SimpleEquiv rp2PiOne Z2 :=
  rp2PiOneEquivZ2

end Homotopy
end ComputationalPaths
