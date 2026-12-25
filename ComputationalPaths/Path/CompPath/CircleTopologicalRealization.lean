/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.CirclePresented
import ComputationalPaths.Path.Topology.ConcreteCircleWinding

/-!
# Topological fundamental-group comparison for the presented circle

This module proves the fundamental-group comparison between the proof-relevant circle
presentation and Mathlib's topological fundamental group of the additive
circle `ℝ ⧸ ℤ`.

The covering map `ℝ → AddCircle (1 : ℝ)` and the winding classification of
continuous loops are proved in
`ComputationalPaths.Path.Topology.ConcreteCircleWinding`. This module re-exports
them and compares them with the presented circle.
-/

namespace ComputationalPaths
namespace Path
namespace CompPath
namespace CircleTopologicalRealization

open Set Topology

noncomputable section

attribute [local instance] _root_.Path.Homotopic.setoid

/-! ## The winding classification

`GeometricTopology.ConcreteCircleWinding` proves the covering map and the
winding classification. The names are re-exported here, so both namespaces
refer to the same circle and the same winding number. -/

export GeometricTopology.ConcreteCircleWinding (
  TopologicalCircle circleCover continuous_circleCover circleCover_intCast
  circleCover_add_intCast cut circleChart circleChart_source circleChart_target
  circleCover_ne_cut sheet shifted_mem_chart_source continuous_sheet_on_chart
  circleEvenlyCoveredHomeomorph isEvenlyCovered_circleCover isCoveringMap_circleCover
  TopologicalLoopQuot liftLoop liftLoop_zero circleCover_liftLoop
  circleCover_liftLoop_one windingPath windingPath_cast_eq_liftLoop_one
  windingPath_eq_of_homotopic topologicalWinding straightLift standardLoop
  liftLoop_standardLoop windingPath_standardLoop decodeTopologicalWinding
  topologicalWinding_decode liftLoopPath circleCover_liftLoopPath_extend
  shiftedLiftLoopPath circleCover_add_liftLoop_one
  circleCover_shiftedLiftLoopPath_extend combinedLiftLoopPath
  combinedLiftLoopPath_lifts liftLoop_trans windingPath_trans topologicalWinding_comp
  straightWindingPath projectedLiftLoopPath projectedStraightWindingPath
  projectedLiftLoopPath_eq projectedStraightWindingPath_eq standardLoop_homotopic
  decode_topologicalWinding windingPath_refl windingPath_symm)

/-- Topological circle loops modulo homotopy are classified by winding number. -/
noncomputable def topologicalLoopQuotEquivInt :
    SimpleEquiv TopologicalLoopQuot ℤ where
  toFun := topologicalWinding
  invFun := decodeTopologicalWinding
  left_inv := decode_topologicalWinding
  right_inv := topologicalWinding_decode

/-! ## Comparison with Mathlib's fundamental group -/

/-- Mathlib's topological fundamental group of the unit additive circle. -/
abbrev TopologicalPiOne : Type :=
  FundamentalGroup TopologicalCircle (0 : TopologicalCircle)

/-- Mathlib packages the fundamental group as automorphisms in the fundamental
groupoid; its underlying arrows are exactly loop homotopy classes. -/
noncomputable def fundamentalGroupLoopQuotEquiv :
    SimpleEquiv TopologicalPiOne TopologicalLoopQuot where
  toFun := fun x =>
    FundamentalGroup.toPath
      (X := TopCat.of TopologicalCircle) x
  invFun := fun p =>
    FundamentalGroup.fromPath
      (X := TopCat.of TopologicalCircle) p
  left_inv := by
    intro x
    rfl
  right_inv := by
    intro p
    rfl

/-- Mathlib's topological fundamental group of `AddCircle 1` is classified by
integer winding number. -/
noncomputable def topologicalPiOneEquivInt :
    SimpleEquiv TopologicalPiOne ℤ :=
  fundamentalGroupLoopQuotEquiv.trans topologicalLoopQuotEquivInt

/-- Realization comparison for the circle: the proof-relevant presented
fundamental group and Mathlib's topological fundamental group of `ℝ ⧸ ℤ` have
the same winding classification. -/
noncomputable def presentedCircleTopologicalPiOneEquiv :
    SimpleEquiv CirclePresented.PiOne TopologicalPiOne :=
  CirclePresented.piOneEquivInt.trans topologicalPiOneEquivInt.symm

@[simp] theorem topologicalPiOneEquivInt_one :
    topologicalPiOneEquivInt.toFun (1 : TopologicalPiOne) = 0 := by
  change
    topologicalWinding
        (Quotient.mk' (_root_.Path.refl (0 : TopologicalCircle))) = 0
  exact windingPath_refl

theorem topologicalPiOneEquivInt_mul (x y : TopologicalPiOne) :
    topologicalPiOneEquivInt.toFun (x * y) =
      topologicalPiOneEquivInt.toFun x +
        topologicalPiOneEquivInt.toFun y := by
  change
    topologicalWinding
        (FundamentalGroup.toPath
          (X := TopCat.of TopologicalCircle) (x * y)) =
      topologicalWinding
          (FundamentalGroup.toPath
            (X := TopCat.of TopologicalCircle) x) +
        topologicalWinding
          (FundamentalGroup.toPath
            (X := TopCat.of TopologicalCircle) y)
  rw [show
    FundamentalGroup.toPath
        (X := TopCat.of TopologicalCircle) (x * y) =
      _root_.Path.Homotopic.Quotient.trans
        (FundamentalGroup.toPath
          (X := TopCat.of TopologicalCircle) y)
        (FundamentalGroup.toPath
          (X := TopCat.of TopologicalCircle) x) from rfl]
  rw [topologicalWinding_comp, Int.add_comm]

theorem topologicalPiOneEquivInt_inv (x : TopologicalPiOne) :
    topologicalPiOneEquivInt.toFun x⁻¹ =
      -(topologicalPiOneEquivInt.toFun x) := by
  have h := topologicalPiOneEquivInt_mul x x⁻¹
  simp only [mul_inv_cancel, topologicalPiOneEquivInt_one] at h
  omega

private theorem simpleEquiv_toFun_injective
    {α : Type*} {β : Type*} (e : SimpleEquiv α β) :
    Function.Injective e.toFun := by
  intro x y h
  calc
    x = e.invFun (e.toFun x) := (e.left_inv x).symm
    _ = e.invFun (e.toFun y) := _root_.congrArg e.invFun h
    _ = y := e.left_inv y

@[simp] theorem topologicalPiOneEquivInt_presentedBridge
    (x : CirclePresented.PiOne) :
    topologicalPiOneEquivInt.toFun
        (presentedCircleTopologicalPiOneEquiv.toFun x) =
      CirclePresented.encode x :=
  topologicalPiOneEquivInt.right_inv _

/-- The realization comparison as a group equivalence. -/
noncomputable def presentedCircleTopologicalPiOneGroupEquiv :
    Presented.GroupEquiv
      CirclePresented.PiOne TopologicalPiOne
      Presented.PiOne.mul Presented.PiOne.id Presented.PiOne.inv
      (fun x y : TopologicalPiOne => x * y) 1 Inv.inv where
  equiv := presentedCircleTopologicalPiOneEquiv
  map_mul := by
    intro x y
    apply simpleEquiv_toFun_injective topologicalPiOneEquivInt
    rw [topologicalPiOneEquivInt_presentedBridge,
      topologicalPiOneEquivInt_mul,
      topologicalPiOneEquivInt_presentedBridge,
      topologicalPiOneEquivInt_presentedBridge,
      CirclePresented.encode_mul]
  map_one := by
    apply simpleEquiv_toFun_injective topologicalPiOneEquivInt
    rw [topologicalPiOneEquivInt_presentedBridge,
      topologicalPiOneEquivInt_one,
      CirclePresented.encode_id]
  map_inv := by
    intro x
    apply simpleEquiv_toFun_injective topologicalPiOneEquivInt
    rw [topologicalPiOneEquivInt_presentedBridge,
      topologicalPiOneEquivInt_inv,
      topologicalPiOneEquivInt_presentedBridge,
      CirclePresented.encode_inv]

/-- Concrete computational-path certificate that both sides of the realization
comparison carry the same winding number. -/
noncomputable def realizationWindingPath
    (x : CirclePresented.PiOne) :
    Path
      (CirclePresented.encode x)
      (topologicalPiOneEquivInt.toFun
        (presentedCircleTopologicalPiOneGroupEquiv.equiv.toFun x)) :=
  Path.stepChain
    (topologicalPiOneEquivInt_presentedBridge x).symm

/-- The realization winding certificate is coherent with right-unit
composition in the core computational-path calculus. -/
noncomputable def realizationWindingCoherence
    (x : CirclePresented.PiOne) :
    RwEq
      (Path.trans (realizationWindingPath x)
        (Path.refl
          (topologicalPiOneEquivInt.toFun
            (presentedCircleTopologicalPiOneGroupEquiv.equiv.toFun x))))
      (realizationWindingPath x) :=
  rweq_cmpA_refl_right (realizationWindingPath x)

end
end CircleTopologicalRealization
end CompPath
end Path
end ComputationalPaths
