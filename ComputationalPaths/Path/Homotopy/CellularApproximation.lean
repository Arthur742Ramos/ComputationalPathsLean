/-
# Cellular Approximation for Computational Paths

This module adds composition, comparison and coherence results for cellular approximations of maps
between CW complexes.  An approximation is homotopic to the map, not equal to it, so the paths here
are continuous paths in the target.  The cellular approximation theorem is not proved.

## Key Results

- `cellularApprox_comp`: composition of cellular approximations
- `cellularApprox_path_at`: the path of a point from the approximation to the map
- `cellularApprox_agree_toEq`: two approximations send a point to the same path component
- `cellularApprox_point_certificate`: the values and the path at one point

## References

- Hatcher, *Algebraic Topology*, Section 4.1
- Whitehead, *Elements of Homotopy Theory*, Chapter V
-/

import ComputationalPaths.Path.Homotopy.CWApproximation
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace CellularApproximationTheory

open Topology
open scoped Topology
open CWComplexHomotopy
open CWApproximation

universe u v w

variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {Y : Type v} [TopologicalSpace Y] [T2Space Y]
variable {Z : Type w} [TopologicalSpace Z] [T2Space Z]
variable {C : Set X} [CWComplex C]
variable {D : Set Y} [CWComplex D]
variable {E : Set Z} [CWComplex E]

/-! ## Composition of cellular approximations -/

/-- Composition of cellular maps is cellular. -/
theorem cellular_comp_map {f : ContinuousMap X Y} {g : ContinuousMap Y Z}
    (hf : IsCellularMap C D f) (hg : IsCellularMap D E g) :
    IsCellularMap C E (g.comp f) :=
  cellular_comp hf hg

/-- The identity map is cellular (convenience wrapper). -/
theorem cellular_id_map : IsCellularMap C C (ContinuousMap.id X) :=
  cellular_id

/-- Cellular approximation of the identity is tautological. -/
noncomputable def cellularApprox_id :
    CWApproximationData (C := C) (D := C) (ContinuousMap.id X) :=
  cwApproximation_id

/-- The approximating map of the identity approximation is the identity. -/
theorem cellularApprox_id_map_eq :
    (cellularApprox_id (C := C)).map = ContinuousMap.id X := rfl

/-! ## Homotopy paths from cellular approximations -/

/-- The path of a point of `C` during the homotopy. -/
noncomputable def cellularApprox_path_at {f : ContinuousMap X Y}
    (approx : CWApproximationData (C := C) (D := D) f) (x : C) :
    _root_.Path (approx.map x) (f x) :=
  cwApproximation_path approx x

/-- The approximation and the map send a point of `C` to the same path component of `D`. -/
theorem cellularApprox_toEq_at {f : ContinuousMap X Y}
    (approx : CWApproximationData (C := C) (D := D) f) (x : C) :
    JoinedIn D (approx.map x) (f x) :=
  approx.joinedIn x

/-- Two cellular approximations of the same map send a point of `C` to the same path component
of `D`. -/
theorem cellularApprox_agree_toEq {f : ContinuousMap X Y}
    (a₁ a₂ : CWApproximationData (C := C) (D := D) f) (x : C) :
    JoinedIn D (a₁.map x) (a₂.map x) :=
  (cellularApprox_toEq_at a₁ x).trans (cellularApprox_toEq_at a₂ x).symm

/-- The path between two cellular approximations of the same map at a point. -/
noncomputable def cellularApprox_agree_path {f : ContinuousMap X Y}
    (a₁ a₂ : CWApproximationData (C := C) (D := D) f) (x : C) :
    _root_.Path (a₁.map x) (a₂.map x) :=
  (cellularApprox_path_at a₁ x).trans (cellularApprox_path_at a₂ x).symm

/-- The values of an approximation and of the map at one point, with the path between them. -/
structure CellularApproxPointCertificate {f : ContinuousMap X Y}
    (approx : CWApproximationData (C := C) (D := D) f) (x : C) where
  /-- The approximating value at the sampled point. -/
  approxValue : Y
  /-- The original map value at the sampled point. -/
  targetValue : Y
  /-- The recorded approximating value is `approx.map x`. -/
  approxValuePath : Path approxValue (approx.map x)
  /-- The recorded target value is `f x`. -/
  targetValuePath : Path targetValue (f x)
  /-- The path of the point during the homotopy. -/
  homotopyPath : _root_.Path approxValue targetValue
  /-- The path stays in `D`. -/
  homotopyPath_mem : ∀ t, homotopyPath t ∈ D
  /-- The path followed by its inverse is homotopic to the constant path. -/
  inverseCancel :
    (homotopyPath.trans homotopyPath.symm).Homotopic (_root_.Path.refl approxValue)

/-- Build a pointwise certificate from the approximation data. -/
noncomputable def cellularApprox_point_certificate {f : ContinuousMap X Y}
    (approx : CWApproximationData (C := C) (D := D) f) (x : C) :
    CellularApproxPointCertificate approx x where
  approxValue := approx.map x
  targetValue := f x
  approxValuePath := Path.refl _
  targetValuePath := Path.refl _
  homotopyPath := cellularApprox_path_at approx x
  homotopyPath_mem := approx.homotopic.track_mem x
  inverseCancel := ⟨(_root_.Path.Homotopy.reflTransSymm _).symm⟩

/-! ## Coherence of composition -/

/-- Given cellular approximations of f and g, compose them. -/
noncomputable def cellularApprox_comp {f : ContinuousMap X Y} {g : ContinuousMap Y Z}
    (af : CWApproximationData (C := C) (D := D) f)
    (ag : CWApproximationData (C := D) (D := E) g) :
    CWApproximationData (C := C) (D := E) (g.comp f) :=
  cwApproximation_comp af ag

/-- The composed approximation map is the composition of the individual maps. -/
theorem cellularApprox_comp_map_eq {f : ContinuousMap X Y} {g : ContinuousMap Y Z}
    (af : CWApproximationData (C := C) (D := D) f)
    (ag : CWApproximationData (C := D) (D := E) g) :
    (cellularApprox_comp af ag).map = ag.map.comp af.map := rfl

/-- Certificate for the composed cellular approximation at one source point. -/
structure CellularApproxCompCertificate {f : ContinuousMap X Y} {g : ContinuousMap Y Z}
    (af : CWApproximationData (C := C) (D := D) f)
    (ag : CWApproximationData (C := D) (D := E) g) (x : C) where
  /-- Pointwise certificate for the first approximation. -/
  firstCertificate : CellularApproxPointCertificate af x
  /-- Pointwise certificate for the composed approximation. -/
  compositeCertificate : CellularApproxPointCertificate (cellularApprox_comp af ag) x
  /-- The composed map is recorded as `ag.map.comp af.map`. -/
  mapPath : Path (cellularApprox_comp af ag).map (ag.map.comp af.map)

/-- Build a concrete certificate for composition of cellular approximations. -/
noncomputable def cellularApprox_comp_certificate {f : ContinuousMap X Y}
    {g : ContinuousMap Y Z}
    (af : CWApproximationData (C := C) (D := D) f)
    (ag : CWApproximationData (C := D) (D := E) g) (x : C) :
    CellularApproxCompCertificate af ag x where
  firstCertificate := cellularApprox_point_certificate af x
  compositeCertificate := cellularApprox_point_certificate (cellularApprox_comp af ag) x
  mapPath := Path.stepChain (cellularApprox_comp_map_eq af ag)

/-! ## Path algebra for approximation homotopies -/

/-- The path of a point for the identity approximation is constant. -/
theorem cellularApprox_id_path_refl (x : C) :
    cellularApprox_path_at (cellularApprox_id (C := C)) x = _root_.Path.refl (x : X) := rfl

/-- The path of a point followed by its inverse is homotopic to the constant path. -/
theorem cellularApprox_path_self_inv {f : ContinuousMap X Y}
    (approx : CWApproximationData (C := C) (D := D) f) (x : C) :
    ((cellularApprox_path_at approx x).trans (cellularApprox_path_at approx x).symm).Homotopic
      (_root_.Path.refl (approx.map x)) :=
  ⟨(_root_.Path.Homotopy.reflTransSymm _).symm⟩

/-- The path from the map to the approximation. -/
noncomputable def cellularApprox_path_symm {f : ContinuousMap X Y}
    (approx : CWApproximationData (C := C) (D := D) f) (x : C) :
    _root_.Path (f x) (approx.map x) :=
  (cellularApprox_path_at approx x).symm

/-- The path from the map to the approximation and back is homotopic to the constant path. -/
theorem cellularApprox_path_symm_trans {f : ContinuousMap X Y}
    (approx : CWApproximationData (C := C) (D := D) f) (x : C) :
    ((cellularApprox_path_symm approx x).trans (cellularApprox_path_at approx x)).Homotopic
      (_root_.Path.refl (f x)) :=
  ⟨(_root_.Path.Homotopy.reflSymmTrans _).symm⟩

/-! ## Cellular maps preserve skeleta coherently -/

/-- A cellular map sends skeleton n into skeleton n (explicit). -/
theorem cellular_skeleton_preserved {f : ContinuousMap X Y}
    (hf : IsCellularMap C D f) (n : ENat) {x : X}
    (hx : x ∈ CWComplex.skeleton (C := C) n) :
    f x ∈ CWComplex.skeleton (C := D) n :=
  hf n hx

/-- The top skeleton maps into the whole complex. -/
theorem cellular_top_skeleton {f : ContinuousMap X Y}
    (hf : IsCellularMap C D f) {x : X} (hx : x ∈ C) :
    f x ∈ D := by
  simpa using cellular_mapsTo_complex hf hx

/-! ## Path-valued witnesses for cellular properties -/

/-- Path witness that the identity map preserves skeleton membership. -/
noncomputable def cellular_id_skeleton_path (n : ENat) (x : X)
    (_hx : x ∈ CWComplex.skeleton (C := C) n) :
    Path (ContinuousMap.id X x) x :=
  Path.stepChain rfl

/-- Path witness for composition of cellular maps at a point. -/
noncomputable def cellular_comp_path {f : ContinuousMap X Y} {g : ContinuousMap Y Z}
    (x : X) :
    Path ((g.comp f) x) (g (f x)) :=
  Path.stepChain rfl

/-- Composition of cellular maps is associative at points. -/
noncomputable def cellular_comp_assoc_path {W : Type u} [TopologicalSpace W] [T2Space W]
    {f : ContinuousMap X Y} {g : ContinuousMap Y Z} {h : ContinuousMap Z W}
    (x : X) :
    Path ((h.comp (g.comp f)) x) (((h.comp g).comp f) x) :=
  Path.stepChain rfl

end CellularApproximationTheory
end Path
end ComputationalPaths
