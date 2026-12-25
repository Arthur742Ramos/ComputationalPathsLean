/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Convex.Contractible
import ComputationalPaths.Path.Homotopy.HoTT
import ComputationalPaths.Path.Rewrite.RwEq

/-!
# CW Complex Homotopy and Cellular Approximation

This module introduces cellular maps between CW complexes using Mathlib's CW complex API and
packages the data of a cellular approximation of a continuous map: a cellular map that is homotopic
to it.  The homotopy is continuous.  A pointwise `Path` would say that the two maps are equal.

## Key Results

- `IsCellularMap`: continuous maps preserving all skeleta.
- `cellular_id`, `cellular_comp`, `cellular_mapsTo_complex`: basic closure properties.
- `HomotopyOn`: homotopies between maps of complexes.
- `CellularApproximation`: a cellular map homotopic to a given map.
- `cellularApproximation_of_cellular`: a cellular map approximates itself.
- `cellularApproximation_of_convex`: every map into a convex complex has a cellular approximation,
  a constant map.
- `CellularApproximation.joinedIn`: a map and its approximation send each point to the same path
  component, which rules out maps that differ by more than a homotopy.

The cellular approximation theorem, that every map has an approximation, is not proved.

## References

- Hatcher, *Algebraic Topology*, Section 4.1.
-/

namespace ComputationalPaths
namespace Path
namespace CWComplexHomotopy

open Topology
open scoped Topology
open HoTT

universe u v w

variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {Y : Type v} [TopologicalSpace Y] [T2Space Y]
variable {Z : Type w} [TopologicalSpace Z] [T2Space Z]
variable {C : Set X} [CWComplex C]
variable {D : Set Y} [CWComplex D]
variable {E : Set Z} [CWComplex E]

/-! ## Cellular maps -/

/-- A continuous map is cellular if it preserves every skeleton. -/
noncomputable def IsCellularMap (C : Set X) (D : Set Y) [CWComplex C] [CWComplex D]
    (f : ContinuousMap X Y) : Prop :=
  ∀ n : ENat, Set.MapsTo f (CWComplex.skeleton (C := C) n) (CWComplex.skeleton (C := D) n)

/-- The identity map on a CW complex is cellular. -/
theorem cellular_id : IsCellularMap C C (ContinuousMap.id X) := by
  intro n x hx
  exact hx

/-- The composition of cellular maps is cellular. -/
theorem cellular_comp {f : ContinuousMap X Y} {g : ContinuousMap Y Z}
    (hf : IsCellularMap C D f)
    (hg : IsCellularMap D E g) :
    IsCellularMap C E (g.comp f) := by
  intro n x hx
  exact hg n (hf n hx)

/-- A cellular map sends the CW complex into the target complex. -/
theorem cellular_mapsTo_complex {f : ContinuousMap X Y}
    (hf : IsCellularMap C D f) : Set.MapsTo f C D := by
  simpa using (hf (⊤ : ENat))

/-! ## Homotopies between maps of complexes -/

/-- A homotopy between the restrictions of `f` and `g` to `C` that stays in `D`. -/
abbrev HomotopyOn (C : Set X) (D : Set Y) (f g : ContinuousMap X Y) :=
  ContinuousMap.HomotopyWith (f.restrict C) (g.restrict C) fun h => ∀ x, h x ∈ D

namespace HomotopyOn

omit [T2Space X] [T2Space Y] [T2Space Z] [CWComplex C] [CWComplex D] [CWComplex E]

variable {f g h : ContinuousMap X Y}

/-- The path that a point follows during the homotopy. -/
def track (H : HomotopyOn C D f g) (x : C) : _root_.Path (f x) (g x) where
  toFun t := H (t, x)
  continuous_toFun := by fun_prop
  source' := H.apply_zero x
  target' := H.apply_one x

theorem track_mem (H : HomotopyOn C D f g) (x : C) (t : unitInterval) : H.track x t ∈ D :=
  H.prop t x

/-- The ends of a homotopy send each point to the same path component of `D`. -/
theorem joinedIn (H : HomotopyOn C D f g) (x : C) : JoinedIn D (f x) (g x) :=
  ⟨H.track x, H.track_mem x⟩

/-- Compose homotopies of maps `C → D` and `D → E`. -/
def comp {f₀ f₁ : ContinuousMap X Y} {g₀ g₁ : ContinuousMap Y Z}
    (G : HomotopyOn D E g₀ g₁) (F : HomotopyOn C D f₀ f₁) :
    HomotopyOn C E (g₀.comp f₀) (g₁.comp f₁) where
  toFun p := G (p.1, ⟨F p, F.prop p.1 p.2⟩)
  continuous_toFun := by fun_prop
  map_zero_left x := (G.apply_zero _).trans (_root_.congrArg g₀ (F.apply_zero x))
  map_one_left x := (G.apply_one _).trans (_root_.congrArg g₁ (F.apply_one x))
  prop' t x := G.prop t _

end HomotopyOn

/-! ## Cellular approximation data -/

/-- A cellular approximation of `f` on `C`: a cellular map that is homotopic to `f`, as maps from
`C` to `D` (Hatcher, Theorem 4.8).  Both maps are defined on the whole space `X` around `C`, which
asks for more than a map on `C`; for `C = univ` it is the usual notion. -/
structure CellularApproximation (f : ContinuousMap X Y) : Type (max u v) where
  /-- The approximating cellular map. -/
  map : ContinuousMap X Y
  /-- The approximating map is cellular. -/
  cellular : IsCellularMap C D map
  /-- The approximating map is homotopic to the original map. -/
  homotopic : HomotopyOn C D map f

/-- A cellular map gives a tautological cellular approximation. -/
noncomputable def cellularApproximation_of_cellular {f : ContinuousMap X Y}
    (hf : IsCellularMap C D f) :
    CellularApproximation (C := C) (D := D) f where
  map := f
  cellular := hf
  homotopic := ContinuousMap.HomotopyWith.refl _ fun x => cellular_mapsTo_complex hf x.2

/-- A map and its approximation send a point of `C` to the same path component of `D`. -/
theorem CellularApproximation.joinedIn {f : ContinuousMap X Y}
    (a : CellularApproximation (C := C) (D := D) f) (x : C) : JoinedIn D (a.map x) (f x) :=
  a.homotopic.joinedIn x

/-- The original map sends `C` into `D`. -/
theorem CellularApproximation.mapsTo {f : ContinuousMap X Y}
    (a : CellularApproximation (C := C) (D := D) f) : Set.MapsTo f C D :=
  fun x hx => (a.joinedIn ⟨x, hx⟩).target_mem

/-- If `D` is convex, every map `C → D` is approximated by the constant map at a vertex.  So an
approximation need not be equal to the map, and a map need not be cellular to have one. -/
noncomputable def cellularApproximation_of_convex [AddCommGroup Y] [Module ℝ Y]
    [ContinuousAdd Y] [ContinuousSMul ℝ Y] (hD : Convex ℝ D) {f : ContinuousMap X Y}
    (hf : Set.MapsTo f C D) {y₀ : Y} (hy₀ : y₀ ∈ CWComplex.skeleton (C := D) 0) :
    CellularApproximation (C := C) (D := D) f where
  map := ContinuousMap.const X y₀
  cellular := fun n _ _ => CWComplex.skeleton_mono zero_le hy₀
  homotopic :=
    { toFun := fun p => (1 - (p.1 : ℝ)) • y₀ + (p.1 : ℝ) • f p.2
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp
      prop' := fun t x => hD (CWComplex.Subcomplex.subset_complex _ hy₀) (hf x.2)
        (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _) }

/-! ## Summary

We introduced cellular maps between CW complexes as maps preserving each skeleton, proved
closure under identity and composition, and packaged cellular approximations as homotopies
from a cellular map to a given map.
-/

end CWComplexHomotopy
end Path
end ComputationalPaths
