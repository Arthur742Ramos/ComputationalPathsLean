/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.CWComplexHomotopy
import ComputationalPaths.Path.Homotopy.TopologicalHomotopyGroups

/-!
# Cellular Approximation and CW Approximation

Two notions have similar names.  A *cellular approximation* of a map between CW complexes is a
cellular map homotopic to it (`CWApproximationData`, the same as `CellularApproximation`).  A *CW
approximation* of a space is a weak homotopy equivalence from a CW complex to it
(`SpaceCWApproximation`).  This module gives both, with composition, uniqueness up to homotopy, and
the relative version.  The theorems that approximations always exist are not proved.

## Key Results

- `CWApproximationData`: cellular approximation data for a map between CW complexes.
- `cwApproximation_of_cellular`, `cwApproximation_id`, `cwApproximation_const`: cellular maps
  approximate themselves.
- `cwApproximation_path`: the path that a point follows.
- `cwApproximation_comp`: composition of approximations.
- `cwApproximation_homotopy`: two approximations of a map are homotopic.
- `HomotopyExtensionData`: extension of a homotopy over the cells of the next dimension, and
  `homotopyExtension_isEmpty`: it can fail.
- `RelativeCWApproximation`: approximation relative to a subcomplex.
- `SpaceCWApproximation`: CW approximation of a space.

## References

- Hatcher, *Algebraic Topology*, Section 4.1.
- May, *A Concise Course in Algebraic Topology*, Chapter 10.
-/

namespace ComputationalPaths
namespace Path
namespace CWApproximation

open Topology
open scoped Topology
open CWComplexHomotopy

universe u v w

variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {Y : Type v} [TopologicalSpace Y] [T2Space Y]
variable {C : Set X} [CWComplex C]
variable {D : Set Y} [CWComplex D]

/-! ## CW approximation data -/

/-- Cellular approximation data for a map between CW complexes. -/
abbrev CWApproximationData (f : ContinuousMap X Y) : Type (max u v) :=
  CellularApproximation (C := C) (D := D) f

/-- A cellular map approximates itself. -/
noncomputable def cwApproximation_of_cellular {f : ContinuousMap X Y}
    (hf : IsCellularMap C D f) :
    CWApproximationData (C := C) (D := D) f :=
  cellularApproximation_of_cellular (C := C) (D := D) hf

/-- The identity map on a CW complex approximates itself. -/
noncomputable def cwApproximation_id :
    CWApproximationData (C := C) (D := C) (ContinuousMap.id X) :=
  cwApproximation_of_cellular (C := C) (D := C) (cellular_id (C := C))

/-- The path that a point of `C` follows during the homotopy from the approximation to the
map. -/
noncomputable def cwApproximation_path {f : ContinuousMap X Y}
    (approx : CWApproximationData (C := C) (D := D) f) (x : C) :
    _root_.Path (approx.map x) (f x) :=
  approx.homotopic.track x

/-! ## Composition of CW Approximations -/

variable {Z : Type w} [TopologicalSpace Z] [T2Space Z]
variable {E : Set Z} [CWComplex E]

/-- Composition of cellular maps is cellular (re-exported from CWComplexHomotopy). -/
theorem cellular_comp_export {f : ContinuousMap X Y} {g : ContinuousMap Y Z}
    (hf : IsCellularMap C D f) (hg : IsCellularMap D E g) :
    IsCellularMap C E (g.comp f) :=
  cellular_comp (C := C) (D := D) (E := E) hf hg

/-- Compose CW approximations: given approximations for f and g,
    produce an approximation for g ∘ f. -/
noncomputable def cwApproximation_comp {f : ContinuousMap X Y} {g : ContinuousMap Y Z}
    (af : CWApproximationData (C := C) (D := D) f)
    (ag : CWApproximationData (C := D) (D := E) g) :
    CellularApproximation (C := C) (D := E) (g.comp f) where
  map := ag.map.comp af.map
  cellular := cellular_comp (C := C) (D := D) (E := E) af.cellular ag.cellular
  homotopic := ag.homotopic.comp af.homotopic

/-- Path witness: the composed approximation map equals ag.map ∘ af.map. -/
noncomputable def cwApproximation_comp_map_path
    {f : ContinuousMap X Y} {g : ContinuousMap Y Z}
    (af : CWApproximationData (C := C) (D := D) f)
    (ag : CWApproximationData (C := D) (D := E) g) (x : X) :
    Path
      ((cwApproximation_comp (C := C) (D := D) (E := E) af ag).map x)
      (ag.map (af.map x)) :=
  Path.refl _

/-! ## Constant Maps -/

/-- A constant map from one CW complex to another is cellular when the
    constant value is in every skeleton. -/
theorem cellular_const (y₀ : Y) (hy₀ : ∀ n : ENat, y₀ ∈ CWComplex.skeleton (C := D) n) :
    IsCellularMap C D (ContinuousMap.const X y₀) := by
  intro n _ _
  exact hy₀ n

/-- A constant map admits a trivial CW approximation. -/
noncomputable def cwApproximation_const (y₀ : Y)
    (hy₀ : ∀ n : ENat, y₀ ∈ CWComplex.skeleton (C := D) n) :
    CWApproximationData (C := C) (D := D) (ContinuousMap.const X y₀) :=
  cwApproximation_of_cellular (C := C) (D := D) (cellular_const (C := C) (D := D) y₀ hy₀)

/-- Path witness: the constant-map approximation maps everything to `y₀`. -/
noncomputable def cwApproximation_const_path (y₀ : Y)
    (hy₀ : ∀ n : ENat, y₀ ∈ CWComplex.skeleton (C := D) n) (x : X) :
    Path
      ((cwApproximation_const (C := C) (D := D) y₀ hy₀).map x)
      y₀ :=
  Path.refl y₀

/-! ## Skeletal Restriction -/

/-- Data for the restriction of a cellular map to a finite skeleton. -/
structure SkeletalRestriction {f : ContinuousMap X Y}
    (hf : IsCellularMap C D f) (n : ENat) where
  /-- The restricted map sends the n-skeleton to the n-skeleton. -/
  mapsTo : Set.MapsTo f (CWComplex.skeleton (C := C) n) (CWComplex.skeleton (C := D) n)

/-- Every cellular map gives a skeletal restriction at each level. -/
theorem skeletalRestriction_of_cellular {f : ContinuousMap X Y}
    (hf : IsCellularMap C D f) (n : ENat) :
    SkeletalRestriction (C := C) (D := D) hf n where
  mapsTo := hf n

/-- The identity is a skeletal restriction at every level. -/
theorem skeletalRestriction_id (n : ENat) :
    SkeletalRestriction (C := C) (D := C) (cellular_id (C := C)) n where
  mapsTo := cellular_id (C := C) n

/-! ## Homotopy Extension Data -/

/-- Restriction of a map to the cells of dimension less than `n`. -/
abbrev restrictLT (C : Set X) [CWComplex C] (f : ContinuousMap X Y) (n : ENat) :
    ContinuousMap (CWComplex.skeletonLT C n : Set X) Y :=
  f.restrict (CWComplex.skeletonLT C n : Set X)

/-- A homotopy from `f` to `g` on the cells of dimension less than `n` together with an extension
to the cells of dimension `n`.  Whether an extension exists is the question that obstruction
theory answers. -/
structure HomotopyExtensionData (C : Set X) [CWComplex C] (f g : ContinuousMap X Y)
    (n : ENat) where
  /-- The homotopy on the cells of dimension less than `n`. -/
  partialHomotopy : (restrictLT C f n).Homotopy (restrictLT C g n)
  /-- The homotopy on the cells of dimension at most `n`. -/
  extended : (restrictLT C f (n + 1)).Homotopy (restrictLT C g (n + 1))
  /-- The second homotopy extends the first. -/
  extends_partial : ∀ (t : unitInterval) (x : X) (hx : x ∈ (CWComplex.skeletonLT C n : Set X)),
    extended (t, ⟨x, CWComplex.skeletonLT_mono le_self_add hx⟩) = partialHomotopy (t, ⟨x, hx⟩)

/-- The constant homotopy extends to the next skeleton by the constant homotopy. -/
noncomputable def homotopyExtension_trivial (f : ContinuousMap X Y) (n : ENat) :
    HomotopyExtensionData C f f n where
  partialHomotopy := .refl _
  extended := .refl _
  extends_partial := fun _ _ _ => rfl

omit [T2Space Y] in
/-- The extension of the constant homotopy doesn't move any point. -/
theorem homotopyExtension_trivial_vanishes (f : ContinuousMap X Y) (n : ENat)
    (t : unitInterval) (x : (CWComplex.skeletonLT C (n + 1) : Set X)) :
    (homotopyExtension_trivial (C := C) f n).extended (t, x) = f x :=
  rfl

omit [T2Space Y] in
/-- An extension joins `f x` to `g x` for the points of the new cells. -/
theorem HomotopyExtensionData.joined {f g : ContinuousMap X Y} {n : ENat}
    (H : HomotopyExtensionData C f g n) {x : X}
    (hx : x ∈ (CWComplex.skeletonLT C (n + 1) : Set X)) : Joined (f x) (g x) :=
  ⟨{ toFun := fun t => H.extended (t, ⟨x, hx⟩)
     continuous_toFun := by fun_prop
     source' := H.extended.apply_zero _
     target' := H.extended.apply_one _ }⟩

omit [T2Space Y] in
/-- If `f` and `g` send a point of the new cells to different path components, no homotopy
extends. -/
theorem homotopyExtension_isEmpty {f g : ContinuousMap X Y} {n : ENat} {x : X}
    (hx : x ∈ (CWComplex.skeletonLT C (n + 1) : Set X)) (h : ¬ Joined (f x) (g x)) :
    IsEmpty (HomotopyExtensionData C f g n) :=
  ⟨fun H => h (H.joined hx)⟩

/-! ## Uniqueness -/

/-- Two approximations of the same map are homotopic to each other. -/
noncomputable def cwApproximation_homotopy
    {f : ContinuousMap X Y}
    (a₁ a₂ : CWApproximationData (C := C) (D := D) f) : HomotopyOn C D a₁.map a₂.map :=
  a₁.homotopic.trans a₂.homotopic.symm

/-- The homotopy of an approximation with itself, along `f` and back. -/
noncomputable def cwApproximation_homotopy_refl
    {f : ContinuousMap X Y}
    (a : CWApproximationData (C := C) (D := D) f) : HomotopyOn C D a.map a.map :=
  cwApproximation_homotopy (C := C) (D := D) a a

/-- Going along `f` and back is homotopic to staying, at every point. -/
theorem cwApproximation_homotopy_refl_toEq
    {f : ContinuousMap X Y}
    (a : CWApproximationData (C := C) (D := D) f) (x : C) :
    ((a.homotopic.track x).trans (a.homotopic.track x).symm).Homotopic
      (_root_.Path.refl (a.map x)) :=
  ⟨(_root_.Path.Homotopy.reflTransSymm _).symm⟩

/-! ## Approximation of Inclusions -/

/-- When C ⊆ D via an inclusion that is cellular, the inclusion
    approximates itself. -/
noncomputable def cwApproximation_inclusion
    {ι : ContinuousMap X Y}
    (hι : IsCellularMap C D ι) :
    CWApproximationData (C := C) (D := D) ι :=
  cwApproximation_of_cellular (C := C) (D := D) hι

/-! ## Properties of Cellular Identity -/

/-- The identity approximation has the identity as its cellular map. -/
theorem cwApproximation_id_map :
    (cwApproximation_id (C := C)).map = ContinuousMap.id X := rfl

/-- The homotopy of the identity approximation doesn't move any point. -/
theorem cwApproximation_id_path_toEq (x : C) :
    cwApproximation_path (cwApproximation_id (C := C)) x = _root_.Path.refl (x : X) := rfl

/-! ## Relative CW Approximation -/

/-- Cellular approximation relative to a subcomplex `K` on which `f` is already cellular: the
homotopy doesn't move the points of `K` (Hatcher, Theorem 4.8). -/
structure RelativeCWApproximation (K : CWComplex.Subcomplex C) {f : ContinuousMap X Y}
    (hf_sub : ∀ n : ENat, Set.MapsTo f ((K : Set X) ∩ CWComplex.skeleton (C := C) n)
      (CWComplex.skeleton (C := D) n)) where
  /-- The approximating map. -/
  approx : CWApproximationData (C := C) (D := D) f
  /-- The homotopy is constant on the subcomplex. -/
  agreement : ∀ (t : unitInterval) (x : C), (x : X) ∈ K → approx.homotopic (t, x) = f x

/-- The approximation agrees with `f` on the subcomplex. -/
noncomputable def RelativeCWApproximation.agree {K : CWComplex.Subcomplex C}
    {f : ContinuousMap X Y}
    {hf : ∀ n : ENat, Set.MapsTo f ((K : Set X) ∩ CWComplex.skeleton (C := C) n)
      (CWComplex.skeleton (C := D) n)}
    (R : RelativeCWApproximation (D := D) K hf) (x : C) (hx : (x : X) ∈ K) :
    Path (R.approx.map x) (f x) :=
  Path.stepChain ((R.approx.homotopic.apply_zero x).symm.trans (R.agreement 0 x hx))

/-- A map that is cellular on the whole complex has a relative approximation for every
subcomplex, itself. -/
noncomputable def relativeCWApproximation_of_cellular (K : CWComplex.Subcomplex C)
    {f : ContinuousMap X Y} (hf : IsCellularMap C D f) :
    RelativeCWApproximation (C := C) (D := D) K (f := f) (fun n _ hx => hf n hx.2) where
  approx := cwApproximation_of_cellular (C := C) (D := D) hf
  agreement := fun _ _ _ => rfl

/-! ## CW approximation of a space -/

/-- A CW approximation of a space `W`: a CW complex with a weak homotopy equivalence to `W`
(Hatcher, Section 4.1). -/
structure SpaceCWApproximation (W : Type v) [TopologicalSpace W] : Type (max (u + 1) v) where
  /-- The complex. -/
  complex : Type u
  /-- Its topology. -/
  [top : TopologicalSpace complex]
  /-- It is a Hausdorff space. -/
  [t2 : T2Space complex]
  /-- Its cells. -/
  [cw : CWComplex (Set.univ : Set complex)]
  /-- The map to `W`. -/
  map : ContinuousMap complex W
  /-- The map is a weak homotopy equivalence. -/
  weakEquiv : Homotopy.TopologicalHomotopyGroups.IsWeakEquiv map

/-- A CW complex is a CW approximation of itself. -/
noncomputable def SpaceCWApproximation.self (X : Type u) [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] : SpaceCWApproximation.{u, u} X where
  complex := X
  map := ContinuousMap.id X
  weakEquiv := .id X

/-- The groups of a space and of its CW approximation are isomorphic in positive degrees. -/
noncomputable def SpaceCWApproximation.piEquiv {W : Type v} [TopologicalSpace W]
    (A : SpaceCWApproximation.{u, v} W) (n : ℕ) (x : A.complex) :
    letI := A.top
    HomotopyGroup (Fin (n + 1)) A.complex x ≃* HomotopyGroup (Fin (n + 1)) W (A.map x) :=
  letI := A.top
  MulEquiv.ofBijective (Homotopy.TopologicalHomotopyGroups.piHom (Fin (n + 1)) A.map rfl)
    (A.weakEquiv.bijective (n + 1) x)

/-! ## Path Coherence for CW Structures -/

/-- Path coherence: cellular_id is indeed cellular. -/
theorem cellular_id_coherence (n : ENat) (x : X)
    (hx : x ∈ CWComplex.skeleton (C := C) n) :
    (ContinuousMap.id X) x ∈ CWComplex.skeleton (C := C) n :=
  hx

/-- Path coherence: cellular_comp preserves skeleton membership. -/
theorem cellular_comp_coherence
    {f : ContinuousMap X Y} {g : ContinuousMap Y Z}
    (hf : IsCellularMap C D f) (hg : IsCellularMap D E g)
    (n : ENat) (x : X) (hx : x ∈ CWComplex.skeleton (C := C) n) :
    g (f x) ∈ CWComplex.skeleton (C := E) n :=
  cellular_comp (C := C) (D := D) (E := E) hf hg n hx

/-- The path of a point during the homotopy from the approximation to `f`, the same as
`cwApproximation_path`. -/
noncomputable def cwApproximation_two_step_path
    {f : ContinuousMap X Y}
    (a : CWApproximationData (C := C) (D := D) f) (x : C) :
    _root_.Path (a.map x) (f x) :=
  a.homotopic.track x

end CWApproximation
end Path
end ComputationalPaths
