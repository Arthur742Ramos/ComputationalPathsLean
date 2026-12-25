/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Calibration Geometry

This module has two parts.  The first is the calibration argument of Harvey and Lawson, for
chains cut into pieces: a calibrated chain has the least volume among its competitors.  The
second is the calibrations of planes in ℂ²: the Kähler form and the real part of
`dz₁ ∧ dz₂`, on planes spanned by two integer vectors.

## Mathematical Background

A calibration is a closed p-form `φ` with `φ|_ξ ≤ vol_ξ` for all oriented tangent p-planes
`ξ`.  The planes on which equality holds are the calibrated planes.  For the Kähler form of
ℂ² these are the complex lines, and for `Re(dz₁ ∧ dz₂)` the special Lagrangian planes.

## Main results

- `CalibratedChain.volume_le`: a calibrated chain has the least volume among its competitors
- `kahler_sq_le_areaSq`: Wirtinger's inequality for planes in ℂ²
- `kahler_calibrated_iff`: equality holds exactly for complex lines
- `reVolume_sq_le_areaSq`, `reVolume_calibrated_iff`: `Re(dz₁ ∧ dz₂)` is a calibration, and
  equality holds exactly for special Lagrangian planes
- `real_plane_not_calibrated`: the real plane isn't calibrated by the Kähler form

The inequalities compare squares, so they don't see the orientation of the plane.

## References

- Harvey-Lawson, "Calibrated Geometries"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace CalibrationGeometry

/-! ## The calibration argument

A submanifold is cut into pieces.  Each piece has the integral of the calibration over
it and a volume. -/

/-- The integral of the calibration over the pieces. -/
def chainForm (c : List (Int × Int)) : Int :=
  (c.map Prod.fst).sum

/-- The volume of the pieces. -/
def chainVolume (c : List (Int × Int)) : Int :=
  (c.map Prod.snd).sum

/-- If the calibration is at most the volume on each piece, it is so in total. -/
theorem chainForm_le_chainVolume (c : List (Int × Int)) (h : ∀ x ∈ c, x.1 ≤ x.2) :
    chainForm c ≤ chainVolume c := by
  induction c with
  | nil => exact le_refl _
  | cons a c ih =>
      have h1 := h a (List.mem_cons_self ..)
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [chainForm, chainVolume, List.map_cons, List.sum_cons] at *
      omega

/-- If the calibration is the volume on each piece, it is so in total. -/
theorem chainForm_eq_chainVolume (c : List (Int × Int)) (h : ∀ x ∈ c, x.1 = x.2) :
    chainForm c = chainVolume c := by
  induction c with
  | nil => rfl
  | cons a c ih =>
      have h1 := h a (List.mem_cons_self ..)
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [chainForm, chainVolume, List.map_cons, List.sum_cons] at *
      omega

/-- A calibrated chain: the calibration restricts to the volume form on each piece. -/
structure CalibratedChain where
  /-- The integral of the calibration and the volume, for each piece. -/
  pieces : List (Int × Int)
  /-- They agree. -/
  calibrated : ∀ x ∈ pieces, Path x.1 x.2

/-- A competitor of a calibrated chain. -/
structure Competitor (C : CalibratedChain) where
  /-- The integral of the calibration and the volume, for each piece. -/
  pieces : List (Int × Int)
  /-- The calibration has comass at most 1. -/
  comass_le_one : ∀ x ∈ pieces, x.1 ≤ x.2
  /-- The competitor is homologous, so the closed form has the same integral. -/
  homologous : Path (chainForm pieces) (chainForm C.pieces)

/-- The theorem of Harvey and Lawson: a calibrated chain has the least volume among
its competitors. -/
theorem CalibratedChain.volume_le (C : CalibratedChain) (T : Competitor C) :
    chainVolume C.pieces ≤ chainVolume T.pieces := by
  have h1 := chainForm_eq_chainVolume C.pieces (fun x hx => (C.calibrated x hx).toEq)
  have h2 := chainForm_le_chainVolume T.pieces T.comass_le_one
  have h3 := T.homologous.toEq
  omega

/-- A competitor with the same volume is calibrated too. -/
theorem CalibratedChain.calibrated_of_volume_eq (C : CalibratedChain) (T : Competitor C)
    (h : chainVolume T.pieces = chainVolume C.pieces) : ∀ x ∈ T.pieces, x.1 = x.2 := by
  have h1 := chainForm_eq_chainVolume C.pieces (fun x hx => (C.calibrated x hx).toEq)
  have h3 := T.homologous.toEq
  have h4 : chainForm T.pieces = chainVolume T.pieces := by omega
  have key : ∀ c : List (Int × Int), (∀ x ∈ c, x.1 ≤ x.2) →
      chainForm c = chainVolume c → ∀ x ∈ c, x.1 = x.2 := by
    intro c
    induction c with
    | nil => exact fun _ _ x hx => absurd hx (List.not_mem_nil)
    | cons a c ih =>
        intro hc he x hx
        have ha := hc a (List.mem_cons_self ..)
        have hc' : ∀ x ∈ c, x.1 ≤ x.2 := fun x hx => hc x (List.mem_cons_of_mem _ hx)
        have hle := chainForm_le_chainVolume c hc'
        simp only [chainForm, chainVolume, List.map_cons, List.sum_cons] at he hle
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact ih hc' (by simp only [chainForm, chainVolume]; omega) x hx
  exact key T.pieces T.comass_le_one h4

/-! ## Wirtinger's inequality in dimension four

The Kähler form of ℂ² is a calibration.  The planes are spanned by two integer
vectors. -/

/-- A vector of ℂ² with integer coordinates `(x₁ + i y₁, x₂ + i y₂)`. -/
@[ext] structure Vec4 where
  /-- Real part of the first coordinate. -/
  x1 : Int
  /-- Imaginary part of the first coordinate. -/
  y1 : Int
  /-- Real part of the second coordinate. -/
  x2 : Int
  /-- Imaginary part of the second coordinate. -/
  y2 : Int

/-- The inner product. -/
def inner4 (u v : Vec4) : Int :=
  u.x1 * v.x1 + u.y1 * v.y1 + u.x2 * v.x2 + u.y2 * v.y2

/-- Multiplication by `i`. -/
def rotate (u : Vec4) : Vec4 :=
  ⟨-u.y1, u.x1, -u.y2, u.x2⟩

/-- The Kähler form `ω`. -/
def kahler (u v : Vec4) : Int :=
  u.x1 * v.y1 - u.y1 * v.x1 + (u.x2 * v.y2 - u.y2 * v.x2)

/-- The real part of the holomorphic volume form `dz₁ ∧ dz₂`. -/
def reVolume (u v : Vec4) : Int :=
  u.x1 * v.x2 - u.x2 * v.x1 - (u.y1 * v.y2 - u.y2 * v.y1)

/-- Its imaginary part. -/
def imVolume (u v : Vec4) : Int :=
  u.x1 * v.y2 - u.y2 * v.x1 + (u.y1 * v.x2 - u.x2 * v.y1)

/-- The square of the area of the parallelogram spanned by two vectors. -/
def areaSq (u v : Vec4) : Int :=
  inner4 u u * inner4 v v - inner4 u v ^ 2

/-- The squared area is the sum of the squares of the three forms. -/
theorem areaSq_eq (u v : Vec4) :
    areaSq u v = kahler u v ^ 2 + reVolume u v ^ 2 + imVolume u v ^ 2 := by
  unfold areaSq kahler reVolume imVolume inner4
  ring

/-- Wirtinger's inequality: the Kähler form is at most the area. -/
theorem kahler_sq_le_areaSq (u v : Vec4) : kahler u v ^ 2 ≤ areaSq u v := by
  rw [areaSq_eq]
  nlinarith [sq_nonneg (reVolume u v), sq_nonneg (imVolume u v)]

/-- Equality holds exactly when `dz₁ ∧ dz₂` vanishes on the plane, so that the plane is
a complex line. -/
theorem kahler_calibrated_iff (u v : Vec4) :
    kahler u v ^ 2 = areaSq u v ↔ reVolume u v = 0 ∧ imVolume u v = 0 := by
  rw [areaSq_eq]
  constructor
  · intro h
    constructor
    · exact pow_eq_zero_iff (two_ne_zero) |>.1
        (by nlinarith [sq_nonneg (reVolume u v), sq_nonneg (imVolume u v)])
    · exact pow_eq_zero_iff (two_ne_zero) |>.1
        (by nlinarith [sq_nonneg (reVolume u v), sq_nonneg (imVolume u v)])
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    ring

/-- The plane of `u` and `i u` is calibrated by the Kähler form. -/
noncomputable def kahler_complex_line (u : Vec4) :
    Path (kahler u (rotate u) ^ 2) (areaSq u (rotate u)) :=
  Path.stepChain (by
    unfold kahler areaSq rotate inner4
    ring)

/-! ## Special Lagrangian planes -/

/-- The real part of `dz₁ ∧ dz₂` is at most the area. -/
theorem reVolume_sq_le_areaSq (u v : Vec4) : reVolume u v ^ 2 ≤ areaSq u v := by
  rw [areaSq_eq]
  nlinarith [sq_nonneg (kahler u v), sq_nonneg (imVolume u v)]

/-- Equality holds exactly when the plane is Lagrangian and the imaginary part vanishes on
it: the planes calibrated by `Re(dz₁ ∧ dz₂)` are the special Lagrangian ones. -/
theorem reVolume_calibrated_iff (u v : Vec4) :
    reVolume u v ^ 2 = areaSq u v ↔ kahler u v = 0 ∧ imVolume u v = 0 := by
  rw [areaSq_eq]
  constructor
  · intro h
    constructor
    · exact pow_eq_zero_iff (two_ne_zero) |>.1
        (by nlinarith [sq_nonneg (kahler u v), sq_nonneg (imVolume u v)])
    · exact pow_eq_zero_iff (two_ne_zero) |>.1
        (by nlinarith [sq_nonneg (kahler u v), sq_nonneg (imVolume u v)])
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    ring

/-- A Lagrangian plane on which the imaginary part vanishes is calibrated by the real
part of `dz₁ ∧ dz₂`. -/
noncomputable def special_lagrangian_plane (u v : Vec4) (hL : Path (kahler u v) 0)
    (hIm : Path (imVolume u v) 0) : Path (reVolume u v ^ 2) (areaSq u v) :=
  Path.stepChain ((reVolume_calibrated_iff u v).2 ⟨hL.toEq, hIm.toEq⟩)

/-- The real plane has area 1 and Kähler form 0.  So it is not calibrated by the Kähler
form, and Wirtinger's inequality is strict there. -/
theorem real_plane_not_calibrated :
    kahler ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ ^ 2 < areaSq ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ := by
  decide

/-- It is special Lagrangian. -/
theorem real_plane_special :
    kahler ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ = 0 ∧ imVolume ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ = 0 ∧
      reVolume ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ = 1 := by
  decide

end CalibrationGeometry
end Topology
end Path
end ComputationalPaths
