/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Ring.Units
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel

/-!
# Maurer-Cartan equations

Deformations of a differential `D` in a ring. An odd element `x` is a solution of the
Maurer-Cartan equation if its curvature `D x + x D + x x` is zero, and this holds
exactly if `D + x` is again a differential. The units of the ring act on the solutions.

## Key Results

- `curvatureSquare`: the curvature is `(D + x)²` if `D² = 0`
- `isMaurerCartan_iff`: solutions are the elements that deform `D` to a differential
- `gaugeCurvature`: a gauge transformation conjugates the curvature
- `gaugeMul`: gauge transformations are an action
- `gauge_not_invariant`: the curvature itself isn't invariant
- `swap_not_maurerCartan`: an element that isn't a solution

## References

- Manetti, "Deformation theory via differential graded Lie algebras"
-/

namespace ComputationalPaths
namespace Deformation
namespace MaurerCartanPaths

open Path

universe u

variable {R : Type u} [Ring R]

/-- The curvature of an odd element. -/
def curvature (D x : R) : R := D * x + x * D + x * x

/-- If `D` is a differential, the curvature of `x` is the square of `D + x`. -/
noncomputable def curvatureSquare {D : R} (hD : D * D = 0) (x : R) :
    Path (curvature D x) ((D + x) * (D + x)) :=
  Path.stepChain (by
    rw [add_mul, mul_add, mul_add, hD, zero_add, curvature]
    abel)

/-- An element whose curvature is zero. -/
structure MaurerCartanElement (D : R) where
  /-- The element. -/
  element : R
  /-- The Maurer-Cartan equation. -/
  equation : Path (curvature D element) 0

/-- An element solves the equation exactly if `D + x` is a differential. -/
theorem isMaurerCartan_iff {D : R} (hD : D * D = 0) (x : R) :
    curvature D x = 0 ↔ (D + x) * (D + x) = 0 := by
  rw [(curvatureSquare hD x).toEq]

/-- The identity of Bianchi: the curvature commutes with `D + x`. -/
noncomputable def bianchi {D : R} (hD : D * D = 0) (x : R) :
    Path ((D + x) * curvature D x) (curvature D x * (D + x)) :=
  Path.stepChain (by rw [(curvatureSquare hD x).toEq, mul_assoc])

/-! ## Gauge transformations -/

/-- The gauge transformation of `x` by a unit. -/
def gauge (D : R) (g : Rˣ) (x : R) : R := g * (D + x) * ↑g⁻¹ - D

/-- A gauge transformation conjugates the differential `D + x`. -/
theorem add_gauge (D : R) (g : Rˣ) (x : R) : D + gauge D g x = g * (D + x) * ↑g⁻¹ :=
  add_sub_cancel D _

/-- The transformation by 1 is the identity. -/
noncomputable def gaugeOne (D x : R) : Path (gauge D 1 x) x :=
  Path.stepChain (by
    rw [gauge, Units.val_one, one_mul, inv_one, Units.val_one, mul_one, add_sub_cancel_left])

/-- The transformation by a product is the composite. -/
noncomputable def gaugeMul (D : R) (g h : Rˣ) (x : R) :
    Path (gauge D (g * h) x) (gauge D g (gauge D h x)) :=
  Path.stepChain (by
    rw [gauge, gauge, add_gauge, mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc])

/-- A gauge transformation conjugates the curvature. -/
noncomputable def gaugeCurvature {D : R} (hD : D * D = 0) (g : Rˣ) (x : R) :
    Path (curvature D (gauge D g x)) (g * curvature D x * ↑g⁻¹) :=
  Path.stepChain (by
    rw [(curvatureSquare hD _).toEq, (curvatureSquare hD x).toEq, add_gauge]
    simp only [mul_assoc, Units.inv_mul_cancel_left])

/-- Gauge transformations send solutions to solutions. -/
noncomputable def MaurerCartanElement.gauge {D : R} (hD : D * D = 0) (g : Rˣ)
    (x : MaurerCartanElement D) : MaurerCartanElement D where
  element := MaurerCartanPaths.gauge D g x.element
  equation := Path.trans (gaugeCurvature hD g x.element)
    (Path.stepChain (by rw [x.equation.toEq, mul_zero, zero_mul]))

/-! ## Two by two matrices -/

/-- The differential `e₁ ↦ 0`, `e₂ ↦ e₁`. -/
def shift : Matrix (Fin 2) (Fin 2) Int := !![0, 1; 0, 0]

/-- It is a differential. -/
theorem shift_sq : shift * shift = 0 := by decide

/-- The negative of the differential is a solution: it deforms `D` to zero. -/
noncomputable def toZero : MaurerCartanElement shift where
  element := -shift
  equation := Path.stepChain (by decide)

/-- The transposed matrix isn't a solution. -/
theorem swap_not_maurerCartan : curvature shift !![0, 0; 1, 0] ≠ 0 := by decide

/-- The matrix that adds the second basis vector to the first, as a unit. -/
def shear : (Matrix (Fin 2) (Fin 2) Int)ˣ :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by decide, by decide⟩

/-- The curvature itself changes under a gauge transformation. -/
theorem gauge_not_invariant :
    curvature 0 (gauge 0 shear !![1, 0; 0, 0]) ≠ curvature 0 !![1, 0; 0, 0] := by
  decide

end MaurerCartanPaths
end Deformation
end ComputationalPaths
