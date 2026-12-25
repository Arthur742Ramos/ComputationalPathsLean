/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.AlgebraicGeometry.Deformation.MaurerCartanPaths
import ComputationalPaths.AlgebraicGeometry.Deformation.LInfinityPaths
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Associator

/-!
# The L-infinity algebra of a differential

The L-infinity algebra of a differential in a ring: the differential of an odd element
is the anticommutator with `D`, that of an even element is the commutator. The bracket of
two odd elements is the anticommutator `x y + y x`, and `x x` is half of the bracket of `x`
with itself. The Maurer-Cartan elements are those of `MaurerCartanPaths`.

## Key Results

- `ofDifferential`: the L-infinity algebra of a differential
- `curvatureAgrees`, `toLInfinityMaurerCartan`: the two notions of a solution agree
- `differential_squared`: the square of the differential is the commutator with `D²`
- `no_data_of_idempotent`: it isn't zero for an idempotent matrix
-/

namespace ComputationalPaths
namespace Deformation

open Path

universe u

variable {R : Type u} [Ring R]

/-- The differential of an odd element. -/
def oddDifferential (D : R) : R →+ R := AddMonoidHom.mulLeft D + AddMonoidHom.mulRight D

/-- The differential of an even element. -/
def evenDifferential (D : R) : R →+ R := AddMonoidHom.mulLeft D - AddMonoidHom.mulRight D

/-- The square of the differential is the commutator with `D²`. -/
noncomputable def differential_squared (D x : R) :
    Path (evenDifferential D (oddDifferential D x)) (D * D * x - x * (D * D)) :=
  Path.stepChain (by
    show D * (D * x + x * D) - (D * x + x * D) * D = _
    rw [mul_add, add_mul]
    simp only [mul_assoc]
    abel)

/-- The L-infinity algebra of a differential. The bracket of two odd elements is the
anticommutator, that of an odd and an even element is the commutator. -/
noncomputable def ofDifferential (D : R) (hD : D * D = 0) :
    LInfinityPaths.LInfinityPathData R R R where
  l1 := oddDifferential D
  l1' := evenDifferential D
  l2 := AddMonoidHom.mul + AddMonoidHom.mul.flip
  square := fun x => x * x
  l2' := AddMonoidHom.mul - AddMonoidHom.mul.flip
  squareAdd := fun x y => Path.stepChain (by
    show (x + y) * (x + y) = x * x + y * y + (x * y + y * x)
    rw [add_mul, mul_add, mul_add]
    abel)
  bracketSelf := fun _ => Path.refl _
  l1Squared := fun x => Path.trans (differential_squared D x)
    (Path.stepChain (by rw [hD, zero_mul, mul_zero, sub_zero]))
  leibniz := fun x => Path.stepChain (by
    show D * (x * x) - x * x * D = -(x * (D * x + x * D) - (D * x + x * D) * x)
    rw [mul_add, add_mul]
    simp only [mul_assoc]
    abel)
  jacobi := fun x => Path.stepChain (by
    show x * (x * x) - x * x * x = 0
    rw [mul_assoc, sub_self])
  jacobiMixed := fun x y => Path.stepChain (by
    show x * (x * y + y * x) - (x * y + y * x) * x + (y * (x * x) - x * x * y) = 0
    rw [mul_add, add_mul]
    simp only [mul_assoc]
    abel)

/-- The two curvatures agree. -/
noncomputable def curvatureAgrees (D : R) (hD : D * D = 0) (x : R) :
    Path (LInfinityPaths.curvature (ofDifferential D hD) x) (MaurerCartanPaths.curvature D x) :=
  Path.refl _

/-- A solution for the ring is one for the L-infinity algebra. -/
noncomputable def toLInfinityMaurerCartan {D : R} (hD : D * D = 0)
    (mc : MaurerCartanPaths.MaurerCartanElement D) :
    LInfinityPaths.MaurerCartanElement (ofDifferential D hD) where
  element := mc.element
  equation := Path.trans (curvatureAgrees D hD mc.element) mc.equation

/-- A solution for the L-infinity algebra deforms `D` to a differential. -/
theorem deformed_differential {D : R} (hD : D * D = 0)
    (mc : LInfinityPaths.MaurerCartanElement (ofDifferential D hD)) :
    (D + mc.element) * (D + mc.element) = 0 :=
  (MaurerCartanPaths.isMaurerCartan_iff hD _).1
    ((curvatureAgrees D hD mc.element).toEq.symm.trans mc.equation.toEq)

/-- For an idempotent matrix instead of a differential no L-infinity algebra has these
differentials. -/
theorem no_data_of_idempotent :
    ¬ ∃ L : LInfinityPaths.LInfinityPathData (Matrix (Fin 2) (Fin 2) Int)
        (Matrix (Fin 2) (Fin 2) Int) (Matrix (Fin 2) (Fin 2) Int),
      L.l1 = oddDifferential !![1, 0; 0, 0] ∧ L.l1' = evenDifferential !![1, 0; 0, 0] := by
  rintro ⟨L, h1, h2⟩
  have h := (L.l1Squared !![0, 1; 0, 0]).toEq
  rw [h1, h2, (differential_squared _ _).toEq] at h
  exact absurd h (by decide)

end Deformation
end ComputationalPaths
