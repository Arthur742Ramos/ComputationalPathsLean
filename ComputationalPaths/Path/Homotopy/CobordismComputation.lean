/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Topology.CharacteristicNumbers
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The Todd genus of surfaces

A stably complex curve is given here by its Chern number `c₁`, and a surface by its Chern
numbers `(c₁², c₂)`.  An additive genus on these that is multiplicative on products of
curves and takes the value one on `CP¹` and `CP²` is determined by these conditions.  Such
a genus exists.

## Key Results

| Definition | Description |
|-----------|-------------|
| `ToddGenus` | An additive and multiplicative genus with value one on `CP¹` and `CP²` |
| `ToddGenus.surface_eq` | Such a genus is `(c₁² + c₂) / 12` on surfaces |
| `ToddGenus.curves` | On `Σg × Σh` it is `(1 - g) (1 - h)` |
| `ToddGenus.blow_up`, `ToddGenus.k3` | It is unchanged by blow-ups, and is two on a K3 |
| `ToddGenus.surface_eq_index` | It is the `todd` of `SurfaceIndexTheorem` |

The last one links this file with `Path/Topology/CharacteristicNumbers.lean`, where
Noether's formula is assumed and the Chern numbers of `CP²` are computed.

## References

- Hirzebruch, "Topological Methods in Algebraic Geometry"
- Stong, "Notes on Cobordism Theory"
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace CobordismComputation

open Topology.CharacteristicNumbers

/-! ## Todd genus -/

/-- The Chern numbers `(c₁², c₂)` of the product of two curves with Chern numbers `a` and
`b`: here `c₁² = 2 a b` and `c₂ = a b`. -/
def curveProduct (a b : Int) : Int × Int := (2 * (a * b), a * b)

/-- A genus on complex cobordism classes of curves and surfaces: additive, multiplicative
on products of curves, and one on `CP¹` and `CP²`.  The Chern number of `CP¹` is `2`, and
those of `CP²` are `(9, 3)`. -/
structure ToddGenus where
  /-- The genus of a curve. -/
  curve : Int →+ ℚ
  /-- The genus of a surface. -/
  surface : Int × Int →+ ℚ
  /-- The genus is multiplicative. -/
  multiplicative : ∀ a b, surface (curveProduct a b) = curve a * curve b
  /-- The genus of the projective line. -/
  projective_line : curve 2 = 1
  /-- The genus of the projective plane. -/
  projective_plane : surface (9, 3) = 1

/-- The genus of a curve is half of its Chern number. -/
theorem ToddGenus.curve_eq (T : ToddGenus) (c : Int) : T.curve c = c / 2 := by
  have h₁ : T.curve 2 = 2 * T.curve 1 := by
    rw [show (2 : Int) = 1 + 1 from rfl, map_add]
    ring
  have h₂ : T.curve c = c * T.curve 1 := by
    have h := map_zsmul T.curve c 1
    rwa [zsmul_eq_mul, zsmul_eq_mul, mul_one, Int.cast_id] at h
  have h₃ := T.projective_line
  rw [h₂, show T.curve 1 = 1 / 2 by linarith]
  ring

/-- The genus of a surface is `(c₁² + c₂) / 12`.  Multiplicativity and the values on
`CP¹` and `CP²` leave no other choice. -/
theorem ToddGenus.surface_eq (T : ToddGenus) (a b : Int) :
    T.surface (a, b) = (a + b) / 12 := by
  have lin : ∀ a b : Int, T.surface (a, b) = a * T.surface (1, 0) + b * T.surface (0, 1) := by
    intro a b
    have ha := map_zsmul T.surface a (1, 0)
    have hb := map_zsmul T.surface b (0, 1)
    have hab : ((a, b) : Int × Int) = a • (1, 0) + b • (0, 1) := by simp
    rw [hab, map_add, ha, hb, zsmul_eq_mul, zsmul_eq_mul]
  have h₁ : T.surface (8, 4) = 1 := by
    have h := T.multiplicative 2 2
    rw [T.projective_line] at h
    simpa [curveProduct] using h
  have h₂ := T.projective_plane
  rw [lin] at h₁ h₂
  push_cast at h₁ h₂
  rw [lin, show T.surface (1, 0) = 1 / 12 by linarith, show T.surface (0, 1) = 1 / 12 by linarith]
  ring

/-- The Todd genus. -/
noncomputable def toddGenus : ToddGenus where
  curve :=
    { toFun := fun c => c / 2
      map_zero' := by simp
      map_add' := fun a b => by push_cast; ring }
  surface :=
    { toFun := fun c => (c.1 + c.2) / 12
      map_zero' := by simp
      map_add' := fun a b => by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring }
  multiplicative := fun a b => by
    show ((2 * (a * b) : Int) + (a * b : Int) : ℚ) / 12 = a / 2 * (b / 2)
    push_cast
    ring
  projective_line := by
    show ((2 : Int) : ℚ) / 2 = 1
    norm_num
  projective_plane := by
    show (((9 : Int) : ℚ) + (3 : Int)) / 12 = 1
    norm_num

/-- The genus of `Σg × Σh` is `(1 - g) (1 - h)`.  The Chern number of `Σg` is `2 - 2 g`. -/
theorem ToddGenus.curves (T : ToddGenus) (g h : Int) :
    T.surface (curveProduct (2 - 2 * g) (2 - 2 * h)) = (1 - g) * (1 - h) := by
  rw [T.multiplicative, T.curve_eq, T.curve_eq]
  push_cast
  ring

/-- The genus of a product of curves as a computational path. -/
noncomputable def ToddGenus.curves_path (T : ToddGenus) (g h : Int) :
    Path (T.surface (curveProduct (2 - 2 * g) (2 - 2 * h))) ((1 - g) * (1 - h)) :=
  Path.stepChain (T.curves g h)

/-- Blowing up a point lowers `c₁²` by one and raises `c₂` by one, and it keeps the
genus. -/
theorem ToddGenus.blow_up (T : ToddGenus) (a b : Int) :
    T.surface (a - 1, b + 1) = T.surface (a, b) := by
  rw [T.surface_eq, T.surface_eq]
  push_cast
  ring

/-- A K3 surface has Chern numbers `(0, 24)` and genus two. -/
theorem ToddGenus.k3 (T : ToddGenus) : T.surface (0, 24) = 2 := by
  rw [T.surface_eq]
  norm_num

/-- On Chern numbers that satisfy Noether's formula, the genus is the Todd genus of the
index theorem.  So the formula assumed in `SurfaceIndexTheorem` is the one derived in
`ToddGenus.surface_eq`. -/
theorem ToddGenus.surface_eq_index (T : ToddGenus) {S : SurfaceChernNumbers}
    (I : SurfaceIndexTheorem S) : T.surface (S.c1sq, S.c2) = I.todd := by
  have h := _root_.congrArg (fun x : Int => (x : ℚ)) I.noether.toEq
  push_cast at h
  rw [T.surface_eq]
  linarith

/-- `(c₁² - c₂) / 12` is not the genus: it is wrong on `CP²`. -/
theorem ToddGenus.sign_matters (T : ToddGenus) :
    ¬ ∀ a b : Int, T.surface (a, b) = (a - b) / 12 := by
  intro h
  have h' := h 9 3
  rw [T.projective_plane] at h'
  norm_num at h'

end CobordismComputation
end Homotopy
end Path
end ComputationalPaths
