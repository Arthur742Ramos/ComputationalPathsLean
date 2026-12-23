/-
# Cobordism Computations

Interfaces for Thom's calculation of MO, Milnor's calculation of MU and the oriented
cobordism ring (MSO), together with a computation of the Todd genus on curves and
surfaces.

## Key Results

| Definition | Description |
|-----------|-------------|
| `ThomMOComputation` | Thom: Stiefel-Whitney numbers separate cobordism classes |
| `MilnorMUComputation` | Milnor: the rank of `MU_2n` is the number of partitions of `n` |
| `MSOComputation` | The rational rank of `MSO_n` |
| `ToddGenus` | An additive and multiplicative genus with value one on `CP¹` and `CP²` |
| `ToddGenus.surface_eq` | Such a genus is `(c₁² + c₂) / 12` on surfaces |
| `ToddGenus.curves` | On `Σg × Σh` it is `(1 - g) (1 - h)` |

The Todd genus lives on complex cobordism.  A stably complex curve is given here by its
Chern number `c₁`, and a surface by its Chern numbers `(c₁², c₂)`.

## References

- Thom, "Quelques proprietes globales des varietes differentiables"
- Milnor, "On the cobordism ring Omega* and a complex analogue"
- Quillen, "On the Formal Group Laws of Unoriented and Complex Cobordism"
- Hirzebruch, "Topological Methods in Algebraic Geometry"
- Stong, "Notes on Cobordism Theory"
-/

import ComputationalPaths.Path.Homotopy.CobordismTheory
import ComputationalPaths.Path.Homotopy.ThomSpectra
import ComputationalPaths.Path.Homotopy.FormalGroupLaw
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace CobordismComputation

open CobordismTheory ThomSpectra FormalGroupLaw

universe u

/-! ## Partitions -/

/-- The number of partitions of `n` into parts of size at most `k`. -/
def partitionsUpTo : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    partitionsUpTo (n + 1) k + if k ≤ n then partitionsUpTo (n - k) (k + 1) else 0
termination_by n k => (n, k)

/-- The number of partitions of `n`. -/
def partitions (n : Nat) : Nat := partitionsUpTo n n

/-- The first values: `1, 1, 2, 3, 5, 7`. -/
theorem partitions_values :
    (List.range 6).map partitions = [1, 1, 2, 3, 5, 7] := by
  simp [partitions, partitionsUpTo, List.range, List.range.loop]

/-! ## Thom's computation of MO -/

/-- Thom's MO computation data, for a class `𝒢` of manifolds.  Thom's theorem is about smooth
manifolds.  A `ManifoldClass` doesn't record smooth structures, so the theorem itself is not
one of these cases (see `CobordismTheory.unorientedRing`). -/
structure ThomMOComputation.{u_1, u_2} (𝒢 : BordismTheory.ManifoldClass.{u_2}) where
  /-- Thom spectrum MO. -/
  mo : CobordismTheory.ThomSpectrumMO.{u_1}
  /-- Coefficient groups Omega_*^O. -/
  coeff : Nat → Type (u + 1)
  /-- Pontryagin-Thom map into coefficients. -/
  ptMap : (n : Nat) → CobordismTheory.UnorientedCobordismGroup.{u_2} 𝒢 n → coeff n
  /-- The Stiefel-Whitney numbers of a cobordism class, indexed by partitions. -/
  swNumber : (n : Nat) → CobordismTheory.UnorientedCobordismGroup.{u_2} 𝒢 n → List Nat → Fin 2
  /-- Stiefel-Whitney numbers classify cobordism. -/
  sw_classify : ∀ n x y, swNumber n x = swNumber n y → x = y
  /-- Polynomial generator description of MO_* (recorded). -/
  structure_theorem : CobordismTheory.UnorientedStructureTheorem

/-- The computational path between two classes with the same Stiefel-Whitney numbers. -/
noncomputable def ThomMOComputation.sw_path {𝒢 : BordismTheory.ManifoldClass}
    (C : ThomMOComputation 𝒢) (n : Nat)
    (x y : CobordismTheory.UnorientedCobordismGroup 𝒢 n)
    (h : ∀ l, C.swNumber n x l = C.swNumber n y l) : Path x y :=
  Path.stepChain (C.sw_classify n x y (funext h))

/-! ## Milnor's computation of MU -/

/-- Milnor's MU computation data. -/
structure MilnorMUComputation.{u_1, u_2, u_3} where
  /-- Thom spectrum MU. -/
  mu : ThomSpectra.ThomSpectrumMU.{u_1}
  /-- Coefficient groups MU_*. -/
  coeff : Nat → Type (u + 1)
  /-- The rank of `MU_2n`. -/
  milnorRank : Nat → Nat
  /-- `MU_*` is polynomial on one generator in each even degree, so its rank counts
  partitions. -/
  milnor_basis : ∀ n, Path (milnorRank n) (partitions n)
  /-- Quillen's theorem linking MU_* with the Lazard ring. -/
  quillen : FormalGroupLaw.QuillenTheorem.{u_2, u_3}

/-- `MU_4` has rank two. -/
theorem MilnorMUComputation.rank_two (C : MilnorMUComputation) : C.milnorRank 2 = 2 := by
  rw [(C.milnor_basis 2).toEq]
  simp [partitions, partitionsUpTo]

/-! ## Oriented cobordism (MSO) -/

/-- Oriented cobordism computation data for MSO, for a class `𝒢` of manifolds with
orientations `𝒪`.  In the classical case an orientation in `𝒪` includes a smooth structure. -/
structure MSOComputation.{u_1, u_2} (𝒢 : BordismTheory.ManifoldClass.{u_2})
    (𝒪 : BordismTheory.OrientedClass.{u_2}) where
  /-- Thom spectrum MSO. -/
  mso : CobordismTheory.ThomSpectrumMSO.{u_1}
  /-- Coefficient groups Omega_*^{SO}. -/
  coeff : Nat → Type (u + 1)
  /-- Pontryagin-Thom map into coefficients. -/
  ptMap : (n : Nat) → CobordismTheory.OrientedCobordismGroup.{u_2} 𝒢 𝒪 n → coeff n
  /-- The rational rank of `Omega_n^{SO}`. -/
  rank : Nat → Nat
  /-- In degree `4 k` the Pontryagin numbers are indexed by the partitions of `k`. -/
  pontryagin_numbers : ∀ k, Path (rank (4 * k)) (partitions k)
  /-- In the other degrees oriented cobordism is torsion. -/
  torsion : ∀ n, n % 4 ≠ 0 → Path (rank n) 0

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
