/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Chern numbers of complex surfaces

A complex surface is represented by its two Chern numbers `(c₁², c₂)`.  Noether's
formula and the signature theorem are taken as the definition of a pair (Todd genus,
signature) for these numbers; neither theorem is proved here, and no surfaces are
constructed.  The Chern numbers of `CP²` are computed from binomial coefficients, and
those of a product of two curves are given by the product formula.

## Main results

- `SurfaceIndexTheorem.unique`: the Chern numbers determine the Todd genus and the
  signature
- `SurfaceIndexTheorem.four_todd`: `4 χ = σ + c₂`
- `projectivePlaneIndex`, `productOfCurvesIndex`: the values for `CP²` and for
  products of curves
- `projectivePlane_ne_product`: `CP²` is not a product of curves by these numbers
- `no_surface_nine_four`: some pairs of numbers are excluded by Noether's formula
- `curveGenus`: a multiplicative invariant of products of curves
- `partitions_values`: the first partition numbers

`Path/Homotopy/CobordismComputation.lean` derives the Todd genus of surfaces from curves
and a normalization (`ToddGenus.surface_eq`, `ToddGenus.curves`), and proves that it
agrees with `todd` of every `SurfaceIndexTheorem` (`ToddGenus.surface_eq_index`).
Bordism itself is in `Path/Topology/Cobordism.lean`.

## References

- Milnor-Stasheff, "Characteristic Classes"
- Hirzebruch, "Topological Methods in Algebraic Geometry"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace CharacteristicNumbers

universe u

/-! ## Partitions -/

/-- A partition of `n`: positive parts in decreasing order with sum `n`.  The Chern
numbers of a complex `n`-manifold are indexed by these. -/
structure Partition (n : Nat) where
  /-- The parts. -/
  parts : List Nat
  /-- The parts sum to `n`. -/
  sum_eq : parts.sum = n
  /-- Every part is positive. -/
  pos : ∀ i ∈ parts, 0 < i
  /-- The parts are listed in decreasing order. -/
  sorted : parts.Pairwise (· ≥ ·)

/-- The number of partitions of `n` into parts of size at most `k`, given by the usual
recursion.  That it counts the terms of `Partition n` is not proved here. -/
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

/-! ## Chern numbers of complex surfaces -/

/-- The Chern numbers of a complex surface. -/
@[ext] structure SurfaceChernNumbers where
  /-- The number `c₁²`. -/
  c1sq : Int
  /-- The number `c₂`, the Euler characteristic. -/
  c2 : Int

/-- The first Pontryagin number `p₁ = c₁² - 2 c₂`. -/
def SurfaceChernNumbers.p1 (S : SurfaceChernNumbers) : Int :=
  S.c1sq - 2 * S.c2

/-- A pair of numbers, a Todd genus and a signature, satisfying Noether's formula and
the signature theorem for the given Chern numbers.  The two formulas are assumed, not
proved. -/
structure SurfaceIndexTheorem (S : SurfaceChernNumbers) where
  /-- The Todd genus, the holomorphic Euler characteristic. -/
  todd : Int
  /-- The signature. -/
  signature : Int
  /-- Noether's formula `12 χ = c₁² + c₂`. -/
  noether : Path (12 * todd) (S.c1sq + S.c2)
  /-- The signature theorem `3 σ = p₁`. -/
  hirzebruch : Path (3 * signature) S.p1

/-- The Todd genus and the signature are determined by the Chern numbers. -/
theorem SurfaceIndexTheorem.unique {S : SurfaceChernNumbers}
    (I J : SurfaceIndexTheorem S) : I.todd = J.todd ∧ I.signature = J.signature := by
  have h1 := I.noether.toEq
  have h2 := J.noether.toEq
  have h3 := I.hirzebruch.toEq
  have h4 := J.hirzebruch.toEq
  constructor <;> omega

/-- The relation `4 χ = σ + e` between the Todd genus, the signature and the Euler
characteristic. -/
theorem SurfaceIndexTheorem.four_todd {S : SurfaceChernNumbers}
    (I : SurfaceIndexTheorem S) : 4 * I.todd = I.signature + S.c2 := by
  have h1 := I.noether.toEq
  have h3 := I.hirzebruch.toEq
  unfold SurfaceChernNumbers.p1 at h3
  omega

/-- The Chern number of `CPⁿ` for a partition, up to the sign that is always positive:
the total Chern class is `(1 + x)^(n + 1)`, so `c_i = C(n + 1, i) x^i`. -/
def cpChern (n : Nat) (p : Partition n) : Int :=
  ((p.parts.map (fun i => (n + 1).choose i)).prod : Nat)

/-- The Chern numbers of the projective plane. -/
def projectivePlane : SurfaceChernNumbers where
  c1sq := cpChern 2 ⟨[1, 1], rfl, by decide, by decide⟩
  c2 := cpChern 2 ⟨[2], rfl, by decide, by decide⟩

/-- They are 9 and 3. -/
theorem projectivePlane_values : projectivePlane = ⟨9, 3⟩ := by
  have h1 : cpChern 2 ⟨[1, 1], rfl, by decide, by decide⟩ = 9 := by decide
  have h2 : cpChern 2 ⟨[2], rfl, by decide, by decide⟩ = 3 := by decide
  unfold projectivePlane
  rw [h1, h2]

/-- The projective plane has Todd genus 1 and signature 1. -/
noncomputable def projectivePlaneIndex : SurfaceIndexTheorem projectivePlane where
  todd := 1
  signature := 1
  noether := Path.stepChain (by rw [projectivePlane_values]; decide)
  hirzebruch := Path.stepChain (by rw [projectivePlane_values]; decide)

/-- The Chern numbers of a product of two curves of genus `g` and `h`. -/
def productOfCurves (g h : Nat) : SurfaceChernNumbers where
  c1sq := 8 * (1 - (g : Int)) * (1 - (h : Int))
  c2 := (2 - 2 * (g : Int)) * (2 - 2 * (h : Int))

/-- A product of curves has signature 0, and its Todd genus is the product of the Todd
genera `1 - g` and `1 - h`. -/
noncomputable def productOfCurvesIndex (g h : Nat) :
    SurfaceIndexTheorem (productOfCurves g h) where
  todd := (1 - (g : Int)) * (1 - (h : Int))
  signature := 0
  noether := Path.stepChain (by unfold productOfCurves; ring)
  hirzebruch := Path.stepChain (by unfold productOfCurves SurfaceChernNumbers.p1; ring)

/-- The projective plane doesn't have the Chern numbers of a product of curves. -/
theorem projectivePlane_ne_product (g h : Nat) :
    projectivePlane ≠ productOfCurves g h := by
  intro he
  have h2 : ∀ S : SurfaceChernNumbers, S = productOfCurves g h →
      ∀ I : SurfaceIndexTheorem S, I.signature = 0 := by
    rintro S rfl I
    exact (I.unique (productOfCurvesIndex g h)).2
  have h3 : projectivePlaneIndex.signature = 0 := h2 _ he _
  exact absurd (show (1 : Int) = 0 from h3) (by decide)

/-- No complex surface has Chern numbers 9 and 4: Noether's formula would give a
fractional Todd genus. -/
theorem no_surface_nine_four : ¬ Nonempty (SurfaceIndexTheorem ⟨9, 4⟩) := by
  rintro ⟨I⟩
  have h : 12 * I.todd = 13 := I.noether.toEq
  omega

/-! ## Multiplicative invariants -/

/-- A multiplicative invariant of a class of manifolds that is closed under products.
A genus in the usual sense is also additive and vanishes on boundaries; neither is asked
here. -/
structure Genus where
  /-- The manifolds of each dimension. -/
  manifold : Nat → Type u
  /-- The product. -/
  prod : {m n : Nat} → manifold m → manifold n → manifold (m + n)
  /-- Target ring. -/
  target : Type u
  /-- Its multiplication. -/
  targetMul : target → target → target
  /-- The genus of a manifold. -/
  genusValue : {n : Nat} → manifold n → target
  /-- Multiplicativity: φ(M × N) = φ(M) · φ(N). -/
  multiplicative : ∀ {m n : Nat} (M : manifold m) (N : manifold n),
    Path (genusValue (prod M N)) (targetMul (genusValue M) (genusValue N))

/-- Products of `n` curves, given by the list of genera. -/
def CurveProduct (n : Nat) : Type :=
  {l : List Nat // l.length = n}

/-- The product of two such products. -/
def CurveProduct.prod {m n : Nat} (M : CurveProduct m) (N : CurveProduct n) :
    CurveProduct (m + n) :=
  ⟨M.1 ++ N.1, by rw [List.length_append, M.2, N.2]⟩

/-- An invariant of curves gives a multiplicative invariant of products of curves. -/
noncomputable def curveGenus (φ : Nat → Int) : Genus.{0} where
  manifold := CurveProduct
  prod := CurveProduct.prod
  target := Int
  targetMul := fun x y => x * y
  genusValue := fun M => (M.1.map φ).prod
  multiplicative := fun M N => Path.stepChain (by
    show ((M.1 ++ N.1).map φ).prod = _
    rw [List.map_append, List.prod_append])

/-- The Todd genus on products of curves. -/
noncomputable def toddCurveGenus : Genus.{0} :=
  curveGenus (fun g => 1 - (g : Int))

/-- On a product of two curves it agrees with Noether's formula. -/
noncomputable def toddCurveGenus_eq (g h : Nat) :
    Path (toddCurveGenus.genusValue (n := 2) (⟨[g, h], rfl⟩ : CurveProduct 2))
      (productOfCurvesIndex g h).todd :=
  Path.stepChain (by
    show (([g, h] : List Nat).map (fun x : Nat => 1 - (x : Int))).prod = _
    simp [productOfCurvesIndex])

/-- The sum of the genera of the factors is not multiplicative, so it is not a
multiplicative invariant. -/
theorem sum_of_genera_not_multiplicative :
    ¬ ∀ (M N : CurveProduct 1), ((M.prod N).1.sum : Nat) = M.1.sum * N.1.sum := by
  intro h
  have h1 : (([1] ++ [1] : List Nat)).sum = [1].sum * [1].sum := h ⟨[1], rfl⟩ ⟨[1], rfl⟩
  exact absurd h1 (by decide)

end CharacteristicNumbers
end Topology
end Path
end ComputationalPaths
