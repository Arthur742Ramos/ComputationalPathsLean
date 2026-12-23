import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Group.Nat.Units
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Log geometry paths: logarithmic structures

A chart of a logarithmic structure is a homomorphism of monoids. The charts are recorded
with `Path` witnesses, their normalizations with `Path.Step`, and the derived coherences
with `RwEq`.

The example is a divisor with two components in the spectrum of the integers, given by the
primes 2 and 3: a pair `(a, b)` of multiplicities goes to `2ᵃ 3ᵇ`.

## Key Results

- `powerPath`: a chart sends multiples to powers
- `divisorChart`: the example
- `divisorChart_eq_one_iff`: only `(0, 0)` goes to a unit, which is the logarithmic condition
- `divisorChart_injective`: the multiplicities are determined by the number
- `sum_not_chart`: `2ᵃ + 3ᵇ` isn't a chart
-/

namespace ComputationalPaths
namespace Log
namespace LogStructuresPaths

open Path

universe u

/-- Domain-specific rewrite tags for logarithmic-structure coherence moves. -/
inductive LogStructureStep : Type
  | chartMul
  | chartUnit
  | transport

/-- Minimal logarithmic-structure data with chart and path-preserving transport. -/
structure LogStructurePathData (Obj Monoid : Type u) where
  chart : Obj → Monoid
  strataMul : Obj → Obj → Obj
  monoidMul : Monoid → Monoid → Monoid
  unitObj : Obj
  unitMonoid : Monoid
  chartMulPath :
    ∀ x y : Obj,
      Path (chart (strataMul x y)) (monoidMul (chart x) (chart y))
  chartUnitPath :
    Path (chart unitObj) unitMonoid
  transportChart :
    {x y : Obj} → Path x y → Path (chart x) (chart y)

namespace LogStructurePathData

variable {Obj Monoid : Type u} (L : LogStructurePathData Obj Monoid)

/-- Step witness: right-unit normalization for chart multiplicativity. -/
noncomputable def chartMul_step (x y : Obj) :
    Path.Step
      (Path.trans (L.chartMulPath x y)
        (Path.refl (L.monoidMul (L.chart x) (L.chart y))))
      (L.chartMulPath x y) :=
  Path.Step.trans_refl_right (L.chartMulPath x y)

noncomputable def chartMul_rweq (x y : Obj) :
    RwEq
      (Path.trans (L.chartMulPath x y)
        (Path.refl (L.monoidMul (L.chart x) (L.chart y))))
      (L.chartMulPath x y) :=
  rweq_of_step (L.chartMul_step x y)

/-- Step witness: right-unit normalization for the chart-unit comparison. -/
noncomputable def chartUnit_step :
    Path.Step
      (Path.trans L.chartUnitPath (Path.refl L.unitMonoid))
      L.chartUnitPath :=
  Path.Step.trans_refl_right L.chartUnitPath

noncomputable def chartUnit_rweq :
    RwEq
      (Path.trans L.chartUnitPath (Path.refl L.unitMonoid))
      L.chartUnitPath :=
  rweq_of_step (L.chartUnit_step)

/-- Step witness: right-unit normalization for chart transport along paths. -/
noncomputable def transportChart_step {x y : Obj} (p : Path x y) :
    Path.Step
      (Path.trans (L.transportChart p) (Path.refl (L.chart y)))
      (L.transportChart p) :=
  Path.Step.trans_refl_right (L.transportChart p)

noncomputable def transportChart_rweq {x y : Obj} (p : Path x y) :
    RwEq
      (Path.trans (L.transportChart p) (Path.refl (L.chart y)))
      (L.transportChart p) :=
  rweq_of_step (L.transportChart_step p)

noncomputable def chartUnit_cancel_rweq :
    RwEq
      (Path.trans (Path.symm L.chartUnitPath) L.chartUnitPath)
      (Path.refl L.unitMonoid) :=
  rweq_cmpA_inv_left L.chartUnitPath

/-- The chart sends the `n`-fold sum of an object to the `n`-fold product of its image. -/
noncomputable def powerPath (x : Obj) : (n : Nat) →
    Path (L.chart (Nat.rec L.unitObj (fun _ y => L.strataMul x y) n))
      (Nat.rec L.unitMonoid (fun _ y => L.monoidMul (L.chart x) y) n)
  | 0 => L.chartUnitPath
  | n + 1 => Path.trans (L.chartMulPath x _)
      (Path.congrArg (L.monoidMul (L.chart x)) (powerPath x n))

end LogStructurePathData

/-- The divisor with the components 2 and 3: multiplicities are added, and the numbers
`2ᵃ 3ᵇ` are multiplied. -/
noncomputable def divisorChart : LogStructurePathData (Nat × Nat) Nat where
  chart := fun x => 2 ^ x.1 * 3 ^ x.2
  strataMul := fun x y => (x.1 + y.1, x.2 + y.2)
  monoidMul := fun a b => a * b
  unitObj := (0, 0)
  unitMonoid := 1
  chartMulPath := fun x y => Path.stepChain (by
    show 2 ^ (x.1 + y.1) * 3 ^ (x.2 + y.2) = 2 ^ x.1 * 3 ^ x.2 * (2 ^ y.1 * 3 ^ y.2)
    ring)
  chartUnitPath := Path.stepChain rfl
  transportChart := fun p => Path.congrArg (fun x : Nat × Nat => 2 ^ x.1 * 3 ^ x.2) p

/-- The multiplicities are determined by the number. -/
theorem divisorChart_injective {x y : Nat × Nat} (h : divisorChart.chart x = divisorChart.chart y) :
    x = y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  have h' : 2 ^ a * 3 ^ b = 2 ^ c * 3 ^ d := h
  have key : ∀ m n k l : Nat, 2 ^ m * 3 ^ k = 2 ^ n * 3 ^ l → m ≤ n := fun m n k l e =>
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).1
      (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow m l (by decide)) ⟨3 ^ k, e.symm⟩)
  obtain rfl : a = c := le_antisymm (key _ _ _ _ h') (key _ _ _ _ h'.symm)
  have h1 := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h'
  rw [Nat.pow_right_injective (le_refl 3 |>.trans' (by decide)) h1]

/-- The only unit among the natural numbers is 1, and only the empty divisor goes to it. -/
theorem divisorChart_eq_one_iff (x : Nat × Nat) : IsUnit (divisorChart.chart x) ↔ x = (0, 0) := by
  rw [Nat.isUnit_iff]
  exact ⟨fun h => divisorChart_injective (h.trans rfl), fun h => h ▸ rfl⟩

/-- The sum `2ᵃ + 3ᵇ` isn't a chart. -/
theorem sum_not_chart :
    ¬ ∃ L : LogStructurePathData (Nat × Nat) Nat, L.chart = (fun x => 2 ^ x.1 + 3 ^ x.2) ∧
      L.unitObj = (0, 0) ∧ L.unitMonoid = 1 := by
  rintro ⟨L, h1, h2, h3⟩
  have h := L.chartUnitPath.toEq
  rw [h1, h2, h3] at h
  exact absurd h (by decide)

/-- Trivial instance instantiating the logarithmic-structure path interface. -/
noncomputable def trivialLogStructurePathData : LogStructurePathData PUnit Nat where
  chart := fun _ => 0
  strataMul := fun _ _ => PUnit.unit
  monoidMul := Nat.add
  unitObj := PUnit.unit
  unitMonoid := 0
  chartMulPath := fun _ _ => Path.refl 0
  chartUnitPath := Path.refl 0
  transportChart := fun _ => Path.refl 0

end LogStructuresPaths
end Log
end ComputationalPaths
