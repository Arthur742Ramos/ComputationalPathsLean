/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Group.Nat.Units
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Logarithmic structures

A logarithmic structure on a ring is a homomorphism `α` from a commutative monoid to the
multiplicative monoid of the ring that restricts to a bijection from `α⁻¹` of the units to the
units. This module records the notion for a commutative monoid in place of the ring, so without
the sheaves of the definition for schemes. The laws are given by `Path`s, their normalizations by
`Path.Step`, and the derived coherences by `RwEq`.

The example is a divisor with two components in the spectrum of the integers, given by the
primes 2 and 3: a pair `(a, b)` of multiplicities goes to `2ᵃ 3ᵇ`. As a map to the natural
numbers it satisfies the condition on the units, as a map to the integers it doesn't.

## Key Results

- `powerPath`: a chart sends multiples to powers
- `unitPart_eq`: an element that goes to 1 is the unit
- `divisorChart`: the example
- `divisorChart_eq_one_iff`: only `(0, 0)` goes to a unit, which is the logarithmic condition
- `divisorChart_injective`: the multiplicities are determined by the number
- `sum_not_chart`: `2ᵃ + 3ᵇ` isn't a chart
- `integer_not_log`: with values in the integers `2ᵃ 3ᵇ` is a homomorphism, but not a logarithmic
  structure, because it doesn't reach the unit `-1`

## References

- Kato, "Logarithmic structures of Fontaine-Illusie"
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

/-- A logarithmic structure `chart` on a commutative monoid `Monoid`, with the commutative monoid
`Obj` as source. -/
structure LogStructurePathData (Obj Monoid : Type u) where
  chart : Obj → Monoid
  strataMul : Obj → Obj → Obj
  monoidMul : Monoid → Monoid → Monoid
  unitObj : Obj
  unitMonoid : Monoid
  strataAssocPath : ∀ x y z : Obj,
    Path (strataMul (strataMul x y) z) (strataMul x (strataMul y z))
  strataCommPath : ∀ x y : Obj, Path (strataMul x y) (strataMul y x)
  strataUnitPath : ∀ x : Obj, Path (strataMul x unitObj) x
  monoidAssocPath : ∀ a b c : Monoid,
    Path (monoidMul (monoidMul a b) c) (monoidMul a (monoidMul b c))
  monoidCommPath : ∀ a b : Monoid, Path (monoidMul a b) (monoidMul b a)
  monoidUnitPath : ∀ a : Monoid, Path (monoidMul a unitMonoid) a
  chartMulPath :
    ∀ x y : Obj,
      Path (chart (strataMul x y)) (monoidMul (chart x) (chart y))
  chartUnitPath :
    Path (chart unitObj) unitMonoid
  /-- The logarithmic condition: every unit `a` is the image of exactly one element. -/
  unitLift : ∀ a b : Monoid, monoidMul a b = unitMonoid → ∃! x, chart x = a

namespace LogStructurePathData

variable {Obj Monoid : Type u} (L : LogStructurePathData Obj Monoid)

/-- The chart maps paths to paths. -/
noncomputable def transportChart {x y : Obj} (p : Path x y) : Path (L.chart x) (L.chart y) :=
  Path.congrArg L.chart p

/-- Only the unit goes to 1. -/
theorem unitPart_eq {x : Obj} (h : L.chart x = L.unitMonoid) : x = L.unitObj :=
  (L.unitLift L.unitMonoid L.unitMonoid (L.monoidUnitPath _).toEq).unique h L.chartUnitPath.toEq

/-- Step witness: right-unit normalization for chart multiplicativity. -/
noncomputable def chartMul_step (x y : Obj) :
    Path.Step
      (Path.trans (L.chartMulPath x y)
        (Path.refl (L.monoidMul (L.chart x) (L.chart y))))
      (L.chartMulPath x y) :=
  Path.Step.trans_refl_right (L.chartMulPath x y)

/-- The path `chartMulPath`, composed with the reflexive path, reduces to itself. -/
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

/-- The path `chartUnitPath`, composed with the reflexive path, reduces to itself. -/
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

/-- The path `transportChart`, composed with the reflexive path, reduces to itself. -/
noncomputable def transportChart_rweq {x y : Obj} (p : Path x y) :
    RwEq
      (Path.trans (L.transportChart p) (Path.refl (L.chart y)))
      (L.transportChart p) :=
  rweq_of_step (L.transportChart_step p)

/-- The inverse of `chartUnitPath`, composed with it, is trivial. -/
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

/-- The multiplicities are determined by the number. -/
theorem multiplicities_eq {a b c d : Nat} (h : 2 ^ a * 3 ^ b = 2 ^ c * 3 ^ d) :
    (a, b) = (c, d) := by
  have key : ∀ m n k l : Nat, 2 ^ m * 3 ^ k = 2 ^ n * 3 ^ l → m ≤ n := fun m n k l e =>
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).1
      (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow m l (by decide)) ⟨3 ^ k, e.symm⟩)
  obtain rfl : a = c := le_antisymm (key _ _ _ _ h) (key _ _ _ _ h.symm)
  have h1 := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h
  rw [Nat.pow_right_injective (le_refl 3 |>.trans' (by decide)) h1]

/-- The divisor with the components 2 and 3: multiplicities are added, and the numbers
`2ᵃ 3ᵇ` are multiplied. The only unit among the natural numbers is 1, and only `(0, 0)` goes
to it. -/
noncomputable def divisorChart : LogStructurePathData (Nat × Nat) Nat where
  chart := fun x => 2 ^ x.1 * 3 ^ x.2
  strataMul := fun x y => (x.1 + y.1, x.2 + y.2)
  monoidMul := fun a b => a * b
  unitObj := (0, 0)
  unitMonoid := 1
  strataAssocPath := fun _ _ _ =>
    Path.stepChain (Prod.ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _))
  strataCommPath := fun _ _ => Path.stepChain (Prod.ext (Nat.add_comm _ _) (Nat.add_comm _ _))
  strataUnitPath := fun _ => Path.stepChain rfl
  monoidAssocPath := fun a b c => Path.stepChain (Nat.mul_assoc a b c)
  monoidCommPath := fun a b => Path.stepChain (Nat.mul_comm a b)
  monoidUnitPath := fun a => Path.stepChain (Nat.mul_one a)
  chartMulPath := fun x y => Path.stepChain (by
    show 2 ^ (x.1 + y.1) * 3 ^ (x.2 + y.2) = 2 ^ x.1 * 3 ^ x.2 * (2 ^ y.1 * 3 ^ y.2)
    ring)
  chartUnitPath := Path.stepChain rfl
  unitLift := fun a b h => by
    obtain rfl : a = 1 := Nat.eq_one_of_mul_eq_one_right h
    exact ⟨(0, 0), rfl, fun x hx => multiplicities_eq (c := 0) (d := 0) hx⟩

/-- The multiplicities are determined by the number. -/
theorem divisorChart_injective {x y : Nat × Nat} (h : divisorChart.chart x = divisorChart.chart y) :
    x = y := multiplicities_eq h

/-- The only unit among the natural numbers is 1, and only the empty divisor goes to it. -/
theorem divisorChart_eq_one_iff (x : Nat × Nat) : IsUnit (divisorChart.chart x) ↔ x = (0, 0) := by
  rw [Nat.isUnit_iff]
  exact ⟨fun h => divisorChart_injective (h.trans rfl), fun h => h ▸ rfl⟩

/-- With values in the integers, `2ᵃ 3ᵇ` isn't a logarithmic structure: the unit `-1` isn't the
image of anything. To get one, the units have to be added to the source. -/
theorem integer_not_log :
    ¬ ∃ L : LogStructurePathData (Nat × Nat) Int, L.chart = (fun x => 2 ^ x.1 * 3 ^ x.2) ∧
      L.monoidMul = (fun a b => a * b) ∧ L.unitMonoid = 1 := by
  rintro ⟨L, h1, h2, h3⟩
  obtain ⟨x, hx, _⟩ := L.unitLift (-1) (-1) (by rw [h2, h3]; rfl)
  rw [h1] at hx
  have h4 : (0 : Int) < 2 ^ x.1 * 3 ^ x.2 :=
    Int.mul_pos (Int.pow_pos (by decide)) (Int.pow_pos (by decide))
  have h5 : (2 : Int) ^ x.1 * 3 ^ x.2 = -1 := hx
  omega

/-- The sum `2ᵃ + 3ᵇ` isn't a chart. -/
theorem sum_not_chart :
    ¬ ∃ L : LogStructurePathData (Nat × Nat) Nat, L.chart = (fun x => 2 ^ x.1 + 3 ^ x.2) ∧
      L.unitObj = (0, 0) ∧ L.unitMonoid = 1 := by
  rintro ⟨L, h1, h2, h3⟩
  have h := L.chartUnitPath.toEq
  rw [h1, h2, h3] at h
  exact absurd h (by decide)

/-- The trivial logarithmic structure: the target is the additive monoid of the natural numbers,
whose only unit is 0, and the source is the monoid with one element. -/
noncomputable def trivialLogStructurePathData : LogStructurePathData PUnit Nat where
  chart := fun _ => 0
  strataMul := fun _ _ => PUnit.unit
  monoidMul := Nat.add
  unitObj := PUnit.unit
  unitMonoid := 0
  strataAssocPath := fun _ _ _ => Path.refl _
  strataCommPath := fun _ _ => Path.refl _
  strataUnitPath := fun _ => Path.refl _
  monoidAssocPath := fun a b c => Path.stepChain (Nat.add_assoc a b c)
  monoidCommPath := fun a b => Path.stepChain (Nat.add_comm a b)
  monoidUnitPath := fun a => Path.stepChain (Nat.add_zero a)
  chartMulPath := fun _ _ => Path.refl 0
  chartUnitPath := Path.refl 0
  unitLift := fun _ _ h => ⟨PUnit.unit, (Nat.eq_zero_of_add_eq_zero_right h).symm, fun _ _ => rfl⟩

end LogStructuresPaths
end Log
end ComputationalPaths
