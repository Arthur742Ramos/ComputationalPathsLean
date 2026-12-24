/-
# p-adic geometry paths: p-divisible groups

In a `p`-divisible group every point is `p` times another one. The data here are a choice of
such points: for each `x` a tower with `p t₍ₙ₊₁₎ = tₙ` that starts at `x`. The example are the
rational numbers; modulo the integers they contain the group `ℚₚ/ℤₚ` as the fractions
`k / pⁿ`.

## Key Results

- `towerPowPath`: `pⁿ` times the point `tₙ` is `x`
- `no_data_int`: the integers aren't `p`-divisible for `p ≥ 2`
- `no_data_torsion`: a group in which `pⁿ` is zero isn't either, unless it is trivial
- `rational`: the example
- `torsion_iff` and `fraction_eq_iff`: the points of order dividing `pⁿ` in the rational
  numbers modulo the integers are the fractions `k / pⁿ` with `k` modulo `pⁿ`

## References

- Tate, "p-divisible groups"
-/

import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# p-divisible abelian groups with chosen towers

`PDivisibleGroupPathData p G` is a commutative group with, for each point `x`, a chosen
tower `tₙ` starting at `x` with `p • tₙ₊₁ = tₙ`. This is divisibility of an abelian group,
not Tate's p-divisible group of finite group schemes.

- `towerPowPath`: `pⁿ • tₙ = x`.
- `no_data_int` and `no_data_torsion` rule out examples; `rational` is an example.
- `torsion_iff` and `fraction_eq_iff` describe, inside `ℚ`, the fractions `k / pⁿ` and
  when two of them differ by an integer. No quotient `ℚ/ℤ` is constructed.
-/

namespace ComputationalPaths
namespace Padic

open Path

universe u

/-- A commutative group with a tower of `p`-th parts for each point. -/
structure PDivisibleGroupPathData (p : Nat) (G : Type u) [AddCommGroup G] where
  /-- The point `tₙ` of the tower of `x`. -/
  towerPoint : Nat → G → G
  /-- The tower starts at `x`. -/
  basePath : ∀ x, Path (towerPoint 0 x) x
  divisibilityPath : ∀ n x, Path (p • towerPoint (n + 1) x) (towerPoint n x)

namespace PDivisibleGroupPathData

variable {p : Nat} {G : Type u} [AddCommGroup G] (D : PDivisibleGroupPathData p G)

/-- The point `x` is `pⁿ` times the point `tₙ` of its tower. -/
noncomputable def towerPowPath : (n : Nat) → (x : G) → Path (p ^ n • D.towerPoint n x) x
  | 0, x => Path.trans (Path.stepChain (by rw [pow_zero, one_smul])) (D.basePath x)
  | n + 1, x => Path.trans (Path.stepChain (by rw [pow_succ, mul_smul]))
      (Path.trans (Path.congrArg (p ^ n • ·) (D.divisibilityPath n x)) (towerPowPath n x))

include D in
/-- If `pⁿ` is zero on the group, the group is trivial. -/
theorem no_data_torsion {n : Nat} (h : ∀ x : G, p ^ n • x = 0) (x : G) : x = 0 :=
  (D.towerPowPath n x).toEq.symm.trans (h _)

end PDivisibleGroupPathData

/-- The integers aren't divisible by `p ≥ 2`. -/
theorem no_data_int {p : Nat} (hp : 2 ≤ p) : IsEmpty (PDivisibleGroupPathData p Int) := by
  refine ⟨fun D => ?_⟩
  have h := (D.towerPowPath 1 1).toEq
  rw [pow_one, nsmul_eq_mul] at h
  have h1 : (p : Int) ∣ 1 := ⟨_, h.symm⟩
  have h2 : p ∣ 1 := by exact_mod_cast h1
  have h3 := Nat.le_of_dvd one_pos h2
  omega

/-- The rational numbers with the tower `x / pⁿ`. -/
noncomputable def rational {p : Nat} (hp : p ≠ 0) : PDivisibleGroupPathData p ℚ where
  towerPoint := fun n x => x / p ^ n
  basePath := fun x => Path.stepChain (by rw [pow_zero, div_one])
  divisibilityPath := fun n x => Path.stepChain (by
    have h : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
    rw [nsmul_eq_mul, pow_succ]
    field_simp)

/-- The class of a rational number modulo the integers has an order that divides `pⁿ` exactly if
the number is a fraction `k / pⁿ`. -/
theorem torsion_iff {p : Nat} (hp : p ≠ 0) (n : Nat) (x : ℚ) :
    (∃ k : Int, (p : ℚ) ^ n * x = k) ↔ ∃ k : Int, x = k / (p : ℚ) ^ n := by
  have h : (p : ℚ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  exact exists_congr fun k => by rw [eq_div_iff h, mul_comm]

/-- Two such fractions have the same class modulo the integers exactly if their numerators are
congruent modulo `pⁿ`. So there are `pⁿ` points of order `pⁿ`. -/
theorem fraction_eq_iff {p : Nat} (hp : p ≠ 0) (n : Nat) (k l : Int) :
    (∃ m : Int, (k : ℚ) / (p : ℚ) ^ n - l / (p : ℚ) ^ n = m) ↔ ((p : Int) ^ n) ∣ k - l := by
  have h : (p : ℚ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  refine exists_congr fun m => ?_
  rw [← sub_div, div_eq_iff h, mul_comm]
  exact_mod_cast Iff.rfl

end Padic
end ComputationalPaths
