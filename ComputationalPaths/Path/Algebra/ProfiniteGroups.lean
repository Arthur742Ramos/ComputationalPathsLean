/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Profinite Groups

This module formalizes profinite groups using computational paths:
the inverse limit of a system of commutative groups with its universal property,
and the additive group of the p-adic integers as an example. Products of p-adic
integers are only taken at each level. Sylow theory and continuous cohomology are
not formalized.

An element of the limit is a family of components with a proof that they are
compatible, so it is determined by its components. The compatibility paths are
derived from it (`Limit.compatible`) and are no part of the element, because two
paths with the same endpoints can have different traces.

## Key Constructions

| Definition/Theorem              | Description                                     |
|---------------------------------|-------------------------------------------------|
| `InverseSystem`                 | Inverse system of commutative groups            |
| `Limit`                         | Its inverse limit, a subgroup of the product    |
| `Limit.compatible`              | The compatibility paths of an element           |
| `Limit.ext`                     | An element is determined by its components      |
| `Limit.lift`, `Limit.lift_unique` | The universal property                        |
| `Limit.ext_infinitely_often`    | An element is determined by a cofinal set of levels |
| `padic`                         | The system of the integers modulo `pⁿ`          |
| `ofInt`, `ofInt_injective`      | The integers embed in the limit                 |
| `third`                         | The limit for `p = 2` has an element `x` with `3x = -1` |
| `two_not_invertible`            | It has no element with `2x = 1`                 |

## References

- Ribes & Zalesskii, "Profinite Groups"
- Wilson, "Profinite Groups"
- Serre, "Galois Cohomology"
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace ProfiniteGroups

universe u v

/-! ## Inverse systems -/

/-- An inverse system of commutative groups over the natural numbers. -/
structure InverseSystem where
  /-- The groups. -/
  obj : Nat → Type u
  /-- The group structures. -/
  [group : ∀ n, AddCommGroup (obj n)]
  /-- The transition maps. -/
  transition : ∀ n, obj (n + 1) →+ obj n

attribute [instance] InverseSystem.group

/-- The families that are compatible with the transition maps, as a subgroup of the product. -/
def Limit.subgroup (S : InverseSystem.{u}) : AddSubgroup (∀ n, S.obj n) where
  carrier := { x | ∀ n, S.transition n (x (n + 1)) = x n }
  zero_mem' := fun n => map_zero (S.transition n)
  add_mem' := fun {x y} hx hy n => by
    show S.transition n (x (n + 1) + y (n + 1)) = x n + y n
    rw [map_add, hx, hy]
  neg_mem' := fun {x} hx n => by
    show S.transition n (-x (n + 1)) = -x n
    rw [map_neg, hx]

/-- The inverse limit: the group of the families that are compatible with the transition maps. -/
abbrev Limit (S : InverseSystem.{u}) : Type u := Limit.subgroup S

namespace Limit

variable {S : InverseSystem.{u}}

/-- The components. -/
def component (x : Limit S) (n : Nat) : S.obj n := x.1 n

/-- They are compatible. -/
noncomputable def compatible (x : Limit S) (n : Nat) :
    Path (S.transition n (x.component (n + 1))) (x.component n) :=
  Path.stepChain (x.2 n)

/-- An element is determined by its components. -/
theorem ext {x y : Limit S} (h : ∀ n, x.component n = y.component n) : x = y :=
  Subtype.ext (funext h)

/-- The universal property: compatible homomorphisms to the groups of the system give a
homomorphism to the limit. -/
def lift {G : Type v} [AddCommGroup G] (f : ∀ n, G →+ S.obj n)
    (h : ∀ n x, S.transition n (f (n + 1) x) = f n x) : G →+ Limit S where
  toFun := fun x => ⟨fun n => f n x, fun n => h n x⟩
  map_zero' := Subtype.ext (funext (fun n => map_zero (f n)))
  map_add' := fun x y => Subtype.ext (funext (fun n => map_add (f n) x y))

/-- It is the only one with these components. -/
theorem lift_unique {G : Type v} [AddCommGroup G] (f : ∀ n, G →+ S.obj n)
    (h : ∀ n x, S.transition n (f (n + 1) x) = f n x) (g : G →+ Limit S)
    (hg : ∀ x n, (g x).component n = f n x) : g = lift f h :=
  AddMonoidHom.ext (fun x => ext (hg x))

/-- Two elements of the limit are equal if they agree at arbitrarily large levels. -/
theorem ext_infinitely_often (x y : Limit S)
    (h : ∀ n, ∃ m, n ≤ m ∧ x.component m = y.component m) : x = y := by
  have down : ∀ d n, x.component (n + d) = y.component (n + d) →
      x.component n = y.component n := by
    intro d
    induction d with
    | zero => exact fun _ h => h
    | succ d ih =>
        intro n h1
        refine ih n ?_
        rw [← (x.compatible (n + d)).toEq, ← (y.compatible (n + d)).toEq]
        exact _root_.congrArg _ h1
  refine ext (fun n => ?_)
  obtain ⟨m, hm, h1⟩ := h n
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact down d n h1

end Limit

/-! ## The p-adic integers -/

/-- The reduction from the integers modulo `pⁿ⁺¹` to those modulo `pⁿ`. -/
def reduction (p n : Nat) : ZMod (p ^ (n + 1)) →+* ZMod (p ^ n) :=
  ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) _

/-- The inverse system of the integers modulo the powers of `p`. -/
def padic (p : Nat) : InverseSystem.{0} where
  obj := fun n => ZMod (p ^ n)
  transition := fun n => (reduction p n).toAddMonoidHom

/-- The integers map to the limit. -/
noncomputable def ofInt (p : Nat) (x : Int) : Limit (padic p) :=
  ⟨fun n => (x : ZMod (p ^ n)), fun n => map_intCast (reduction p n) x⟩

/-- This map is injective for `p ≥ 2`: an integer that is divisible by all powers of `p` is
zero. -/
theorem ofInt_injective {p : Nat} (hp : 2 ≤ p) : Function.Injective (ofInt p) := by
  intro x y h
  let n := (x - y).natAbs
  have h1 : (x : ZMod (p ^ n)) = (y : ZMod (p ^ n)) :=
    _root_.congrArg (fun z : Limit (padic p) => z.component n) h
  have h2 : ((p ^ n : Nat) : Int) ∣ x - y :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by rw [Int.cast_sub, h1, sub_self])
  have h3 : p ^ n ∣ n := Int.natCast_dvd.1 h2
  by_contra hne
  have h4 : 0 < n := Int.natAbs_pos.2 (sub_ne_zero.2 hne)
  have h5 : n < p ^ n := Nat.lt_pow_self hp
  exact absurd (Nat.le_of_dvd h4 h3) (by omega)

/-- The family with 1 at the first level and 0 at the others is not compatible. -/
theorem not_compatible :
    ¬ ∃ x : Limit (padic 2), x.component 1 = (1 : ZMod (2 ^ 1)) ∧
      x.component 2 = (0 : ZMod (2 ^ 2)) := by
  rintro ⟨x, h1, h2⟩
  have h := (x.compatible 1).toEq
  rw [h1, h2] at h
  have h3 : reduction 2 1 0 = 1 := h
  rw [map_zero] at h3
  exact absurd h3 (by decide)

/-- The 2-adic integer `1 + 4 + 16 + ⋯`. -/
noncomputable def third : Limit (padic 2) :=
  ⟨fun n => (((∑ i ∈ Finset.range n, 4 ^ i : Nat) : ZMod (2 ^ n))), fun n => by
    show reduction 2 n ((∑ i ∈ Finset.range (n + 1), 4 ^ i : Nat) : ZMod (2 ^ (n + 1))) = _
    rw [map_natCast, Finset.sum_range_succ, Nat.cast_add]
    have h : ((4 ^ n : Nat) : ZMod (2 ^ n)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow_of_dvd (by decide) n
    rw [h, add_zero]⟩

/-- Three times this number is -1.  No integer has this property, so the limit is larger than
the integers. -/
noncomputable def three_mul_third (n : Nat) :
    Path (3 * (show ZMod (2 ^ n) from third.component n)) (-1) :=
  Path.stepChain (by
    show 3 * ((∑ i ∈ Finset.range n, 4 ^ i : Nat) : ZMod (2 ^ n)) = -1
    have h1 : 3 * (∑ i ∈ Finset.range n, 4 ^ i) + 1 = 4 ^ n := by
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [Finset.sum_range_succ, pow_succ]
          omega
    have h2 : ((4 ^ n : Nat) : ZMod (2 ^ n)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow_of_dvd (by decide) n
    rw [← h1] at h2
    push_cast at h2 ⊢
    linear_combination h2)

/-- The number 2 has no inverse in the limit, because it has none at the first level. -/
theorem two_not_invertible :
    ¬ ∃ x : Limit (padic 2), ∀ n, 2 * (show ZMod (2 ^ n) from x.component n) = 1 := by
  rintro ⟨x, h⟩
  exact (show ∀ y : ZMod (2 ^ 1), 2 * y ≠ 1 by decide) _ (h 1)

end ProfiniteGroups
end Algebra
end Path
end ComputationalPaths
