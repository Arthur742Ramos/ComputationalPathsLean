/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Quotients of group actions

The quotient of an action by invariant functions, and what it forgets. The example is
the multiplicative group of a field that acts on the plane by `t (x, y) = (t x, t⁻¹ y)`.
The chosen invariant is `x y`. It separates the orbits where it isn't zero, and the axes
without the origin and the origin are three orbits with the value 0. Over the rational
numbers the invariant monomials are the powers of `x y`; over a field with fewer units
there can be others.

## Key Results

- `QuotientStackPathData`: an action with an invariant map and an invariant subset
- `hyperbolic`: the example
- `orbit_of_semistable`: on the semistable points the invariant separates the orbits
- `axes_not_separated`: it doesn't separate the orbits on the axes
- `first_coordinate_not_invariant`: over the rational numbers the first coordinate doesn't
  descend to the quotient
- `monomial_invariant_iff`: over the rational numbers the invariant monomials are the powers
  of `x y`
- `stabilizer_iff`: the origin is fixed by all units, any other point only by 1

## References

- Mumford, Fogarty and Kirwan, "Geometric Invariant Theory"
-/

namespace ComputationalPaths
namespace GIT
namespace QuotientStackPaths

open Path

universe u v w

/-- An action of a group with an invariant map to a quotient and an invariant subset of
semistable points. -/
structure QuotientStackPathData (Obj : Type u) (G : Type v) [Group G] (Quotient : Type w) where
  /-- The action. -/
  action : G → Obj → Obj
  /-- The map to the quotient. -/
  quotientMap : Obj → Quotient
  /-- The semistable points. -/
  semistable : Obj → Prop
  /-- The unit acts trivially. -/
  onePath : ∀ x, Path (action 1 x) x
  /-- A product acts by the composite. -/
  mulPath : ∀ g h x, Path (action (g * h) x) (action g (action h x))
  /-- The map to the quotient is invariant. -/
  actionDescentPath : ∀ g x, Path (quotientMap (action g x)) (quotientMap x)
  /-- The subset is invariant. -/
  semistableTransportPath : ∀ g x, Path (semistable (action g x)) (semistable x)

namespace QuotientStackPathData

variable {Obj : Type u} {G : Type v} [Group G] {Quotient : Type w}
  (Q : QuotientStackPathData Obj G Quotient)

/-- The inverse acts by the inverse map. -/
noncomputable def inversePath (g : G) (x : Obj) : Path (Q.action g⁻¹ (Q.action g x)) x :=
  Path.trans (Path.symm (Q.mulPath g⁻¹ g x))
    (Path.trans (Path.stepChain (_root_.congrArg (Q.action · x) (inv_mul_cancel g)))
      (Q.onePath x))

/-- Two points with different images are in different orbits. -/
theorem not_same_orbit {x y : Obj} (h : Q.quotientMap x ≠ Q.quotientMap y) :
    ¬ ∃ g, Q.action g x = y := by
  rintro ⟨g, rfl⟩
  exact h (Q.actionDescentPath g x).toEq.symm

/-- The stabilizer of a point in the orbit of `x` is conjugate to that of `x`. -/
theorem stabilizer_conjugate {g h : G} {x : Obj} (hh : Q.action h x = x) :
    Q.action (g * h * g⁻¹) (Q.action g x) = Q.action g x := by
  rw [(Q.mulPath _ _ _).toEq, (Q.inversePath g x).toEq, (Q.mulPath _ _ _).toEq, hh]

end QuotientStackPathData

/-! ## The hyperbolic action -/

section Hyperbolic

variable {K : Type u} [Field K]

/-- The action `t (x, y) = (t x, t⁻¹ y)`. -/
def act (t : Kˣ) (p : K × K) : K × K := (t * p.1, ↑t⁻¹ * p.2)

/-- The action with the invariant `x y`; a point is semistable if the invariant isn't zero. -/
noncomputable def hyperbolic (K : Type u) [Field K] : QuotientStackPathData (K × K) Kˣ K where
  action := act
  quotientMap := fun p => p.1 * p.2
  semistable := fun p => p.1 * p.2 ≠ 0
  onePath := fun p => Path.stepChain (Prod.ext (by simp [act]) (by simp [act]))
  mulPath := fun s t p => Path.stepChain (Prod.ext (by simp [act, mul_assoc])
    (by simp [act, mul_assoc, mul_left_comm]))
  actionDescentPath := fun t p => Path.stepChain (by
    show t * p.1 * (↑t⁻¹ * p.2) = p.1 * p.2
    rw [mul_mul_mul_comm, Units.mul_inv, one_mul])
  semistableTransportPath := fun t p => Path.stepChain (by
    show (t * p.1 * (↑t⁻¹ * p.2) ≠ 0) = (p.1 * p.2 ≠ 0)
    rw [mul_mul_mul_comm, Units.mul_inv, one_mul])

/-- Two semistable points with the same invariant are in one orbit. -/
theorem orbit_of_semistable {p q : K × K} (hp : p.1 * p.2 ≠ 0) (h : p.1 * p.2 = q.1 * q.2) :
    ∃ t : Kˣ, act t p = q := by
  have h1 : p.1 ≠ 0 := left_ne_zero_of_mul hp
  have h2 : q.1 ≠ 0 := left_ne_zero_of_mul (h ▸ hp)
  refine ⟨Units.mk0 (q.1 / p.1) (div_ne_zero h2 h1), Prod.ext ?_ ?_⟩
  · show q.1 / p.1 * p.1 = q.1
    exact div_mul_cancel₀ _ h1
  · show ↑(Units.mk0 (q.1 / p.1) (div_ne_zero h2 h1))⁻¹ * p.2 = q.2
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_div, div_mul_eq_mul_div, h,
      mul_div_cancel_left₀ _ h2]

/-- The points `(1, 0)`, `(0, 1)` and `(0, 0)` have the same invariant, and no two of them are in
one orbit. -/
theorem axes_not_separated :
    (hyperbolic K).quotientMap (1, 0) = (hyperbolic K).quotientMap (0, 0) ∧
      (hyperbolic K).quotientMap (0, 1) = (hyperbolic K).quotientMap (0, 0) ∧
      (∀ t : Kˣ, act t (1, 0) ≠ ((0, 0) : K × K)) ∧ (∀ t : Kˣ, act t (0, 1) ≠ ((0, 0) : K × K)) ∧
      ∀ t : Kˣ, act t (1, 0) ≠ ((0, 1) : K × K) := by
  refine ⟨?_, ?_, fun t h => ?_, fun t h => ?_, fun t h => ?_⟩
  · show (1 : K) * 0 = 0 * 0
    rw [mul_zero, mul_zero]
  · show (0 : K) * 1 = 0 * 0
    rw [zero_mul, zero_mul]
  · have h1 : (t : K) * 1 = 0 := _root_.congrArg Prod.fst h
    exact t.ne_zero ((mul_one _).symm.trans h1)
  · have h1 : (↑t⁻¹ : K) * 1 = 0 := _root_.congrArg Prod.snd h
    exact t⁻¹.ne_zero ((mul_one _).symm.trans h1)
  · have h1 : (t : K) * 1 = 0 := _root_.congrArg Prod.fst h
    exact t.ne_zero ((mul_one _).symm.trans h1)

/-- A point other than the origin has no stabilizer, and the origin is fixed by all elements. -/
theorem stabilizer_iff (p : K × K) (t : Kˣ) : act t p = p ↔ t = 1 ∨ p = 0 := by
  constructor
  · intro h
    have h1 : (t : K) * p.1 = p.1 := _root_.congrArg Prod.fst h
    have h2 : (↑t⁻¹ : K) * p.2 = p.2 := _root_.congrArg Prod.snd h
    by_cases h3 : p.1 = 0
    · by_cases h4 : p.2 = 0
      · exact Or.inr (Prod.ext h3 h4)
      · exact Or.inl (inv_eq_one.1 (Units.ext ((mul_eq_right₀ h4).1 h2)))
    · exact Or.inl (Units.ext ((mul_eq_right₀ h3).1 h1))
  · rintro (rfl | rfl)
    · exact ((hyperbolic K).onePath p).toEq
    · exact Prod.ext (mul_zero _) (mul_zero _)

end Hyperbolic

/-- Over the rational numbers the first coordinate isn't invariant, so no such data have it as the
map to the quotient. -/
theorem first_coordinate_not_invariant :
    ¬ ∃ Q : QuotientStackPathData (Rat × Rat) Ratˣ Rat, Q.action = act ∧
      Q.quotientMap = Prod.fst := by
  rintro ⟨Q, h1, h2⟩
  have h := (Q.actionDescentPath (Units.mk0 2 (by norm_num)) (1, 0)).toEq
  rw [h1, h2] at h
  have h3 : (2 : Rat) * 1 = 1 := h
  norm_num at h3

/-- Over the rational numbers the monomial `xᵃ yᵇ` is invariant exactly if `a = b`. -/
theorem monomial_invariant_iff (a b : Nat) :
    (∀ (t : Ratˣ) (p : Rat × Rat), (act t p).1 ^ a * (act t p).2 ^ b = p.1 ^ a * p.2 ^ b) ↔
      a = b := by
  constructor
  · intro h
    have h1 : ((2 : Rat) * 1) ^ a * (2⁻¹ * 1) ^ b = 1 ^ a * 1 ^ b := by
      have h2 := h (Units.mk0 2 (by norm_num)) (1, 1)
      simpa [act] using h2
    rw [mul_one, mul_one, one_pow, one_pow, mul_one, inv_pow,
      mul_inv_eq_one₀ (pow_ne_zero _ (by norm_num))] at h1
    exact pow_right_injective₀ (by norm_num) (by norm_num) h1
  · rintro rfl t p
    rw [← mul_pow, ← mul_pow]
    exact _root_.congrArg (· ^ a) ((hyperbolic Rat).actionDescentPath t p).toEq

end QuotientStackPaths
end GIT
end ComputationalPaths
