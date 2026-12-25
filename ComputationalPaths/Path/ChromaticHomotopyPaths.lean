/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Chromatic Homotopy Theory

The algebra that chromatic homotopy theory starts from: the additive and the
multiplicative group law on the elements of a ring and their `p`-series in
characteristic `p`, nilpotence as seen by fields, powers of endomorphisms of
finite objects, and the coefficients of Morava K-theory. Formal group laws as
power series, their height and their homomorphisms are not formalized.
Spectra and the theorems of Devinatz, Hopkins and Smith are not formalized; the
results here are their algebraic counterparts.

## Key Results

| Result | Description |
|--------|-------------|
| `FormalGroupLawPaths` | Group law without inverses, with path-level laws |
| `multiplicative_series` | The `n`-series of the multiplicative law is `(1 + x)ⁿ - 1` |
| `additive_height`, `multiplicative_height` | The `p`-series: zero, and `xᵖ` |
| `additive_multiplicative_hom` | So homomorphisms of the monoids on ring elements are zero |
| `multiplicative_inverse_iff` | Inverses for the multiplicative law |
| `nilpotence_detection` | An element is nilpotent if it is zero in all fields |
| `one_field_not_enough` | A single field doesn't detect nilpotence |
| `periodic_power` | In a finite monoid every element has an idempotent power |
| `moravaK_unit`, `vDegree_succ` | Homogeneous elements are units; the degree of `vₙ` |

## References

- Ravenel, "Nilpotence and Periodicity in Stable Homotopy Theory"
- Hopkins–Smith, "Nilpotence and Stable Homotopy Theory II"
- Lurie, "Chromatic Homotopy Theory"
-/

namespace ComputationalPaths
namespace Path
namespace ChromaticHomotopyPaths

universe u

/-! ## Formal group laws -/

/-- A commutative group law without inverses.  A formal group law gives one on the elements at
which its power series is defined. -/
structure FormalGroupLawPaths where
  /-- The elements. -/
  carrier : Type u
  /-- The sum. -/
  add : carrier → carrier → carrier
  /-- The neutral element. -/
  zero : carrier
  /-- The left unit law. -/
  left_unit : ∀ x, Path (add zero x) x
  /-- Associativity. -/
  assoc : ∀ x y z, Path (add (add x y) z) (add x (add y z))
  /-- Commutativity. -/
  comm : ∀ x y, Path (add x y) (add y x)

namespace FormalGroupLawPaths

/-- The right unit law. -/
noncomputable def right_unit (F : FormalGroupLawPaths.{u}) (x : F.carrier) :
    Path (F.add x F.zero) x :=
  Path.trans (F.comm x F.zero) (F.left_unit x)

/-- The `n`-series: the sum of `n` copies of an element. -/
def series (F : FormalGroupLawPaths.{u}) : Nat → F.carrier → F.carrier
  | 0, _ => F.zero
  | n + 1, x => F.add x (F.series n x)

end FormalGroupLawPaths

section Laws

variable (R : Type u) [CommRing R]

/-- The additive law `x + y`. -/
noncomputable def additive : FormalGroupLawPaths.{u} where
  carrier := R
  add := fun x y => x + y
  zero := 0
  left_unit := fun x => Path.stepChain (zero_add x)
  assoc := fun x y z => Path.stepChain (add_assoc x y z)
  comm := fun x y => Path.stepChain (add_comm x y)

/-- The multiplicative law `x + y + x y`. -/
noncomputable def multiplicative : FormalGroupLawPaths.{u} where
  carrier := R
  add := fun x y => x + y + x * y
  zero := 0
  left_unit := fun x => Path.stepChain (show 0 + x + 0 * x = x by ring)
  assoc := fun x y z => Path.stepChain
    (show x + y + x * y + z + (x + y + x * y) * z = x + (y + z + y * z) + x * (y + z + y * z) by
      ring)
  comm := fun x y => Path.stepChain (show x + y + x * y = y + x + y * x by ring)

variable {R}

/-- The `n`-series of the additive law is `n x`. -/
theorem additive_series (n : Nat) (x : R) :
    (show R from (additive R).series n x) = (n : R) * x := by
  induction n with
  | zero => exact (by simp : (0 : R) = ((0 : Nat) : R) * x)
  | succ n ih =>
      have key : ∀ y : R, y = (n : R) * x → x + y = ((n + 1 : Nat) : R) * x := by
        rintro _ rfl
        push_cast
        ring
      exact key _ ih

/-- The `n`-series of the multiplicative law is `(1 + x)ⁿ - 1`. -/
theorem multiplicative_series (n : Nat) (x : R) :
    (show R from (multiplicative R).series n x) = (1 + x) ^ n - 1 := by
  induction n with
  | zero => exact (by simp : (0 : R) = (1 + x) ^ 0 - 1)
  | succ n ih =>
      have key : ∀ y : R, y = (1 + x) ^ n - 1 → x + y + x * y = (1 + x) ^ (n + 1) - 1 := by
        rintro _ rfl
        ring
      exact key _ ih

/-- In characteristic `p` the `p`-series of the additive law is zero at every element.  The formal
group law with this `p`-series has infinite height. -/
noncomputable def additive_height (p : Nat) [CharP R p] (x : R) :
    Path (show R from (additive R).series p x) 0 :=
  Path.stepChain ((additive_series p x).trans (by rw [CharP.cast_eq_zero, zero_mul]))

/-- In characteristic `p` the `p`-series of the multiplicative law is `xᵖ` at every element.  The
formal group law with this `p`-series has height 1. -/
noncomputable def multiplicative_height (p : Nat) [Fact p.Prime] [CharP R p] (x : R) :
    Path (show R from (multiplicative R).series p x) (x ^ p) :=
  Path.stepChain ((multiplicative_series p x).trans (by
    rw [add_pow_char, one_pow]
    ring))

/-- A homomorphism commutes with the `n`-series. -/
theorem series_map (F G : FormalGroupLawPaths.{u}) (φ : F.carrier → G.carrier)
    (h0 : φ F.zero = G.zero) (h : ∀ x y, φ (F.add x y) = G.add (φ x) (φ y)) (n : Nat)
    (x : F.carrier) : φ (F.series n x) = G.series n (φ x) := by
  induction n with
  | zero => exact h0
  | succ n ih => exact (h x _).trans (_root_.congrArg _ ih)

/-- Over a reduced ring of characteristic `p`, every function on the ring elements that is a
homomorphism from the additive law `x + y` to the multiplicative law `x + y + x y` is zero.  This
is about the two monoids on ring elements.  A homomorphism of formal group laws is a power
series, and the theorem that formal group laws of different heights aren't isomorphic is not
proved here. -/
theorem additive_multiplicative_hom (p : Nat) [Fact p.Prime] [CharP R p] [IsReduced R]
    (φ : R → R) (h0 : φ 0 = 0) (h : ∀ x y, φ (x + y) = φ x + φ y + φ x * φ y) (x : R) :
    φ x = 0 := by
  have h1 := series_map (additive R) (multiplicative R) φ h0 h p x
  have h2 : φ ((additive R).series p x) = 0 :=
    (_root_.congrArg φ (additive_height p x).toEq).trans h0
  have h3 : φ x ^ p = 0 := (multiplicative_height p (φ x)).toEq.symm.trans (h1.symm.trans h2)
  exact (IsNilpotent.eq_zero ⟨p, h3⟩)

/-- An element has an inverse for the multiplicative law exactly if `1 + x` is a unit. -/
theorem multiplicative_inverse_iff (x : R) :
    (∃ y : R, x + y + x * y = 0) ↔ IsUnit (1 + x) := by
  constructor
  · rintro ⟨y, h⟩
    exact IsUnit.of_mul_eq_one (1 + y) (by linear_combination h)
  · rintro ⟨u, hu⟩
    refine ⟨(↑u⁻¹ : R) - 1, ?_⟩
    have h : (1 + x) * (↑u⁻¹ : R) = 1 := by rw [← hu, Units.mul_inv]
    linear_combination h

/-- Modulo 4 the element 2 has an inverse and the element 1 has none. -/
theorem multiplicative_inverse_examples :
    (∃ y : ZMod 4, 2 + y + 2 * y = 0) ∧ ¬ ∃ y : ZMod 4, 1 + y + 1 * y = 0 := by
  decide

end Laws

/-! ## Nilpotence -/

/-- An element of a commutative ring is nilpotent exactly if it is zero in every field to which
the ring maps.  In the nilpotence theorem the Morava K-theories have the role of the fields. -/
theorem nilpotence_detection {R : Type u} [CommRing R] (x : R) :
    IsNilpotent x ↔ ∀ (K : Type u) [Field K] (f : R →+* K), f x = 0 := by
  constructor
  · intro h K _ f
    exact (h.map f).eq_zero
  · intro h
    rw [nilpotent_iff_mem_prime]
    intro J hJ
    have h1 := h (FractionRing (R ⧸ J)) ((algebraMap (R ⧸ J) _).comp (Ideal.Quotient.mk J))
    rw [RingHom.comp_apply] at h1
    have h2 := (IsFractionRing.injective (R ⧸ J) (FractionRing (R ⧸ J)))
      (h1.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.1 h2

/-- One field isn't enough: 2 is zero modulo 2, and it isn't nilpotent modulo 6, because it
isn't zero modulo 3. -/
theorem one_field_not_enough :
    ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2) 2 = 0 ∧
      ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3) 2 ≠ 0 ∧ ¬ IsNilpotent (2 : ZMod 6) := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  obtain ⟨n, hn⟩ := h
  have key : ∀ n : Nat, (2 : ZMod 6) ^ n = 1 ∨ (2 : ZMod 6) ^ n = 2 ∨ (2 : ZMod 6) ^ n = 4 := by
    intro n
    induction n with
    | zero => exact Or.inl (pow_zero _)
    | succ n ih =>
        rw [pow_succ]
        rcases ih with e | e | e <;> rw [e] <;> decide
  rcases key n with e | e | e <;> rw [e] at hn <;> exact absurd hn (by decide)

/-! ## Periodicity -/

/-- In a finite monoid every element has a positive power that is idempotent. -/
theorem periodic_power {M : Type u} [Monoid M] [Finite M] (x : M) :
    ∃ n, 0 < n ∧ x ^ n * x ^ n = x ^ n := by
  obtain ⟨a, b, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : Nat => x ^ n)
  have key : ∀ a b, a < b → x ^ a = x ^ b → ∃ n, 0 < n ∧ x ^ n * x ^ n = x ^ n := by
    intro a b hab h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have step : ∀ n, a ≤ n → x ^ (n + (d + 1)) = x ^ n := by
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Nat.add_assoc, pow_add, ← Nat.add_assoc a d 1, ← h, ← pow_add]
    have steps : ∀ k n, a ≤ n → x ^ (n + k * (d + 1)) = x ^ n := by
      intro k
      induction k with
      | zero => intro n _; rw [Nat.zero_mul, Nat.add_zero]
      | succ k ih =>
          intro n hn
          rw [Nat.succ_mul, ← Nat.add_assoc, step _ (by omega), ih n hn]
    refine ⟨(a + 1) * (d + 1), Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _), ?_⟩
    have ha : a ≤ (a + 1) * (d + 1) :=
      (Nat.le_succ a).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos d))
    rw [← pow_add, steps _ _ ha]
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact key a b h1 h
  · exact key b a h1 h.symm

/-- So an endomorphism of a finite object is nilpotent, or a power of it is a projection that
isn't zero.  Modulo 6 the element 2 has the projection 4 as its square, and modulo 8 it is
nilpotent. -/
theorem periodic_examples :
    (2 : ZMod 6) ^ 2 = 4 ∧ (4 : ZMod 6) * 4 = 4 ∧ (4 : ZMod 6) ≠ 0 ∧ (2 : ZMod 8) ^ 3 = 0 := by
  decide

/-! ## The coefficients of Morava K-theory -/

/-- The degree of the element `vₙ` at the prime `p`. -/
def vDegree (p n : Nat) : Nat := 2 * (p ^ n - 1)

/-- The recursion for the degrees. -/
noncomputable def vDegree_succ (p n : Nat) (hp : 0 < p) :
    Path (vDegree p (n + 1)) (p * vDegree p n + vDegree p 1) :=
  Path.stepChain (by
    unfold vDegree
    have h1 : 1 ≤ p ^ n := Nat.pow_pos hp
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [pow_succ, hm, pow_one]
    have e1 : (1 + m) * (0 + 1 + q) - 1 = m + q + m * q := by
      rw [show (1 + m) * (0 + 1 + q) = m + q + m * q + 1 by ring, Nat.add_sub_cancel]
    rw [e1, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    ring)

/-- At the prime 2 the degrees of `v₁`, `v₂` and `v₃` are 2, 6 and 14. -/
theorem vDegree_examples : vDegree 2 1 = 2 ∧ vDegree 2 2 = 6 ∧ vDegree 2 3 = 14 := by
  decide

open LaurentPolynomial in
/-- The coefficients of Morava K-theory are the Laurent polynomials in `vₙ` over a field.  Every
homogeneous element that isn't zero is a unit, so they are a graded field. -/
theorem moravaK_unit {k : Type u} [Field k] (c : k) (n : Int) :
    IsUnit (C c * T n : k[T;T⁻¹]) ↔ c ≠ 0 := by
  constructor
  · rintro h rfl
    rw [map_zero, zero_mul] at h
    exact not_isUnit_zero h
  · intro h
    exact ((IsUnit.mk0 c h).map C).mul (isUnit_T n)

end ChromaticHomotopyPaths
end Path
end ComputationalPaths
