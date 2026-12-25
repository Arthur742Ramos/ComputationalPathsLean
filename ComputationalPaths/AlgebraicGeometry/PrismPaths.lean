/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.PUnit
import Mathlib.Tactic.LinearCombination

/-!
# Prisms

A prism is a ring with a `p`-derivation `δ` and an ideal. The laws of `δ` are the ones that
make `φ x = xᵖ + p δ x` a homomorphism, after a formal division by `p`. If `p` is a zero divisor
they are stronger than the statement that `φ` is a homomorphism, so they are fields of the data.
The data here have one generator `d` of the ideal, and as in the crystalline prism `φ`
fixes it. Completeness isn't part of the data.

The example are the integers with `φ = id`, so that `δ x = (x - xᵖ) / p`.

## Key Results

- `add_pow_eq_crossTerm`: `(a + b)ᵖ = aᵖ + bᵖ + p c`, where `c` is the term in the law for sums
- `delta_natCast`: `δ n = (n - nᵖ) / p` for natural numbers, in every ring
- `delta_prime`: `δ p = 1 - p^(p - 1)`
- `one_eq_zero`: if `p = 0` in the ring, the ring is zero, so there is no `δ` on the integers
  modulo `p`
- `integers`: the example
- `integers_distinguished`: `δ p` isn't divisible by `p`, so `p` generates the ideal of a prism
- `delta_ne_frobenius`: `φ` and `δ` are different maps

## References

- Bhatt and Scholze, "Prisms and prismatic cohomology", Sections 2 and 3
-/

namespace ComputationalPaths
namespace Prismatic

open Path

universe u

/-- Domain-specific rewrite steps for prism computations. -/
inductive PrismStep {A : Type u} :
    {a b : A} → Path a b → Path a b → Type (u + 1) where
  | delta_right_unit {a b : A} (p : Path a b) :
      PrismStep (Path.trans p (Path.refl b)) p
  | frobenius_left_unit {a b : A} (p : Path a b) :
      PrismStep (Path.trans (Path.refl a) p) p
  | nygaard_cancel {a b : A} (p : Path a b) :
      PrismStep (Path.trans (Path.symm p) p) (Path.refl b)

/-- Interpret a prism step as a primitive `Path.Step`. -/
noncomputable def PrismStep.toStep {A : Type u} {a b : A} {p q : Path a b}
    (s : PrismStep p q) : Path.Step p q :=
  match s with
  | .delta_right_unit p => Path.Step.trans_refl_right p
  | .frobenius_left_unit p => Path.Step.trans_refl_left p
  | .nygaard_cancel p => Path.Step.symm_trans p

/-- Lift a prism step to rewrite equivalence. -/
noncomputable def rweq_of_prism_step {A : Type u} {a b : A}
    {p q : Path a b} (s : PrismStep p q) : RwEq p q :=
  rweq_of_step (PrismStep.toStep s)

/-- The sum of `(p.choose k / p) aᵏ bᵖ⁻ᵏ` for `0 < k < p`. This is `((a + b)ᵖ - aᵖ - bᵖ) / p`,
written without a division in the ring. -/
def crossTerm {A : Type u} [CommRing A] (p : Nat) (a b : A) : A :=
  a * b * ∑ k ∈ Finset.Ioo 0 p, a ^ (k - 1) * b ^ (p - k - 1) * ((p.choose k / p : Nat) : A)

theorem add_pow_eq_crossTerm {A : Type u} [CommRing A] (p : Nat) [hp : Fact p.Prime] (a b : A) :
    (a + b) ^ p = a ^ p + b ^ p + p * crossTerm p a b := by
  rw [add_pow_prime_eq hp.out, crossTerm]
  ring

theorem crossTerm_zero_left {A : Type u} [CommRing A] (p : Nat) (b : A) :
    crossTerm p 0 b = 0 := by
  rw [crossTerm, zero_mul, zero_mul]

theorem crossTerm_natCast {A : Type u} [CommRing A] (p n : Nat) :
    ((crossTerm p (n : Int) 1 : Int) : A) = crossTerm p (n : A) 1 := by
  simp only [crossTerm, Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_natCast, Int.cast_one]

/-- A ring with a `p`-derivation `δ`, for a prime `p`, and an element that generates the ideal of a
prism. -/
structure PrismPathData (p : Nat) (A : Type u) [CommRing A] where
  /-- The lift of Frobenius. -/
  frobenius : A →+* A
  delta : A → A
  idealGenerator : A
  /-- The lift of Frobenius that belongs to `δ`. -/
  phiDeltaPath : ∀ a : A, Path (frobenius a) (a ^ p + p * delta a)
  /-- The law of `δ` for 1. -/
  deltaOnePath : Path (delta 1) 0
  /-- The law of `δ` for a sum. -/
  deltaAddPath : ∀ a b : A, Path (delta (a + b)) (delta a + delta b - crossTerm p a b)
  /-- The law of `δ` for a product. -/
  deltaMulPath : ∀ a b : A,
    Path (delta (a * b)) (a ^ p * delta b + b ^ p * delta a + p * delta a * delta b)
  /-- The lift of Frobenius and `δ` commute. -/
  nygaardPath : ∀ a : A, Path (frobenius (delta a)) (delta (frobenius a))
  /-- The lift of Frobenius fixes the generator. -/
  generatorFixedPath : Path (frobenius idealGenerator) idealGenerator
  /-- The prime `p` is in the ideal of the generator. -/
  prismConditionPath : (u : A) × Path (p : A) (u * idealGenerator)
  phiDeltaStep :
    ∀ a : A,
      PrismStep
        (Path.trans (phiDeltaPath a) (Path.refl (a ^ p + p * delta a)))
        (phiDeltaPath a)
  nygaardStep :
    ∀ a : A,
      PrismStep
        (Path.trans (Path.refl (frobenius (delta a))) (nygaardPath a))
        (nygaardPath a)
  generatorFixedStep :
    PrismStep
      (Path.trans generatorFixedPath (Path.refl idealGenerator))
      generatorFixedPath

namespace PrismPathData

variable {p : Nat} {A : Type u} [CommRing A] (P : PrismPathData p A)

/-- The path `phiDeltaPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def phi_delta_rweq (a : A) :
    RwEq
      (Path.trans (P.phiDeltaPath a) (Path.refl (a ^ p + p * P.delta a)))
      (P.phiDeltaPath a) :=
  rweq_of_prism_step (P.phiDeltaStep a)

/-- The reflexive path, composed with `nygaardPath`, reduces to `nygaardPath`. -/
noncomputable def nygaard_rweq (a : A) :
    RwEq
      (Path.trans (Path.refl (P.frobenius (P.delta a))) (P.nygaardPath a))
      (P.nygaardPath a) :=
  rweq_of_prism_step (P.nygaardStep a)

/-- The path `generatorFixedPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def generator_fixed_rweq :
    RwEq
      (Path.trans P.generatorFixedPath (Path.refl P.idealGenerator))
      P.generatorFixedPath :=
  rweq_of_prism_step P.generatorFixedStep

/-- The inverse of `generatorFixedPath`, composed with it, is trivial. -/
noncomputable def generator_fixed_cancel_rweq :
    RwEq
      (Path.trans (Path.symm P.generatorFixedPath) P.generatorFixedPath)
      (Path.refl P.idealGenerator) :=
  rweq_of_prism_step (PrismStep.nygaard_cancel P.generatorFixedPath)

/-- Transport of Frobenius along a base path. -/
noncomputable def frobeniusTransport {x y : A} (p : Path x y) :
    Path (P.frobenius x) (P.frobenius y) :=
  Path.congrArg P.frobenius p

/-- Round-trip path induced by the prism generator condition. -/
noncomputable def generatorRoundTrip : Path P.idealGenerator P.idealGenerator :=
  Path.trans (Path.symm P.generatorFixedPath) P.generatorFixedPath

/-- The loop `generatorRoundTrip` is trivial. -/
noncomputable def generator_roundtrip_rweq :
    RwEq P.generatorRoundTrip (Path.refl P.idealGenerator) :=
  P.generator_fixed_cancel_rweq

theorem delta_one : P.delta 1 = 0 := P.deltaOnePath.toEq

theorem delta_zero : P.delta 0 = 0 := by
  have h := (P.deltaAddPath 0 0).toEq
  rw [add_zero, crossTerm_zero_left, sub_zero] at h
  exact left_eq_add.1 h

end PrismPathData

/-- Trivial prism package on the ring with one element. -/
noncomputable def trivialPrismPathData : PrismPathData 2 PUnit where
  frobenius := RingHom.id PUnit
  delta := fun _ => PUnit.unit
  idealGenerator := PUnit.unit
  phiDeltaPath := fun _ => Path.refl PUnit.unit
  deltaOnePath := Path.refl PUnit.unit
  deltaAddPath := fun _ _ => Path.refl PUnit.unit
  deltaMulPath := fun _ _ => Path.refl PUnit.unit
  nygaardPath := fun _ => Path.refl PUnit.unit
  generatorFixedPath := Path.refl PUnit.unit
  prismConditionPath := ⟨PUnit.unit, Path.refl PUnit.unit⟩
  phiDeltaStep := fun _ => PrismStep.delta_right_unit _
  nygaardStep := fun _ => PrismStep.frobenius_left_unit _
  generatorFixedStep := PrismStep.delta_right_unit _

/-! ## The integers -/

/-- The small theorem of Fermat for integers. -/
theorem prime_dvd_sub_pow (p : Nat) [Fact p.Prime] (a : Int) : (p : Int) ∣ a - a ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h : ∀ b : Int, (p : Int) ∣ b - b ^ p ↔ (p : Int) ∣ (b + 1) - (b + 1) ^ p := by
    intro b
    have e : (b + 1) - (b + 1) ^ p = b - b ^ p - p * crossTerm p b 1 := by
      rw [add_pow_eq_crossTerm, one_pow]
      ring
    rw [e]
    exact (dvd_sub_left (dvd_mul_right _ _)).symm
  induction a using Int.induction_on with
  | zero => rw [zero_pow hp, sub_zero]; exact dvd_zero _
  | succ i ih => exact (h _).1 ih
  | pred i ih => exact (h _).2 (by rwa [sub_add_cancel])

/-- The quotient `(a - aᵖ) / p`. -/
def fermatQuotient (p : Nat) (a : Int) : Int := (a - a ^ p) / p

theorem mul_fermatQuotient (p : Nat) [Fact p.Prime] (a : Int) :
    p * fermatQuotient p a = a - a ^ p :=
  Int.mul_ediv_cancel' (prime_dvd_sub_pow p a)

theorem fermatQuotient_eq (p : Nat) [hp : Fact p.Prime] {a b : Int} (h : p * b = a - a ^ p) :
    fermatQuotient p a = b :=
  mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero) ((mul_fermatQuotient p a).trans h.symm)

theorem fermatQuotient_add (p : Nat) [Fact p.Prime] (a b : Int) :
    fermatQuotient p (a + b) = fermatQuotient p a + fermatQuotient p b - crossTerm p a b :=
  fermatQuotient_eq p (by
    linear_combination mul_fermatQuotient p a + mul_fermatQuotient p b +
      add_pow_eq_crossTerm p a b)

/-- The integers with the identity as lift of Frobenius, and the ideal of `p`. -/
noncomputable def integers (p : Nat) [Fact p.Prime] : PrismPathData p Int where
  frobenius := RingHom.id Int
  delta := fermatQuotient p
  idealGenerator := p
  phiDeltaPath := fun a => Path.stepChain (by
    show a = a ^ p + p * fermatQuotient p a
    rw [mul_fermatQuotient, add_sub_cancel])
  deltaOnePath := Path.stepChain (fermatQuotient_eq p (by rw [one_pow, sub_self, mul_zero]))
  deltaAddPath := fun a b => Path.stepChain (fermatQuotient_add p a b)
  deltaMulPath := fun a b => Path.stepChain (fermatQuotient_eq p (by
    rw [mul_pow]
    linear_combination (a ^ p + p * fermatQuotient p a) * mul_fermatQuotient p b +
      b * mul_fermatQuotient p a))
  nygaardPath := fun _ => Path.refl _
  generatorFixedPath := Path.refl _
  prismConditionPath := ⟨1, Path.stepChain (one_mul _).symm⟩
  phiDeltaStep := fun _ => PrismStep.delta_right_unit _
  nygaardStep := fun _ => PrismStep.frobenius_left_unit _
  generatorFixedStep := PrismStep.delta_right_unit _

namespace PrismPathData

variable {p : Nat} [hp : Fact p.Prime] {A : Type u} [CommRing A] (P : PrismPathData p A)

/-- The laws of `δ` determine its values at the natural numbers. -/
theorem delta_natCast (n : Nat) : P.delta n = (fermatQuotient p n : Int) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, P.delta_zero, Nat.cast_zero, fermatQuotient_eq p (b := 0) (by
      rw [zero_pow hp.out.ne_zero, sub_self, mul_zero]), Int.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ, (P.deltaAddPath _ _).toEq, ih, P.delta_one, Nat.cast_succ,
      fermatQuotient_add, fermatQuotient_eq p (a := 1) (b := 0) (by
        rw [one_pow, sub_self, mul_zero]), Int.cast_sub, Int.cast_add, Int.cast_zero,
      crossTerm_natCast]

/-- The value of `δ` at `p` is `1 - p^(p - 1)`. -/
theorem delta_prime : P.delta p = 1 - (p : A) ^ (p - 1) := by
  rw [P.delta_natCast, fermatQuotient_eq p (a := (p : Int)) (b := 1 - (p : Int) ^ (p - 1)) (by
    rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp.out.one_le])]
  push_cast
  rfl

include P in
/-- If `p` is zero in a ring with a `δ`, the ring is zero. -/
theorem one_eq_zero (h : (p : A) = 0) : (1 : A) = 0 := by
  have h1 := P.delta_prime
  rw [h, P.delta_zero, zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt), sub_zero] at h1
  exact h1.symm

end PrismPathData

/-- The integer `p` is distinguished: `δ p` isn't divisible by `p`. -/
theorem integers_distinguished (p : Nat) [hp : Fact p.Prime] :
    ¬ (p : Int) ∣ (integers p).delta p := by
  rw [(integers p).delta_prime]
  intro h
  have h1 : (p : Int) ∣ (p : Int) ^ (p - 1) :=
    dvd_pow_self _ (Nat.sub_ne_zero_of_lt hp.out.one_lt)
  have h2 : (p : Int) ∣ 1 := (dvd_sub_left h1).1 h
  exact hp.out.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h2))

/-- The lift of Frobenius and `δ` are different maps. -/
theorem delta_ne_frobenius (p : Nat) [Fact p.Prime] :
    (integers p).frobenius 1 ≠ (integers p).delta 1 := by
  rw [(integers p).delta_one, map_one]
  decide

end Prismatic
end ComputationalPaths
