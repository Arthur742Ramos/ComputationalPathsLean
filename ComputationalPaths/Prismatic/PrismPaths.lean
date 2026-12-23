import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.PUnit
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Prismatic cohomology paths: prisms

A prism is a ring with a map `δ` for which `φ x = xᵖ + p δ x` is a homomorphism, and an ideal.
The data here have one generator `d` of the ideal, and as in the crystalline prism `φ`
fixes it. Completeness isn't part of the data.

The example are the integers with `φ = id`, so that `δ x = (x - xᵖ) / p`.

## Key Results

- `deltaAddPath` and `deltaMulPath`: the laws of `δ` for sums and products, up to a factor `p`
- `delta_one` and `delta_prime`: `δ 1 = 0` and `δ p = 1 - p^(p - 1)`, if `p` isn't a zero divisor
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

/-- A ring with a map `δ` and an element that generates the ideal of a prism. -/
structure PrismPathData (p : Nat) (A : Type u) [CommRing A] where
  /-- The lift of Frobenius. -/
  frobenius : A →+* A
  delta : A → A
  idealGenerator : A
  /-- The definition of `δ`. -/
  phiDeltaPath : ∀ a : A, Path (frobenius a) (a ^ p + p * delta a)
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

noncomputable def phi_delta_rweq (a : A) :
    RwEq
      (Path.trans (P.phiDeltaPath a) (Path.refl (a ^ p + p * P.delta a)))
      (P.phiDeltaPath a) :=
  rweq_of_prism_step (P.phiDeltaStep a)

noncomputable def nygaard_rweq (a : A) :
    RwEq
      (Path.trans (Path.refl (P.frobenius (P.delta a))) (P.nygaardPath a))
      (P.nygaardPath a) :=
  rweq_of_prism_step (P.nygaardStep a)

noncomputable def generator_fixed_rweq :
    RwEq
      (Path.trans P.generatorFixedPath (Path.refl P.idealGenerator))
      P.generatorFixedPath :=
  rweq_of_prism_step P.generatorFixedStep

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

noncomputable def generator_roundtrip_rweq :
    RwEq P.generatorRoundTrip (Path.refl P.idealGenerator) :=
  P.generator_fixed_cancel_rweq

/-- The law of `δ` for a sum, multiplied by `p`. -/
noncomputable def deltaAddPath (a b : A) :
    Path (p * P.delta (a + b)) (p * (P.delta a + P.delta b) + (a ^ p + b ^ p - (a + b) ^ p)) :=
  Path.stepChain (by
    have h := map_add P.frobenius a b
    rw [(P.phiDeltaPath _).toEq, (P.phiDeltaPath _).toEq, (P.phiDeltaPath _).toEq] at h
    linear_combination h)

/-- The law of `δ` for a product, multiplied by `p`. -/
noncomputable def deltaMulPath (a b : A) :
    Path (p * P.delta (a * b))
      (p * (a ^ p * P.delta b + b ^ p * P.delta a + p * P.delta a * P.delta b)) :=
  Path.stepChain (by
    have h := map_mul P.frobenius a b
    rw [(P.phiDeltaPath _).toEq, (P.phiDeltaPath _).toEq, (P.phiDeltaPath _).toEq, mul_pow] at h
    linear_combination h)

/-- If `p` isn't a zero divisor, `δ 1` is zero. -/
theorem delta_one (hp : ∀ a : A, p * a = 0 → a = 0) : P.delta 1 = 0 := by
  refine hp _ ?_
  have h := map_one P.frobenius
  rw [(P.phiDeltaPath _).toEq, one_pow] at h
  linear_combination h

/-- If `p` isn't a zero divisor, `δ p` is `1 - p^(p - 1)`. -/
theorem delta_prime (hp : ∀ a : A, p * a = 0 → a = 0) (h0 : p ≠ 0) :
    P.delta p = 1 - (p : A) ^ (p - 1) := by
  refine sub_eq_zero.1 (hp _ ?_)
  have h := map_natCast P.frobenius p
  rw [(P.phiDeltaPath _).toEq] at h
  have h1 : (p : A) ^ p = p * (p : A) ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
  linear_combination h - h1

end PrismPathData

/-- Trivial prism package on the ring with one element. -/
noncomputable def trivialPrismPathData : PrismPathData 2 PUnit where
  frobenius := RingHom.id PUnit
  delta := fun _ => PUnit.unit
  idealGenerator := PUnit.unit
  phiDeltaPath := fun _ => Path.refl PUnit.unit
  nygaardPath := fun _ => Path.refl PUnit.unit
  generatorFixedPath := Path.refl PUnit.unit
  prismConditionPath := ⟨PUnit.unit, Path.refl PUnit.unit⟩
  phiDeltaStep := fun _ => PrismStep.delta_right_unit _
  nygaardStep := fun _ => PrismStep.frobenius_left_unit _
  generatorFixedStep := PrismStep.delta_right_unit _

/-! ## The integers -/

/-- The small theorem of Fermat for integers. -/
theorem prime_dvd_sub_pow (p : Nat) [Fact p.Prime] (a : Int) : (p : Int) ∣ a - a ^ p := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, ZMod.pow_card, sub_self]

/-- The integers with the identity as lift of Frobenius, and the ideal of `p`. -/
noncomputable def integers (p : Nat) [Fact p.Prime] : PrismPathData p Int where
  frobenius := RingHom.id Int
  delta := fun a => (a - a ^ p) / p
  idealGenerator := p
  phiDeltaPath := fun a => Path.stepChain (by
    show a = a ^ p + p * ((a - a ^ p) / p)
    rw [Int.mul_ediv_cancel' (prime_dvd_sub_pow p a), add_sub_cancel])
  nygaardPath := fun _ => Path.refl _
  generatorFixedPath := Path.refl _
  prismConditionPath := ⟨1, Path.stepChain (one_mul _).symm⟩
  phiDeltaStep := fun _ => PrismStep.delta_right_unit _
  nygaardStep := fun _ => PrismStep.frobenius_left_unit _
  generatorFixedStep := PrismStep.delta_right_unit _

/-- The integer `p` is distinguished: `δ p` isn't divisible by `p`. -/
theorem integers_distinguished (p : Nat) [hp : Fact p.Prime] :
    ¬ (p : Int) ∣ (integers p).delta p := by
  have h0 : (p : Int) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [(integers p).delta_prime (fun a h => (mul_eq_zero.1 h).resolve_left h0) hp.out.ne_zero]
  intro h
  have h1 : (p : Int) ∣ (p : Int) ^ (p - 1) :=
    dvd_pow_self _ (Nat.sub_ne_zero_of_lt hp.out.one_lt)
  have h2 : (p : Int) ∣ 1 := (dvd_sub_left h1).1 h
  exact hp.out.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h2))

/-- The lift of Frobenius and `δ` are different maps. -/
theorem delta_ne_frobenius (p : Nat) [Fact p.Prime] :
    (integers p).frobenius 1 ≠ (integers p).delta 1 := by
  show (1 : Int) ≠ (1 - 1 ^ p) / p
  rw [one_pow, sub_self, Int.zero_ediv]
  decide

end Prismatic
end ComputationalPaths
