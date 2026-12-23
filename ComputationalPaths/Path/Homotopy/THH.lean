/-
# Topological Hochschild Homology (THH)

This module formalizes topological Hochschild homology and related invariants
in the computational paths framework. THH is the homotopy-theoretic analogue
of Hochschild homology.

## Mathematical Background

For a ring spectrum A, topological Hochschild homology THH(A) is defined as
the geometric realization of the cyclic bar construction.

Key related invariants:
- TC (topological cyclic homology): homotopy fixed points of the cyclotomic structure
- TR: iterated fixed points
- Bokstedt periodicity: THH(F_p) = F_p[sigma] with |sigma| = 2

## Key Results

| Definition/Theorem | Description |
|-------------------|-------------|
| `RingSpectrum` | Ring spectrum with multiplicative structure |
| `CyclicBarData` | Cyclic bar construction skeleton |
| `THHData` | THH with cyclic structure |
| `CyclotomicData` | Cyclotomic structure on THH |
| `TRData` | Iterated fixed-point TR construction, a tower of commutative groups |
| `TCData` | Topological cyclic homology |
| `BokstedtPeriodicity` | Bokstedt periodicity structure |
| `finiteFieldTR` | TR in degree 0 of the field with p elements: ℤ/pⁿ⁺¹ |
| `finiteFieldTR_frobenius_verschiebung_ne` | there F(V x) is p x, not x |

## References

- Bokstedt, "Topological Hochschild homology"
- Hesselholt-Madsen, "On the K-theory of finite algebras over Witt vectors"
- Nikolaus-Scholze, "On topological cyclic homology"
-/

import ComputationalPaths.Path.Homotopy.StableHomotopy
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Data.ZMod.Basic

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace THH

open StableHomotopy SuspensionLoop

universe u

/-! ## Ring Spectra -/

/-- A ring spectrum: a spectrum with multiplicative structure. -/
structure RingSpectrum.{u_1} extends Spectrum.{u_1} where
  /-- Unit map at each level. -/
  unitLevel : (n : Nat) → (toSpectrum.level n).carrier → (toSpectrum.level n).carrier
  /-- Multiplication at each level. -/
  mulLevel : (n : Nat) → (toSpectrum.level n).carrier → (toSpectrum.level n).carrier →
    (toSpectrum.level n).carrier
  /-- Unit is left identity (Path-witnessed). -/
  mul_unit_left : (n : Nat) → (x : (toSpectrum.level n).carrier) →
    Path (mulLevel n (unitLevel n x) x) x
  /-- Unit is right identity (Path-witnessed). -/
  mul_unit_right : (n : Nat) → (x : (toSpectrum.level n).carrier) →
    Path (mulLevel n x (unitLevel n x)) x

/-- A commutative ring spectrum. -/
structure CommRingSpectrum.{u_1} extends RingSpectrum.{u_1} where
  /-- Commutativity (Path-witnessed). -/
  mul_comm : (n : Nat) → (x y : (toRingSpectrum.toSpectrum.level n).carrier) →
    Path (toRingSpectrum.mulLevel n x y) (toRingSpectrum.mulLevel n y x)

/-! ## Cyclic Bar Construction -/

/-- Cyclic bar construction data for a ring spectrum. -/
structure CyclicBarData (A : RingSpectrum) where
  /-- Simplicial levels. -/
  level : (n : Nat) → Type u
  /-- Face maps. -/
  face : (n : Nat) → Fin (n + 2) → level (n + 1) → level n
  /-- Degeneracy maps. -/
  degen : (n : Nat) → Fin (n + 1) → level n → level (n + 1)
  /-- Cyclic operator t_n of order n+1. -/
  cyclic : (n : Nat) → level n → level n

/-! ## Topological Hochschild Homology -/

/-- THH data: the geometric realization of the cyclic bar construction,
    together with the S1-action inherited from the cyclic structure. -/
structure THHData.{u_1, u_2} (A : RingSpectrum.{u_1}) where
  /-- The underlying type (geometric realization). -/
  carrier : Type u
  /-- The cyclic bar construction it arises from. -/
  bar : CyclicBarData.{u_2, _} A
  /-- S1-action on the carrier (cyclic rotation). -/
  circleAction : carrier → carrier

/-! ## Cyclotomic Structure -/

/-- Fixed-point data for a cyclic group action. -/
structure FixedPointData where
  /-- The ambient type. -/
  ambient : Type u
  /-- The fixed-point subtype. -/
  fixed : Type u
  /-- Inclusion of fixed points. -/
  inclusion : fixed → ambient
  /-- Inclusion is injective (Path-witnessed). -/
  inclusion_inj : ∀ x y : fixed,
    Path (inclusion x) (inclusion y) → Path x y

/-- Cyclotomic structure on THH data. -/
structure CyclotomicData.{u_1, u_2, u_3, u_4} (A : RingSpectrum.{u_1}) extends THHData.{u_2, _, u_3} A where
  /-- Prime for the cyclotomic structure. -/
  prime : Nat
  /-- Primality witness. -/
  prime_pos : prime > 1
  /-- C_{p^n}-fixed points of THH. -/
  fixedPoints : (n : Nat) → FixedPointData.{u_4}
  /-- Frobenius map. -/
  frobenius : (n : Nat) → (fixedPoints (n + 1)).fixed → (fixedPoints n).fixed
  /-- Restriction map. -/
  restriction : (n : Nat) → (fixedPoints (n + 1)).fixed → (fixedPoints n).fixed

/-! ## TR: Iterated Fixed Points -/

/-- The sum of `m` copies of `x`, for an addition `add` with neutral element
`zero`. -/
def multiple {X : Type u} (zero : X) (add : X → X → X) : Nat → X → X
  | 0, _ => zero
  | m + 1, x => add (multiple zero add m x) x

/-- TR^n(A; p): the levels of the TR tower.  Each level is a commutative group, and the
three maps between the levels are additive. -/
structure TRData (A : RingSpectrum) where
  /-- The prime. -/
  prime : Nat
  /-- It is a prime number. -/
  isPrime : Nat.Prime prime
  /-- TR at each level. -/
  level : (n : Nat) → Type u
  /-- The zero of each level. -/
  zero : (n : Nat) → level n
  /-- The addition of each level. -/
  add : (n : Nat) → level n → level n → level n
  /-- The negatives of each level. -/
  neg : (n : Nat) → level n → level n
  /-- Addition is associative. -/
  add_assoc : (n : Nat) → (x y z : level n) →
    Path (add n (add n x y) z) (add n x (add n y z))
  /-- Addition is commutative. -/
  add_comm : (n : Nat) → (x y : level n) → Path (add n x y) (add n y x)
  /-- Zero is neutral. -/
  zero_add : (n : Nat) → (x : level n) → Path (add n (zero n) x) x
  /-- Negatives cancel. -/
  neg_add : (n : Nat) → (x : level n) → Path (add n (neg n x) x) (zero n)
  /-- Restriction maps R : TR^{n+1} -> TR^n. -/
  restriction : (n : Nat) → level (n + 1) → level n
  /-- Frobenius maps F : TR^{n+1} -> TR^n. -/
  frobenius : (n : Nat) → level (n + 1) → level n
  /-- Verschiebung maps V : TR^n -> TR^{n+1}. -/
  verschiebung : (n : Nat) → level n → level (n + 1)
  /-- Restriction is additive. -/
  restriction_add : (n : Nat) → (x y : level (n + 1)) →
    Path (restriction n (add (n + 1) x y)) (add n (restriction n x) (restriction n y))
  /-- The Frobenius is additive. -/
  frobenius_add : (n : Nat) → (x y : level (n + 1)) →
    Path (frobenius n (add (n + 1) x y)) (add n (frobenius n x) (frobenius n y))
  /-- The Verschiebung is additive. -/
  verschiebung_add : (n : Nat) → (x y : level n) →
    Path (verschiebung n (add n x y))
      (add (n + 1) (verschiebung n x) (verschiebung n y))
  /-- FV = p: the composite is the sum of `p` copies. -/
  fv_relation : (n : Nat) → (x : level n) →
    Path (frobenius n (verschiebung n x)) (multiple (zero n) (add n) prime x)

/-- The prime of a TR tower is greater than 1. -/
theorem TRData.prime_pos {A : RingSpectrum} (T : TRData A) : T.prime > 1 :=
  T.isPrime.one_lt

/-- `FV` is the identity on a level only if `p - 1` kills that level: if `F(V x) = x`,
then the sum of `p - 1` copies of `x` is zero. -/
theorem TRData.multiple_eq_zero_of_fv {A : RingSpectrum} (T : TRData A) (n : Nat)
    (x : T.level n) (h : T.frobenius n (T.verschiebung n x) = x) :
    multiple (T.zero n) (T.add n) (T.prime - 1) x = T.zero n := by
  have hp : T.prime = T.prime - 1 + 1 :=
    (Nat.sub_add_cancel (Nat.le_of_lt T.prime_pos)).symm
  have h1 := (T.fv_relation n x).toEq
  rw [h, hp] at h1
  have h2 : x = T.add n (multiple (T.zero n) (T.add n) (T.prime - 1) x) x := h1
  generalize multiple (T.zero n) (T.add n) (T.prime - 1) x = m at h2 ⊢
  have hz := (T.neg_add n x).toEq
  calc m = T.add n (T.zero n) m := (T.zero_add n m).toEq.symm
    _ = T.add n (T.add n (T.neg n x) x) m := by rw [hz]
    _ = T.add n (T.neg n x) (T.add n x m) := (T.add_assoc n _ _ _).toEq
    _ = T.add n (T.neg n x) (T.add n m x) := by rw [(T.add_comm n x m).toEq]
    _ = T.add n (T.neg n x) x := by rw [← h2]
    _ = T.zero n := hz

/-! ### TR of the field with p elements, in degree zero -/

section FiniteField

variable (p : Nat)

/-- Adding residues repeatedly is multiplication. -/
theorem multiple_zmod (N m : Nat) (x : ZMod N) :
    multiple (0 : ZMod N) (fun x y => x + y) m x = (m : ZMod N) * x := by
  induction m with
  | zero => simp [multiple]
  | succ m ih =>
      show multiple (0 : ZMod N) (fun x y => x + y) m x + x = _
      rw [ih]
      rw [Nat.cast_succ, add_mul, one_mul]

/-- Multiplication by `p` takes residues mod `pⁿ⁺¹` to residues mod `pⁿ⁺²`. -/
theorem mul_mod_pow_succ (n a : Nat) :
    p * (a % p ^ (n + 1)) % p ^ (n + 1 + 1) = p * a % p ^ (n + 1 + 1) := by
  have h : p ^ (n + 1 + 1) = p * p ^ (n + 1) := by
    rw [Nat.pow_succ p (n + 1), Nat.mul_comm]
  rw [h, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]

/-- The degree-zero part of the TR tower of the field with `p` elements, `p` prime.  Level `n`
is the ring of Witt vectors of length `n + 1`, which is ℤ/pⁿ⁺¹.  Restriction and
Frobenius are both reduction, and the Verschiebung is multiplication by `p`. -/
noncomputable def finiteFieldTR (A : RingSpectrum) (hp : Nat.Prime p) :
    TRData.{_, 0} A where
  prime := p
  isPrime := hp
  level := fun n => ZMod (p ^ (n + 1))
  zero := fun _ => 0
  add := fun _ x y => x + y
  neg := fun _ x => -x
  add_assoc := fun _ x y z => Path.stepChain (_root_.add_assoc x y z)
  add_comm := fun _ x y => Path.stepChain (_root_.add_comm x y)
  zero_add := fun _ x => Path.stepChain (_root_.zero_add x)
  neg_add := fun _ x => Path.stepChain (neg_add_cancel x)
  restriction := fun _ x => ZMod.cast x
  frobenius := fun _ x => ZMod.cast x
  verschiebung := fun _ x => ((p * x.val : Nat) : ZMod _)
  restriction_add := fun n x y => Path.stepChain
    (ZMod.cast_add (Nat.pow_dvd_pow p (Nat.le_succ (n + 1))) x y)
  frobenius_add := fun n x y => Path.stepChain
    (ZMod.cast_add (Nat.pow_dvd_pow p (Nat.le_succ (n + 1))) x y)
  verschiebung_add := fun n x y => Path.stepChain (by
    have : NeZero (p ^ (n + 1)) :=
      ⟨Nat.pos_iff_ne_zero.mp (Nat.pow_pos hp.pos)⟩
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', ZMod.val_add, mul_mod_pow_succ,
      Nat.mul_add])
  fv_relation := fun n x => Path.stepChain (by
    have : NeZero (p ^ (n + 1)) :=
      ⟨Nat.pos_iff_ne_zero.mp (Nat.pow_pos hp.pos)⟩
    have hd : p ^ (n + 1) ∣ p ^ (n + 1 + 1) := Nat.pow_dvd_pow p (Nat.le_succ _)
    rw [multiple_zmod, ZMod.cast_natCast hd, Nat.cast_mul, ZMod.natCast_zmod_val])

/-- At the prime 2, F(V 1) = 2 in ℤ/4. -/
noncomputable def finiteFieldTR_two (A : RingSpectrum) :
    Path ((finiteFieldTR 2 A Nat.prime_two).frobenius 1
        ((finiteFieldTR 2 A Nat.prime_two).verschiebung 1 (1 : ZMod 4)))
      (2 : ZMod 4) :=
  Path.trans ((finiteFieldTR 2 A Nat.prime_two).fv_relation 1 (1 : ZMod 4))
    (Path.stepChain (by
      show multiple (0 : ZMod 4) (fun x y => x + y) 2 1 = 2
      decide))

/-- So the composite FV is not the identity. -/
theorem finiteFieldTR_frobenius_verschiebung_ne (A : RingSpectrum) :
    (finiteFieldTR 2 A Nat.prime_two).frobenius 1
        ((finiteFieldTR 2 A Nat.prime_two).verschiebung 1 (1 : ZMod 4)) ≠ (1 : ZMod 4) := by
  intro h
  have h2 : (2 : ZMod 4) = 1 := (finiteFieldTR_two A).toEq.symm.trans h
  revert h2
  decide

end FiniteField

/-! ## TC: Topological Cyclic Homology -/

/-- TC(A) as the homotopy equalizer of R and F on TR. -/
structure TCData.{u_1, u_2} (A : RingSpectrum.{u_1}) where
  /-- The underlying TR data. -/
  tr : TRData.{u_2, _} A
  /-- TC as the equalizer type. -/
  carrier : Type u
  /-- Projection to each TR level. -/
  project : (n : Nat) → carrier → tr.level n
  /-- The equalizer condition (Path-witnessed). -/
  equalizer : (n : Nat) → (x : carrier) →
    Path (tr.restriction n (project (n + 1) x))
         (tr.frobenius n (project (n + 1) x))

/-- TC is a sub-structure of TR^1. -/
noncomputable def tc_to_tr1 {A : RingSpectrum} (T : TCData A) : T.carrier → T.tr.level 1 :=
  T.project 1

/-- The equalizer condition at level 0. -/
noncomputable def tc_equalizer_zero {A : RingSpectrum} (T : TCData A) :
    ∀ x : T.carrier,
      Path (T.tr.restriction 0 (T.project 1 x))
           (T.tr.frobenius 0 (T.project 1 x)) :=
  T.equalizer 0

/-! ## Bokstedt Periodicity -/

/-- Graded ring structure (modeling polynomial rings). -/
structure GradedRing where
  /-- Elements at each degree. -/
  degree : Nat → Type u
  /-- Zero at each degree. -/
  zero : (n : Nat) → degree n
  /-- Addition at each degree. -/
  add : (n : Nat) → degree n → degree n → degree n
  /-- Unit in degree 0. -/
  one : degree 0

/-- Polynomial ring on a single generator of degree d. -/
structure PolynomialGenerator.{u_1} (d : Nat) where
  /-- The graded ring. -/
  ring : GradedRing.{u_1}
  /-- The generator in degree d. -/
  generator : ring.degree d

/-- Bokstedt periodicity: THH(F_p) is a polynomial algebra on sigma in degree 2. -/
structure BokstedtPeriodicity.{u_1} where
  /-- The prime p. -/
  prime : Nat
  /-- Primality. -/
  prime_pos : prime > 1
  /-- THH homotopy groups form a graded ring. -/
  thhGroups : GradedRing.{u_1}
  /-- The periodicity generator sigma in degree 2. -/
  sigma : thhGroups.degree 2
  /-- The graded ring is a polynomial ring on sigma. -/
  isPoly : PolynomialGenerator 2
  /-- The polynomial ring is the THH ring. -/
  poly_ring_eq : isPoly.ring = thhGroups

/-- Bokstedt periodicity implies odd-degree groups are trivial. -/
structure BokstedtEvenConcentration (B : BokstedtPeriodicity) where
  /-- Odd-degree groups are trivial. -/
  odd_trivial : (k : Nat) → (x : B.thhGroups.degree (2 * k + 1)) →
    Path x (B.thhGroups.zero (2 * k + 1))

/-! ## THH and Hochschild Homology Comparison -/

/-- Linearization map from THH to Hochschild homology. -/
structure LinearizationMap where
  /-- Source: THH groups. -/
  thhGroups : (n : Nat) → Type u
  /-- Target: Hochschild homology groups. -/
  hhGroups : (n : Nat) → Type u
  /-- The linearization map. -/
  linearize : (n : Nat) → thhGroups n → hhGroups n
  /-- Linearization is surjective in degree 0. -/
  surj_zero : ∀ y : hhGroups 0, ∃ x : thhGroups 0, Nonempty (Path (linearize 0 x) y)

/-- For a discrete ring, linearization is an equivalence in degree 0. -/
structure LinearizationEquivZero.{u_1} extends LinearizationMap.{u_1} where
  /-- Inverse in degree 0. -/
  inv_zero : hhGroups 0 → thhGroups 0
  /-- Right inverse. -/
  right_inv : ∀ y : hhGroups 0, Path (linearize 0 (inv_zero y)) y
  /-- Left inverse. -/
  left_inv : ∀ x : thhGroups 0, Path (inv_zero (linearize 0 x)) x

/-! ## Trace Maps -/

/-- The Dennis trace map from K-theory to THH. -/
structure DennisTrace (A : RingSpectrum) where
  /-- K-theory groups. -/
  kGroups : (n : Nat) → Type u
  /-- THH groups. -/
  thhGroups : (n : Nat) → Type u
  /-- The trace map. -/
  trace : (n : Nat) → kGroups n → thhGroups n

/-- The cyclotomic trace refines the Dennis trace to land in TC. -/
structure CyclotomicTrace.{u_1, u_2} (A : RingSpectrum.{u_1}) extends DennisTrace.{u_2, _} A where
  /-- TC groups. -/
  tcGroups : (n : Nat) → Type u
  /-- The cyclotomic trace. -/
  cyclotomicTrace : (n : Nat) → kGroups n → tcGroups n
  /-- Projection from TC to THH. -/
  tcToThh : (n : Nat) → tcGroups n → thhGroups n

end THH
end Homotopy
end Path
end ComputationalPaths
