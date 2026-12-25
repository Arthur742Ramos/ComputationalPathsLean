/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Data.ZMod.Basic

/-!
# TR and TC in degree zero

The degree-zero part of the TR tower, as a tower of commutative groups with
restriction, Frobenius and Verschiebung maps, and an algebraic approximation to
its topological cyclic homology: the compatible sequences fixed by both
restriction and Frobenius. This is the strict equalizer in degree zero. The
degree-zero homotopy group of TC can also receive a contribution from degree
one, which is not modelled here.

The example is the field with `p` elements, where level `n` is `ℤ/pⁿ⁺¹`. There
`FV = p`, so `FV` is not the identity, and every integer gives an element of TC,
different integers giving different ones.

These towers come from topological Hochschild homology, which is motivation
only here: neither ring spectra nor THH is defined.

## Key results

| Definition/Theorem | Description |
|-------------------|-------------|
| `TRData` | A TR tower in degree zero |
| `TRData.multiple_eq_zero_of_fv` | `FV x = x` forces `(p - 1) x = 0` |
| `TC` | Compatible sequences with `R x = x` and `F x = x` |
| `finiteFieldTR` | The tower of the field with `p` elements |
| `finiteFieldTR_frobenius_verschiebung_ne` | There `F (V x)` is `p x`, not `x` |
| `finiteFieldTC_injective` | The integers embed in its TC |

## References

- Hesselholt-Madsen, "On the K-theory of finite algebras over Witt vectors"
- Nikolaus-Scholze, "On topological cyclic homology"
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace THH

universe u

/-! ## TR towers -/

/-- The sum of `m` copies of `x`, for an addition `add` with neutral element
`zero`. -/
def multiple {X : Type u} (zero : X) (add : X → X → X) : Nat → X → X
  | 0, _ => zero
  | m + 1, x => add (multiple zero add m x) x

/-- A TR tower in degree zero: at each level a commutative group, with additive
maps `R`, `F` and `V` between consecutive levels satisfying `FV = p`, `RF = FR`
and `RV = VR`. -/
structure TRData where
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
  /-- Restriction and Frobenius commute. -/
  restriction_frobenius : (n : Nat) → (x : level (n + 1 + 1)) →
    Path (restriction n (frobenius (n + 1) x))
      (frobenius n (restriction (n + 1) x))
  /-- Restriction and Verschiebung commute. -/
  restriction_verschiebung : (n : Nat) → (x : level (n + 1)) →
    Path (restriction (n + 1) (verschiebung (n + 1) x))
      (verschiebung n (restriction n x))

/-- The prime of a TR tower is greater than 1. -/
theorem TRData.prime_pos (T : TRData) : T.prime > 1 :=
  T.isPrime.one_lt

/-- `FV` is the identity on a level only if `p - 1` kills that level: if `F(V x) = x`,
then the sum of `p - 1` copies of `x` is zero. -/
theorem TRData.multiple_eq_zero_of_fv (T : TRData) (n : Nat)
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
noncomputable def finiteFieldTR (hp : Nat.Prime p) : TRData.{0} where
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
  restriction_frobenius := fun _ _ => Path.refl _
  restriction_verschiebung := fun n x => Path.stepChain (by
    have : NeZero (p ^ (n + 1)) :=
      ⟨Nat.pos_iff_ne_zero.mp (Nat.pow_pos hp.pos)⟩
    have : NeZero (p ^ (n + 1 + 1)) :=
      ⟨Nat.pos_iff_ne_zero.mp (Nat.pow_pos hp.pos)⟩
    have hd : p ^ (n + 1 + 1) ∣ p ^ (n + 1 + 1 + 1) :=
      Nat.pow_dvd_pow p (Nat.le_succ _)
    have hv : (ZMod.cast x : ZMod (p ^ (n + 1))).val = x.val % p ^ (n + 1) := by
      rw [ZMod.cast_eq_val, ZMod.val_natCast]
    rw [ZMod.cast_natCast hd, ZMod.natCast_eq_natCast_iff', hv,
      mul_mod_pow_succ])

/-- At the prime 2, F(V 1) = 2 in ℤ/4. -/
noncomputable def finiteFieldTR_two :
    Path ((finiteFieldTR 2 Nat.prime_two).frobenius 1
        ((finiteFieldTR 2 Nat.prime_two).verschiebung 1 (1 : ZMod 4)))
      (2 : ZMod 4) :=
  Path.trans ((finiteFieldTR 2 Nat.prime_two).fv_relation 1 (1 : ZMod 4))
    (Path.stepChain (by
      show multiple (0 : ZMod 4) (fun x y => x + y) 2 1 = 2
      decide))

/-- So the composite FV is not the identity. -/
theorem finiteFieldTR_frobenius_verschiebung_ne :
    (finiteFieldTR 2 Nat.prime_two).frobenius 1
        ((finiteFieldTR 2 Nat.prime_two).verschiebung 1 (1 : ZMod 4)) ≠ (1 : ZMod 4) := by
  intro h
  have h2 : (2 : ZMod 4) = 1 := finiteFieldTR_two.toEq.symm.trans h
  revert h2
  decide

/-! ## TC in degree zero -/

/-- The strict equalizer of restriction and Frobenius in degree zero: the sequences
`x n` in level `n` with `R (x (n+1)) = x n` and `F (x (n+1)) = x n`. It leaves out any
contribution of degree one to the degree-zero group of TC. -/
def TC (T : TRData.{u}) : Type u :=
  { x : (n : Nat) → T.level n //
    (∀ n, T.restriction n (x (n + 1)) = x n) ∧
      ∀ n, T.frobenius n (x (n + 1)) = x n }

/-- The element of TC of the field with `p` elements given by an integer. The
whole group is the `p`-adic integers; that is not proved here. -/
noncomputable def finiteFieldTC (hp : Nat.Prime p) (m : ℤ) :
    TC (finiteFieldTR p hp) :=
  ⟨fun n => (m : ZMod (p ^ (n + 1))),
    have compatible : ∀ n, (ZMod.cast (m : ZMod (p ^ (n + 1 + 1))) :
        ZMod (p ^ (n + 1))) = (m : ZMod (p ^ (n + 1))) := fun n =>
      ZMod.cast_intCast (Nat.pow_dvd_pow p (Nat.le_succ (n + 1))) m
    ⟨compatible, compatible⟩⟩

/-- Different integers give different elements. -/
theorem finiteFieldTC_injective (hp : Nat.Prime p) :
    Function.Injective (finiteFieldTC p hp) := by
  intro a b h
  have level : ∀ n, ((p ^ (n + 1) : ℕ) : ℤ) ∣ b - a := fun n => by
    have hn : (a : ZMod (p ^ (n + 1))) = (b : ZMod (p ^ (n + 1))) :=
      _root_.congrFun (_root_.congrArg Subtype.val h) n
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub a b _).mp hn
  have big : (b - a).natAbs < p ^ ((b - a).natAbs + 1) :=
    Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self hp.one_lt)
  have zero : b - a = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (level (b - a).natAbs)
      (by simpa using big)
  omega

end FiniteField

end THH
end Homotopy
end Path
end ComputationalPaths
