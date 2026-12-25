/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Local Cohomology

This module formalizes local cohomology with support in a principal ideal `(a)`.
There it has two groups: H⁰ is the part of a module that a power of `a` kills,
and H¹ is the colimit of the quotients `M/aⁿM`, whose transition maps are the
multiplication by `a`. The groups for several generators and local duality are not
formalized.

## Key Constructions

- `localCoh0`: H⁰ as a submodule
- `localCoh0_pow`: it depends only on the radical of the ideal
- `localCoh0_exact`: it is left exact
- `Depth0`, `depth0_iff`: depth zero, and when the module has H⁰ ≠ 0
- `Vanishes1`: when the class of an element of `M/aⁿM` in H¹ is zero
- `connecting`: the connecting map from H⁰ to H¹
- `vanishes1_regular`, `vanishes1_torsion`: H¹ for a nonzerodivisor and for a torsion module

## References

- Brodmann-Sharp, "Local Cohomology"
- Grothendieck, "Local Cohomology (SGA 2)"
- Hartshorne, "Local Cohomology"
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace LocalCohomology

universe u v

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-! ## Degree zero -/

/-- `H⁰` with support in `(a)`: the elements that a power of `a` kills. -/
def localCoh0 (a : R) (M : Type v) [AddCommGroup M] [Module R M] : Submodule R M where
  carrier := { m | ∃ n : Nat, a ^ n • m = 0 }
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro x y ⟨n, hx⟩ ⟨m, hy⟩
    refine ⟨n + m, ?_⟩
    rw [smul_add, pow_add, mul_smul, mul_smul, hy, smul_zero, add_zero, smul_comm, hx, smul_zero]
  smul_mem' := by
    rintro r x ⟨n, hx⟩
    exact ⟨n, by rw [smul_comm, hx, smul_zero]⟩

/-- It depends only on the radical of the ideal: a power of `a` gives the same submodule. -/
noncomputable def localCoh0_pow (a : R) (k : Nat) :
    Path (localCoh0 (a ^ (k + 1)) M) (localCoh0 a M) :=
  Path.stepChain (by
    ext m
    constructor
    · rintro ⟨n, h⟩
      exact ⟨(k + 1) * n, by rw [pow_mul, h]⟩
    · rintro ⟨n, h⟩
      refine ⟨n, ?_⟩
      rw [← pow_mul, show (k + 1) * n = k * n + n by ring, pow_add, mul_smul, h, smul_zero])

/-- Left exactness: for a submodule `N` of `M` the group `H⁰(N)` consists of the elements of
`H⁰(M)` in `N`. -/
theorem localCoh0_exact (a : R) (N : Submodule R M) (x : N) :
    x ∈ localCoh0 a N ↔ (x : M) ∈ localCoh0 a M := by
  constructor
  · rintro ⟨n, h⟩
    exact ⟨n, _root_.congrArg Subtype.val h⟩
  · rintro ⟨n, h⟩
    exact ⟨n, Subtype.ext h⟩

/-- The quotient by `H⁰` has none itself: if a power of `a` maps `m` into `H⁰`, then `m` is in
`H⁰`. -/
theorem localCoh0_quotient (a : R) (n : Nat) (m : M) (h : a ^ n • m ∈ localCoh0 a M) :
    m ∈ localCoh0 a M := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + n, by rw [pow_add, mul_smul, hk]⟩

/-- The module has depth zero at `(a)`: some nonzero element is killed by `a`. -/
def Depth0 (a : R) (M : Type v) [AddCommGroup M] [Module R M] : Prop := ∃ m : M, m ≠ 0 ∧ a • m = 0

/-- The depth is zero exactly if `H⁰` is not zero. -/
theorem depth0_iff (a : R) : Depth0 a M ↔ localCoh0 a M ≠ ⊥ := by
  constructor
  · rintro ⟨m, hm, h⟩ h0
    have h1 : m ∈ localCoh0 a M := ⟨1, by rw [pow_one, h]⟩
    rw [h0] at h1
    exact hm ((Submodule.mem_bot R).1 h1)
  · intro h
    by_contra hd
    refine h ((Submodule.eq_bot_iff _).2 ?_)
    rintro m ⟨n, hn⟩
    induction n with
    | zero => rwa [pow_zero, one_smul] at hn
    | succ n ih =>
        refine ih ?_
        by_contra h1
        exact hd ⟨a ^ n • m, h1, by rw [← mul_smul, ← pow_succ', hn]⟩

/-! ## Degree one -/

/-- The class of `m` in `M/aⁿM` is zero in `H¹`, the colimit under multiplication by `a`. -/
def Vanishes1 (a : R) (n : Nat) (m : M) : Prop := ∃ (k : Nat) (y : M), a ^ k • m = a ^ (n + k) • y

/-- The class of `m` in `M/aⁿM` and the class of `a m` in `M/aⁿ⁺¹M` are equal in `H¹`. -/
theorem vanishes1_transition (a : R) (n : Nat) (m : M) :
    Vanishes1 a (n + 1) (a • m) ↔ Vanishes1 a n m := by
  constructor
  · rintro ⟨k, y, h⟩
    refine ⟨k + 1, y, ?_⟩
    rw [pow_succ, mul_smul, h, show n + 1 + k = n + (k + 1) by omega]
  · rintro ⟨k, y, h⟩
    refine ⟨k, y, ?_⟩
    rw [smul_comm, h, ← mul_smul, ← pow_succ', show n + k + 1 = n + 1 + k by omega]

/-- The classes that vanish form a subgroup. -/
theorem vanishes1_add (a : R) (n : Nat) (m m' : M) (h : Vanishes1 a n m)
    (h' : Vanishes1 a n m') : Vanishes1 a n (m + m') := by
  obtain ⟨k, y, h⟩ := h
  obtain ⟨k', y', h'⟩ := h'
  refine ⟨k + k', y + y', ?_⟩
  have e1 : a ^ (k + k') • m = a ^ (n + (k + k')) • y := by
    rw [show k + k' = k' + k by omega, pow_add, mul_smul, h, ← mul_smul, ← pow_add]
    congr 2
    omega
  have e2 : a ^ (k + k') • m' = a ^ (n + (k + k')) • y' := by
    rw [pow_add, mul_smul, h', ← mul_smul, ← pow_add]
    congr 2
    omega
  rw [smul_add, e1, e2, smul_add]

/-- If `a` is a nonzerodivisor on the module, a class vanishes exactly if it vanishes in
`M/aⁿM` already. -/
theorem vanishes1_regular (a : R) (ha : ∀ x : M, a • x = 0 → x = 0) (n : Nat) (m : M) :
    Vanishes1 a n m ↔ ∃ y : M, m = a ^ n • y := by
  constructor
  · rintro ⟨k, y, h⟩
    refine ⟨y, sub_eq_zero.1 ?_⟩
    have h1 : a ^ k • (m - a ^ n • y) = 0 := by
      rw [smul_sub, h, ← mul_smul, ← pow_add, Nat.add_comm n k, sub_self]
    clear h
    induction k with
    | zero => rwa [pow_zero, one_smul] at h1
    | succ k ih => exact ih (ha _ (by rw [← mul_smul, ← pow_succ', h1]))
  · rintro ⟨y, rfl⟩
    exact ⟨0, y, by rw [pow_zero, one_smul, Nat.add_zero]⟩

/-- For a module that is killed by powers of `a`, all classes vanish. -/
theorem vanishes1_torsion (a : R) (h : ∀ m : M, m ∈ localCoh0 a M) (n : Nat) (m : M) :
    Vanishes1 a n m := by
  obtain ⟨k, hk⟩ := h m
  exact ⟨k, 0, by rw [hk, smul_zero]⟩

/-- The connecting map of a submodule: if `m` represents an element of `H⁰(M/N)`, so that
`aⁿ m` is in `N`, then the class of `aⁿ m` in `N/aⁿN` vanishes in `H¹(N)` exactly if `m` can be
changed by an element of `N` to an element of `H⁰(M)`. -/
theorem connecting (a : R) (N : Submodule R M) (n : Nat) (m : M) (h : a ^ n • m ∈ N) :
    Vanishes1 a n (⟨a ^ n • m, h⟩ : N) ↔ ∃ y ∈ N, m - y ∈ localCoh0 a M := by
  constructor
  · rintro ⟨k, y, h1⟩
    refine ⟨y, y.2, n + k, ?_⟩
    have h2 : a ^ k • a ^ n • m = a ^ (n + k) • (y : M) := _root_.congrArg Subtype.val h1
    rw [smul_sub, ← h2, ← mul_smul, ← pow_add, Nat.add_comm k n, sub_self]
  · rintro ⟨y, hy, k, h1⟩
    refine ⟨k, ⟨y, hy⟩, Subtype.ext ?_⟩
    show a ^ k • a ^ n • m = a ^ (n + k) • y
    rw [smul_sub, sub_eq_zero] at h1
    rw [smul_comm, h1, ← mul_smul, ← pow_add]

/-! ## Examples over the integers -/

/-- For `a = 2` the integers have no `H⁰`, and the integers modulo 12 have one that contains 3
and not 1. -/
theorem localCoh0_examples :
    (∀ m : Int, m ∈ localCoh0 (2 : Int) Int → m = 0) ∧
      (3 : ZMod 12) ∈ localCoh0 (2 : ZMod 12) (ZMod 12) ∧
      (1 : ZMod 12) ∉ localCoh0 (2 : ZMod 12) (ZMod 12) := by
  refine ⟨?_, ⟨2, by decide⟩, ?_⟩
  · rintro m ⟨n, h⟩
    rw [smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero n (by decide))
  · rintro ⟨n, h⟩
    rw [smul_eq_mul, mul_one] at h
    have key : ∀ n : Nat, (2 : ZMod 12) ^ n = 1 ∨ (2 : ZMod 12) ^ n = 2 ∨
        (2 : ZMod 12) ^ n = 4 ∨ (2 : ZMod 12) ^ n = 8 := by
      intro n
      induction n with
      | zero => exact Or.inl (pow_zero _)
      | succ n ih =>
          rw [pow_succ]
          rcases ih with e | e | e | e <;> rw [e] <;> decide
    rcases key n with e | e | e | e <;> rw [e] at h <;> exact absurd h (by decide)

/-- The class of 1 in `ℤ/2` is not zero in `H¹`, so the integers have `H¹ ≠ 0`. -/
theorem localCoh1_int : ¬ Vanishes1 (2 : Int) 1 (1 : Int) := by
  rw [vanishes1_regular (2 : Int) (fun x h => by rw [smul_eq_mul] at h; omega)]
  rintro ⟨y, h⟩
  rw [smul_eq_mul, pow_one] at h
  omega

end LocalCohomology
end Algebra
end Path
end ComputationalPaths
