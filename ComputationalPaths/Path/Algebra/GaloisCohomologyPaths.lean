/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Galois Cohomology

This module formalizes the first cohomology of a group with coefficients in a
module, with computational paths for the cocycle condition. It contains the
exactness of the inflation-restriction sequence at H¹, Hilbert's Theorem 90 for
a field with an involution, and the norm of a finite group. Topologies on the
group are not considered, so for a profinite group these are the statements for
its finite quotients.

## Key Constructions
- `Cocycle1`: 1-cocycles, with `Cocycle1.IsCoboundary`.
- `signCocycle_not_coboundary`: a nontrivial class for the sign action on the integers.
- `sign_coboundary_iff`: the first cohomology of this action has order 2.
- `inflation_injective`, `inflation_restriction`: the exact sequence at H¹.
- `hilbert90`: Hilbert Theorem 90 for an involution of a field.
- `hilbert90_fails`: it fails for the identity.
- `norm_invariant`, `norm_coboundary`: the norm in Tate cohomology.

## References
- Serre, "Local Fields" & "Galois Cohomology"
- Neukirch–Schmidt–Wingberg, "Cohomology of Number Fields"
- Milne, "Arithmetic Duality Theorems"
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace GaloisCohomologyPaths

universe u v

/-! ## The first cohomology -/

section Cocycles

variable {G : Type u} {M : Type v} [Group G] [AddCommGroup M] [DistribMulAction G M]

/-- A 1-cocycle of a group with values in a module. -/
structure Cocycle1 (G : Type u) (M : Type v) [Group G] [AddCommGroup M] [DistribMulAction G M] where
  /-- The function. -/
  toFun : G → M
  /-- The cocycle condition. -/
  cocycle : ∀ g h, Path (toFun (g * h)) (toFun g + g • toFun h)

namespace Cocycle1

/-- The coboundary of an element. -/
noncomputable def coboundary (G : Type u) [Group G] [DistribMulAction G M] (m : M) :
    Cocycle1 G M where
  toFun := fun g => g • m - m
  cocycle := fun g h => Path.stepChain (by rw [smul_sub, mul_smul]; abel)

/-- The sum of a cocycle and a coboundary. -/
noncomputable def shift (f : Cocycle1 G M) (m : M) : Cocycle1 G M where
  toFun := fun g => f.toFun g - (g • m - m)
  cocycle := fun g h => Path.stepChain (by
    rw [(f.cocycle g h).toEq, mul_smul, smul_sub, smul_sub]
    abel)

/-- A cocycle is a coboundary, so that its class is zero. -/
def IsCoboundary (f : Cocycle1 G M) : Prop := ∃ m : M, ∀ g, f.toFun g = g • m - m

/-- A cocycle is zero at the identity. -/
noncomputable def map_one (f : Cocycle1 G M) : Path (f.toFun 1) 0 :=
  Path.stepChain (by
    have h := (f.cocycle 1 1).toEq
    rw [one_mul, one_smul] at h
    exact (left_eq_add.1 h))

end Cocycle1

/-! ## The sign action on the integers -/

/-- The cocycle for the sign action of the units 1 and -1 on the integers with the value 1
at -1. -/
noncomputable def signCocycle : Cocycle1 (Units Int) Int where
  toFun := fun u => if u = 1 then 0 else 1
  cocycle := fun g h => Path.stepChain (by
    rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;>
      decide)

/-- A cocycle for the sign action is a coboundary exactly if its value at -1 is even. -/
theorem sign_coboundary_iff (f : Cocycle1 (Units Int) Int) :
    f.IsCoboundary ↔ ∃ k, f.toFun (-1) = 2 * k := by
  have h1 : ∀ m : Int, (-1 : Units Int) • m = -m := fun m => by
    rw [Units.smul_def]
    show (-1 : Int) * m = -m
    ring
  constructor
  · rintro ⟨m, h⟩
    exact ⟨-m, by rw [h, h1]; ring⟩
  · rintro ⟨k, h⟩
    refine ⟨-k, fun g => ?_⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [f.map_one.toEq, one_smul, sub_self]
    · rw [h, h1]
      ring

/-- The class of the cocycle above is not zero. -/
theorem signCocycle_not_coboundary : ¬ signCocycle.IsCoboundary := by
  rw [sign_coboundary_iff]
  rintro ⟨k, h⟩
  have h' : (1 : Int) = 2 * k := h
  omega

/-- If two cocycles for the sign action are both no coboundaries, their difference is one: the
first cohomology has two elements. -/
theorem sign_two_classes (f f' : Cocycle1 (Units Int) Int) (hf : ¬ f.IsCoboundary)
    (hf' : ¬ f'.IsCoboundary) : ∃ m : Int, ∀ g, f.toFun g - f'.toFun g = g • m - m := by
  let d : Cocycle1 (Units Int) Int :=
    { toFun := fun g => f.toFun g - f'.toFun g
      cocycle := fun g h => Path.stepChain (by
        rw [(f.cocycle g h).toEq, (f'.cocycle g h).toEq, smul_sub]
        abel) }
  refine (sign_coboundary_iff d).2 ?_
  rw [sign_coboundary_iff] at hf hf'
  have h1 : f.toFun (-1) % 2 = 1 := by
    by_contra h
    exact hf ⟨f.toFun (-1) / 2, by omega⟩
  have h2 : f'.toFun (-1) % 2 = 1 := by
    by_contra h
    exact hf' ⟨f'.toFun (-1) / 2, by omega⟩
  exact ⟨(f.toFun (-1) - f'.toFun (-1)) / 2, by
    show f.toFun (-1) - f'.toFun (-1) = _
    omega⟩

/-! ## Inflation and restriction -/

/-- A cocycle comes from the quotient by a normal subgroup: it is constant on the cosets, and
its values are invariant under the subgroup. -/
structure IsInflated (N : Subgroup G) (f : Cocycle1 G M) : Prop where
  /-- It is constant on the cosets. -/
  coset : ∀ g, ∀ n ∈ N, f.toFun (g * n) = f.toFun g
  /-- Its values are invariant. -/
  invariant : ∀ g, ∀ n ∈ N, n • f.toFun g = f.toFun g

/-- A cocycle that is zero on a normal subgroup comes from the quotient. -/
theorem inflated_of_zero (N : Subgroup G) [hN : N.Normal] (f : Cocycle1 G M)
    (h : ∀ n ∈ N, f.toFun n = 0) : IsInflated N f := by
  have h1 : ∀ g, ∀ n ∈ N, f.toFun (g * n) = f.toFun g := fun g n hn => by
    rw [(f.cocycle g n).toEq, h n hn, smul_zero, add_zero]
  refine ⟨h1, fun g n hn => ?_⟩
  have h2 := (f.cocycle n g).toEq
  rw [h n hn, zero_add] at h2
  rw [← h2, show n * g = g * (g⁻¹ * n * g) by
    rw [mul_assoc g⁻¹, mul_inv_cancel_left]]
  refine h1 g _ ?_
  have h3 := hN.conj_mem n hn g⁻¹
  rwa [inv_inv] at h3

/-- Exactness at `H¹(G, M)`: the restriction of a class to a normal subgroup is zero exactly
if the class comes from the quotient. -/
theorem inflation_restriction (N : Subgroup G) [N.Normal] (f : Cocycle1 G M) :
    (∃ m : M, ∀ n ∈ N, f.toFun n = n • m - m) ↔ ∃ m : M, IsInflated N (f.shift m) := by
  constructor
  · rintro ⟨m, h⟩
    exact ⟨m, inflated_of_zero N _ (fun n hn => by
      show f.toFun n - (n • m - m) = 0
      rw [h n hn, sub_self])⟩
  · rintro ⟨m, h⟩
    refine ⟨m, fun n hn => ?_⟩
    have h1 := h.coset 1 n hn
    rw [one_mul, (f.shift m).map_one.toEq] at h1
    exact sub_eq_zero.1 h1

/-- Exactness at the first place: if a cocycle that comes from the quotient is the coboundary
of `m`, then `m` is invariant under the subgroup, so the class is zero in the quotient. -/
theorem inflation_injective (N : Subgroup G) (f : Cocycle1 G M) (h : IsInflated N f) (m : M)
    (hm : ∀ g, f.toFun g = g • m - m) : ∀ n ∈ N, n • m = m := by
  intro n hn
  have h1 := h.coset 1 n hn
  rw [one_mul, f.map_one.toEq, hm] at h1
  exact sub_eq_zero.1 h1

/-! ## The norm -/

/-- The norm of an element: the sum of its conjugates. -/
def norm (G : Type u) [Group G] [Fintype G] [DistribMulAction G M] (m : M) : M := ∑ g : G, g • m

/-- The norm is invariant, so it defines classes in degree 0 of Tate cohomology. -/
noncomputable def norm_invariant [Fintype G] (g : G) (m : M) : Path (g • norm G m) (norm G m) :=
  Path.stepChain (by
    unfold norm
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => smul_smul g h m))

/-- The norm of the coboundary elements is zero, as is needed in degree -1. -/
noncomputable def norm_coboundary [Fintype G] (g : G) (m : M) : Path (norm G (g • m - m)) 0 :=
  Path.stepChain (by
    unfold norm
    simp only [smul_sub]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun h => smul_smul h g m))

/-- For the sign action every norm is zero. -/
theorem norm_sign (m : Int) : norm (Units Int) m = 0 := by
  have h : (Finset.univ : Finset (Units Int)) = {1, -1} := by decide
  unfold norm
  rw [h, Finset.sum_pair (by decide), one_smul, Units.smul_def]
  show m + (-1 : Int) * m = 0
  ring

end Cocycles

/-! ## Hilbert's Theorem 90 -/

/-- Hilbert's Theorem 90 for a group of order 2: an element of norm 1 is a quotient of an
element and its conjugate. -/
theorem hilbert90 {L : Type u} [Field L] (σ : L →+* L) (hσ : ∀ x, σ (σ x) = x)
    (hne : ∃ c, σ c ≠ c) (x : L) (hx : x * σ x = 1) : ∃ y, y ≠ 0 ∧ x = y / σ y := by
  have h1 : ∃ c, c + x * σ c ≠ 0 := by
    by_contra h
    have h2 : ∀ c, c + x * σ c = 0 := fun c => by
      by_contra hc
      exact h ⟨c, hc⟩
    have h3 : x = -1 := by
      have h4 := h2 1
      rw [_root_.map_one, mul_one] at h4
      exact eq_neg_of_add_eq_zero_right h4
    obtain ⟨c, hc⟩ := hne
    refine hc ?_
    have h5 := h2 c
    rw [h3] at h5
    linear_combination -h5
  obtain ⟨c, hc⟩ := h1
  refine ⟨c + x * σ c, hc, ?_⟩
  have h2 : σ (c + x * σ c) ≠ 0 := by
    rwa [Ne, map_eq_zero]
  rw [eq_div_iff h2, map_add, map_mul, hσ]
  linear_combination c * hx

/-- For the identity, which isn't the generator of a group of order 2, it fails: -1 has the
norm 1 and is not such a quotient. -/
theorem hilbert90_fails :
    (-1 : Rat) * RingHom.id Rat (-1) = 1 ∧
      ¬ ∃ y : Rat, y ≠ 0 ∧ (-1 : Rat) = y / RingHom.id Rat y := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨y, hy, h⟩
  rw [RingHom.id_apply, div_self hy] at h
  norm_num at h

end GaloisCohomologyPaths
end Algebra
end Path
end ComputationalPaths
