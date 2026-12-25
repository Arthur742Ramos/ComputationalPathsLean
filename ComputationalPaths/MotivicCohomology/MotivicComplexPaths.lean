/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Motivic complexes

This module records the kind of object that a motivic complex is: a complex of abelian groups,
indexed cohomologically by the integers, with homomorphisms as differentials and with its
cohomology. The laws are given by `Path`s with primitive `Path.Step` normalizations. That a complex
comes from algebraic cycles isn't part of the data. The base type `X` and its point only name the
space that the complex belongs to; no law uses them.

The example is the complex of weight zero of a point. In homological degree `m ≥ 0` it is the
group of integers, and its differential is the alternating sum of the `m + 1` faces of a
simplex, each of which is the identity. The complex is indexed cohomologically, so these are the
degrees `n = -m ≤ 0`. In positive degrees it is the zero group.

## Key Results

- `MotivicComplexPathData.cohomology`: cocycles modulo coboundaries
- `multiplication`: the integers in the degrees `n ≤ 0`; the differential multiplies by `c n`
- `faceSum_eq`: the alternating sum of `k` ones is 0 or 1
- `pointComplex`: the complex of a point
- `pointComplex_exact`: its cohomology is zero in all degrees except 0
- `pointComplex_zero` and `pointCohomologyZero`: in degree 0 it is the group of integers
- `identity_not_complex`: the identity in all degrees is no differential

## References

- Mazza, Voevodsky and Weibel, "Lecture Notes on Motivic Cohomology", Lectures 3 and 4
-/

namespace ComputationalPaths
namespace MotivicCohomology

open Path

universe u

/-- A complex of abelian groups `C^n` with differentials `C^n → C^{n+1}`, for a space `X` with a
base point. -/
structure MotivicComplexPathData (X : Type u) where
  /-- Chosen base point of the space that the complex is for. No law uses it. -/
  base : X
  /-- Terms of the complex indexed cohomologically. -/
  term : Int → Type u
  [group : ∀ n, AddCommGroup (term n)]
  /-- Differential `d_n : C^n → C^{n+1}`. -/
  differential : (n : Int) → term n →+ term (n + 1)
  /-- Chain condition witness `d ∘ d = 0`. -/
  dSquaredPath :
    ∀ (n : Int) (x : term n),
      Path (differential (n + 1) (differential n x)) 0

attribute [instance] MotivicComplexPathData.group

namespace MotivicComplexPathData

variable {X : Type u} (C : MotivicComplexPathData X)

/-- Zero in each degree. -/
def zero (n : Int) : C.term n := 0

/-- Addition in each degree. -/
def add (n : Int) (x y : C.term n) : C.term n := x + y

/-- Right-unit normalization for addition. -/
noncomputable def addZeroPath (n : Int) (x : C.term n) : Path (C.add n x (C.zero n)) x :=
  Path.stepChain (add_zero x)

/-- Primitive rewrite witness for `addZeroPath`. -/
noncomputable def addZeroStep (n : Int) (x : C.term n) :
    Path.Step (Path.trans (C.addZeroPath n x) (Path.refl x)) (C.addZeroPath n x) :=
  Path.Step.trans_refl_right _

/-- Primitive rewrite witness for `dSquaredPath`. -/
noncomputable def dSquaredStep (n : Int) (x : C.term n) :
    Path.Step
      (Path.trans (C.dSquaredPath n x) (Path.refl (C.zero (n + 1 + 1))))
      (C.dSquaredPath n x) :=
  Path.Step.trans_refl_right _

/-- The cohomology in degree `n + 1`: the kernel of the differential that starts there, modulo the
image of the one that ends there. -/
abbrev cohomology (n : Int) : Type u :=
  (C.differential (n + 1)).ker ⧸
    (C.differential n).range.addSubgroupOf (C.differential (n + 1)).ker

/-- The cohomology in degree `n + 1` is zero exactly if every cocycle is a coboundary. -/
theorem cohomology_subsingleton_iff (n : Int) :
    Subsingleton (C.cohomology n) ↔
      ∀ x, C.differential (n + 1) x = 0 → ∃ y, C.differential n y = x := by
  constructor
  · intro h x hx
    have h1 := (QuotientAddGroup.eq_zero_iff (⟨x, hx⟩ : (C.differential (n + 1)).ker)).1
      (h.elim _ _)
    exact AddMonoidHom.mem_range.1 (AddSubgroup.mem_addSubgroupOf.1 h1)
  · intro h
    have h1 : ∀ c : C.cohomology n, c = 0 := fun c => by
      obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective c
      exact (QuotientAddGroup.eq_zero_iff _).2
        (AddSubgroup.mem_addSubgroupOf.2 (AddMonoidHom.mem_range.2 (h x hx)))
    exact ⟨fun a b => (h1 a).trans (h1 b).symm⟩

/-- The path `addZeroPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def addZero_rweq (n : Int) (x : C.term n) :
    RwEq
      (Path.trans (C.addZeroPath n x) (Path.refl x))
      (C.addZeroPath n x) :=
  rweq_of_step (C.addZeroStep n x)

/-- The path `dSquaredPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def dSquared_rweq (n : Int) (x : C.term n) :
    RwEq
      (Path.trans (C.dSquaredPath n x) (Path.refl (C.zero (n + 1 + 1))))
      (C.dSquaredPath n x) :=
  rweq_of_step (C.dSquaredStep n x)

/-- The inverse of `dSquaredPath`, composed with it, is trivial. -/
noncomputable def dSquared_cancel_left_rweq (n : Int) (x : C.term n) :
    RwEq
      (Path.trans (Path.symm (C.dSquaredPath n x)) (C.dSquaredPath n x))
      (Path.refl (C.zero (n + 1 + 1))) :=
  rweq_cmpA_inv_left (C.dSquaredPath n x)

/-- The path `dSquaredPath`, composed with its inverse, is trivial. -/
noncomputable def dSquared_cancel_right_rweq (n : Int) (x : C.term n) :
    RwEq
      (Path.trans (C.dSquaredPath n x) (Path.symm (C.dSquaredPath n x)))
      (Path.refl (C.differential (n + 1) (C.differential n x))) :=
  rweq_cmpA_inv_right (C.dSquaredPath n x)

/-- The complex with the zero group in all degrees. -/
noncomputable def trivial (X : Type u) (x0 : X) : MotivicComplexPathData X where
  base := x0
  term := fun _ => PUnit
  differential := fun _ => 0
  dSquaredPath := fun _ _ => Path.refl _

end MotivicComplexPathData

/-! ## The complex of a point -/

/-- The integers in the degrees `n ≤ 0` and the zero group in positive degrees. -/
def truncated (n : Int) : AddSubgroup Int where
  carrier := {x | 0 < n → x = 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun {x y} hx hy h => by rw [hx h, hy h, add_zero]
  neg_mem' := fun {x} hx h => by rw [hx h, neg_zero]

/-- The integers in the degrees `n ≤ 0` and the zero group in positive degrees. The differential
multiplies by `c n`, which has to be zero from degree 0 on. -/
noncomputable def multiplication (c : Int → Int) (hc : ∀ n, c (n + 1) * c n = 0)
    (h0 : ∀ n, 0 ≤ n → c n = 0) : MotivicComplexPathData PUnit where
  base := PUnit.unit
  term := fun n => truncated n
  differential := fun n =>
    { toFun := fun x => ⟨c n * x.1, fun h => by rw [h0 n (by omega), zero_mul]⟩
      map_zero' := Subtype.ext (mul_zero _)
      map_add' := fun x y => Subtype.ext (mul_add _ x.1 y.1) }
  dSquaredPath := fun n x => Path.stepChain (Subtype.ext (by
    show c (n + 1) * (c n * x.1) = 0
    rw [← mul_assoc, hc, zero_mul]))

/-- The alternating sum `1 - 1 + 1 - …` with `k` terms. -/
def faceSum : Nat → Int
  | 0 => 0
  | k + 1 => 1 - faceSum k

theorem faceSum_eq (k : Nat) : faceSum k = if Even k then 0 else 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [faceSum, ih]
    simp only [Nat.even_add_one]
    by_cases h : Even k <;> simp [h]

/-- The coefficient of the differential from degree `n` to degree `n + 1`: the sum over the faces
of a simplex of dimension `-n`, and zero from degree 0 on. -/
def pointCoefficient (n : Int) : Int := if n < 0 then faceSum ((-n).toNat + 1) else 0

theorem pointCoefficient_of_neg {n : Int} (h : n < 0) :
    pointCoefficient n = if Even n then 1 else 0 := by
  rw [pointCoefficient, if_pos h, faceSum_eq]
  have h1 : Even (-n).toNat ↔ Even n := by
    rw [Nat.even_iff, Int.even_iff]
    omega
  simp only [Nat.even_add_one, h1]
  by_cases h2 : Even n <;> simp [h2]

theorem pointCoefficient_mul (n : Int) : pointCoefficient (n + 1) * pointCoefficient n = 0 := by
  by_cases h : n + 1 < 0
  · rw [pointCoefficient_of_neg h, pointCoefficient_of_neg (by omega)]
    by_cases h1 : Even n
    · rw [if_neg (Int.not_even_iff_odd.2 h1.add_one), zero_mul]
    · rw [if_neg h1, mul_zero]
  · rw [pointCoefficient, if_neg h, zero_mul]

theorem pointCoefficient_of_nonneg {n : Int} (h : 0 ≤ n) : pointCoefficient n = 0 := by
  rw [pointCoefficient, if_neg (by omega)]

/-- The complex of weight zero of a point. -/
noncomputable def pointComplex : MotivicComplexPathData PUnit :=
  multiplication pointCoefficient pointCoefficient_mul fun _ => pointCoefficient_of_nonneg

/-- In all degrees except 0 the complex is exact: every cocycle is a coboundary. -/
theorem pointComplex_exact {n : Int} (h : n + 1 ≠ 0) (x : pointComplex.term (n + 1))
    (hx : pointComplex.differential (n + 1) x = pointComplex.zero (n + 1 + 1)) :
    ∃ y : pointComplex.term n, pointComplex.differential n y = x := by
  obtain ⟨x, hx0⟩ := x
  by_cases hpos : 0 < n + 1
  · refine ⟨pointComplex.zero n, Subtype.ext ?_⟩
    show pointCoefficient n * 0 = x
    rw [mul_zero, hx0 hpos]
  have hneg : n + 1 < 0 := by omega
  have hx' : pointCoefficient (n + 1) * x = 0 := _root_.congrArg Subtype.val hx
  rw [pointCoefficient_of_neg hneg] at hx'
  by_cases h1 : Even n
  · refine ⟨⟨x, fun h2 => by omega⟩, Subtype.ext ?_⟩
    show pointCoefficient n * x = x
    rw [pointCoefficient_of_neg (by omega), if_pos h1, one_mul]
  · rw [if_pos (Int.not_even_iff_odd.1 h1).add_one, one_mul] at hx'
    refine ⟨pointComplex.zero n, Subtype.ext ?_⟩
    show pointCoefficient n * 0 = x
    rw [hx', mul_zero]

/-- In degree 0 every element is a cocycle, and only 0 is a coboundary. -/
theorem pointComplex_zero :
    (∀ x : pointComplex.term 0, pointComplex.differential 0 x = pointComplex.zero (0 + 1)) ∧
      ∀ x : pointComplex.term (-1 + 1),
        (∃ y : pointComplex.term (-1), pointComplex.differential (-1) y = x) ↔
          x = pointComplex.zero (-1 + 1) := by
  have h0 : pointCoefficient 0 = 0 := pointCoefficient_of_nonneg (by decide)
  have h1 : pointCoefficient (-1) = 0 := by decide
  refine ⟨fun x => Subtype.ext ?_, fun x => ⟨?_, fun h => ⟨pointComplex.zero (-1), ?_⟩⟩⟩
  · show pointCoefficient 0 * x.1 = 0
    rw [h0, zero_mul]
  · rintro ⟨y, rfl⟩
    refine Subtype.ext ?_
    show pointCoefficient (-1) * y.1 = 0
    rw [h1, zero_mul]
  · rw [h]
    refine Subtype.ext ?_
    show pointCoefficient (-1) * 0 = 0
    rw [mul_zero]

/-- The elements of degree 0 are the integers. -/
def pointDegreeZero : pointComplex.term 0 ≃ Int where
  toFun := fun x => x.1
  invFun := fun k => ⟨k, fun h => absurd h (by decide)⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The cohomology in the degrees other than 0 is zero. -/
theorem pointCohomology_subsingleton {n : Int} (h : n + 1 ≠ 0) :
    Subsingleton (pointComplex.cohomology n) :=
  (pointComplex.cohomology_subsingleton_iff n).2 fun x hx => pointComplex_exact h x hx

/-- The cohomology in degree 0 is the group of integers. -/
noncomputable def pointCohomologyZero : pointComplex.cohomology (-1) ≃+ Int := by
  have h : (pointComplex.differential (-1)).range.addSubgroupOf
      (pointComplex.differential (-1 + 1)).ker = ⊥ := by
    refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_
    exact Subtype.ext ((pointComplex_zero.2 x.1).1
      (AddMonoidHom.mem_range.1 (AddSubgroup.mem_addSubgroupOf.1 hx)))
  exact ((QuotientAddGroup.quotientAddEquivOfEq h).trans QuotientAddGroup.quotientBot).trans
    { toFun := fun x => x.1.1
      invFun := fun k => ⟨⟨k, fun h => absurd h (by decide)⟩, pointComplex_zero.1 _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }

/-- The addition in degree 0 is the addition of integers. -/
noncomputable def pointDegreeZeroAddPath (x y : pointComplex.term 0) :
    Path (pointDegreeZero (pointComplex.add 0 x y)) (pointDegreeZero x + pointDegreeZero y) :=
  Path.refl _

/-- The integers with the identity as differential in all degrees aren't a complex. -/
theorem identity_not_complex : ¬ ∃ C : MotivicComplexPathData PUnit, ∃ e : ∀ n, Int → C.term n,
    (∀ n, Function.Injective (e n)) ∧ (∀ n, e n 0 = C.zero n) ∧
      ∀ n x, C.differential n (e n x) = e (n + 1) x := by
  rintro ⟨C, e, he, h0, hd⟩
  have h := (C.dSquaredPath 0 (e 0 1)).toEq
  rw [hd, hd] at h
  exact absurd (he _ (h.trans (h0 _).symm)) (by decide)

end MotivicCohomology
end ComputationalPaths
