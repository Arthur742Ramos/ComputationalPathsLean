/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.AlgebraicGeometry.Motivic.MotivicComplexPaths
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Data.ZMod.Basic

/-!
# Cycle maps

This module records the form that a cycle class map has: a map of complexes from a motivic
complex to a complex of abelian groups. In each degree it is a homomorphism, the target
differential is a homomorphism with square zero, and the map commutes with the
differentials. The laws are given by `Path`s with `Path.Step` normalizations. That the
target computes the cohomology of a space, and that the map comes from cycles, isn't part
of the data.

## Key Results

- `CycleMapPathData.cyclePath`: a map of complexes sends a cycle to a cycle
- `reduction`: reduction of the integers modulo `m`
- `degree_not_chain_map`: multiplication by the degree doesn't commute with the differential
- `square_not_cycleClass`: the squares commute with the differential and keep zero, but they
  aren't additive
-/

namespace ComputationalPaths
namespace MotivicCohomology

open Path

universe u v

/-- A map of complexes from a motivic complex to a complex `H` of abelian groups. -/
structure CycleMapPathData
    {X : Type u}
    (C : MotivicComplexPathData X)
    (H : Int → Type v) [∀ n, AddCommGroup (H n)] where
  /-- Target differential. -/
  cohDifferential : (n : Int) → H n →+ H (n + 1)
  /-- The target is a complex. -/
  cohDSquaredPath :
    ∀ (n : Int) (y : H n), Path (cohDifferential (n + 1) (cohDifferential n y)) 0
  /-- Cycle class map in each degree. -/
  cycleClass : (n : Int) → C.term n →+ H n
  /-- Chain-map compatibility witness. -/
  cycleMapPath :
    ∀ (n : Int) (x : C.term n),
      Path (cycleClass (n + 1) (C.differential n x))
           (cohDifferential n (cycleClass n x))

namespace CycleMapPathData

variable {X : Type u} {H : Int → Type v} [∀ n, AddCommGroup (H n)]
variable {C : MotivicComplexPathData X} (M : CycleMapPathData C H)

/-- Zero class in the target. -/
def cohZero (_ : CycleMapPathData C H) (n : Int) : H n := 0

/-- Primitive rewrite witness for chain-map compatibility. -/
noncomputable def cycleMapStep (n : Int) (x : C.term n) :
    Path.Step
      (Path.trans (M.cycleMapPath n x)
        (Path.refl (M.cohDifferential n (M.cycleClass n x))))
      (M.cycleMapPath n x) :=
  Path.Step.trans_refl_right _

/-- The class of zero is zero. -/
noncomputable def zeroMapPath (n : Int) : Path (M.cycleClass n (C.zero n)) (M.cohZero n) :=
  Path.stepChain (map_zero (M.cycleClass n))

/-- Primitive rewrite witness for `zeroMapPath`. -/
noncomputable def zeroMapStep (n : Int) :
    Path.Step
      (Path.trans (Path.refl (M.cycleClass n (C.zero n))) (M.zeroMapPath n))
      (M.zeroMapPath n) :=
  Path.Step.trans_refl_left _

/-- The class of a sum is the sum of the classes. -/
noncomputable def cycleClassAddPath (n : Int) (x y : C.term n) :
    Path (M.cycleClass n (C.add n x y)) (M.cycleClass n x + M.cycleClass n y) :=
  Path.stepChain (map_add (M.cycleClass n) x y)

/-- The path `cycleMapPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def cycleMap_rweq (n : Int) (x : C.term n) :
    RwEq
      (Path.trans (M.cycleMapPath n x)
        (Path.refl (M.cohDifferential n (M.cycleClass n x))))
      (M.cycleMapPath n x) :=
  rweq_of_step (M.cycleMapStep n x)

/-- The reflexive path, composed with `zeroMapPath`, reduces to `zeroMapPath`. -/
noncomputable def zeroMap_rweq (n : Int) :
    RwEq
      (Path.trans (Path.refl (M.cycleClass n (C.zero n))) (M.zeroMapPath n))
      (M.zeroMapPath n) :=
  rweq_of_step (M.zeroMapStep n)

/-- The inverse of `cycleMapPath`, composed with it, is trivial. -/
noncomputable def cycleMap_cancel_left_rweq (n : Int) (x : C.term n) :
    RwEq
      (Path.trans (Path.symm (M.cycleMapPath n x)) (M.cycleMapPath n x))
      (Path.refl (M.cohDifferential n (M.cycleClass n x))) :=
  rweq_cmpA_inv_left (M.cycleMapPath n x)

/-- The path `cycleMapPath`, composed with its inverse, is trivial. -/
noncomputable def cycleMap_cancel_right_rweq (n : Int) (x : C.term n) :
    RwEq
      (Path.trans (M.cycleMapPath n x) (Path.symm (M.cycleMapPath n x)))
      (Path.refl (M.cycleClass (n + 1) (C.differential n x))) :=
  rweq_cmpA_inv_right (M.cycleMapPath n x)

/-- The zero map to the complex `H` with zero differential. -/
noncomputable def constant
    {X : Type u}
    (C : MotivicComplexPathData X)
    (H : Int → Type v) [∀ n, AddCommGroup (H n)] :
    CycleMapPathData C H where
  cohDifferential := fun _ => 0
  cohDSquaredPath := fun _ _ => Path.refl _
  cycleClass := fun _ => 0
  cycleMapPath := fun _ _ => Path.refl _

/-- A map of complexes sends a cycle to a cycle. -/
noncomputable def cyclePath (n : Int) {x : C.term n}
    (h : Path (C.differential n x) (C.zero (n + 1))) :
    Path (M.cohDifferential n (M.cycleClass n x)) (M.cohZero (n + 1)) :=
  Path.trans (Path.symm (M.cycleMapPath n x))
    (Path.trans (Path.congrArg (M.cycleClass (n + 1)) h) (M.zeroMapPath (n + 1)))

end CycleMapPathData

/-! ## Multiples and residues

The complex has the integers in every degree. The differential is the identity in even
degrees and zero in odd degrees. -/

/-- The differential on a type with zero. -/
def alternating {A : Type v} [Zero A] (n : Int) (x : A) : A := if Even n then x else 0

/-- The differential is additive. -/
def alternatingHom (A : Type v) [AddCommGroup A] (n : Int) : A →+ A where
  toFun := alternating n
  map_zero' := ite_self 0
  map_add' := fun x y => by
    show (if Even n then x + y else 0) = (if Even n then x else 0) + if Even n then y else 0
    by_cases h : Even n
    · rw [if_pos h, if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, if_neg h, add_zero]

/-- The differential has square zero. -/
theorem alternating_alternating {A : Type v} [Zero A] (n : Int) (x : A) :
    alternating (n + 1) (alternating n x) = 0 := by
  show (if Even (n + 1) then if Even n then x else 0 else 0) = 0
  by_cases h : Even n
  · rw [if_neg (Int.not_even_iff_odd.2 h.add_one)]
  · rw [if_neg h, ite_self]

/-- The complex of integers with the alternating differential. -/
noncomputable def alternatingComplex : MotivicComplexPathData PUnit where
  base := PUnit.unit
  term := fun _ => Int
  differential := alternatingHom Int
  dSquaredPath := fun n x => Path.stepChain (alternating_alternating n x)

/-- Multiplication by the integer `k n` in degree `n` commutes with the differential exactly if
`k (n + 1) = k n` for all even `n`. -/
theorem multiples_iff (k : Int → Int) :
    (∀ (n : Int) (x : Int), k (n + 1) * alternating n x = alternating n (k n * x)) ↔
      ∀ n, Even n → k (n + 1) = k n := by
  constructor
  · intro h n hn
    have h1 := h n 1
    rwa [alternating, alternating, if_pos hn, if_pos hn, mul_one, mul_one] at h1
  · intro h n x
    by_cases hn : Even n
    · rw [alternating, alternating, if_pos hn, if_pos hn, h n hn]
    · rw [alternating, alternating, if_neg hn, if_neg hn, mul_zero]

/-- Multiplication by the degree isn't a map of complexes. -/
theorem degree_not_chain_map :
    ¬ ∃ M : CycleMapPathData alternatingComplex (fun _ => Int),
      (∀ (n x : Int), M.cycleClass n x = n * x) ∧
        ∀ (n x : Int), M.cohDifferential n x = alternating n x := by
  rintro ⟨M, h1, h2⟩
  have h : ∀ (n x : Int), (n + 1) * alternating n x = alternating n (n * x) := fun n x => by
    have h3 := (M.cycleMapPath n x).toEq
    rw [h2, h1] at h3
    exact (h1 (n + 1) (alternating n x)).symm.trans h3
  exact absurd ((multiples_iff fun n => n).1 h 0 (by decide)) (by decide)

/-- The squares commute with the differential and keep zero, but they are no cycle class map,
because they aren't additive. -/
theorem square_not_cycleClass :
    (∀ n x : Int, (alternating n x) ^ 2 = alternating n (x ^ 2)) ∧
      ¬ ∃ M : CycleMapPathData alternatingComplex (fun _ => Int),
        ∀ (n x : Int), M.cycleClass n x = x ^ 2 := by
  constructor
  · intro n x
    by_cases h : Even n
    · rw [alternating, alternating, if_pos h, if_pos h]
    · rw [alternating, alternating, if_neg h, if_neg h]
      rfl
  · rintro ⟨M, h⟩
    have h1 : M.cycleClass 0 (2 : Int) = M.cycleClass 0 (1 : Int) + M.cycleClass 0 (1 : Int) :=
      map_add (M.cycleClass 0) (1 : Int) (1 : Int)
    rw [h, h] at h1
    exact absurd h1 (by decide)

/-- Reduction modulo `m`, with the alternating differential on the residues. -/
noncomputable def reduction (m : Nat) : CycleMapPathData alternatingComplex (fun _ => ZMod m) where
  cohDifferential := alternatingHom (ZMod m)
  cohDSquaredPath := fun n x => Path.stepChain (alternating_alternating n x)
  cycleClass := fun _ => (Int.castRingHom (ZMod m)).toAddMonoidHom
  cycleMapPath := fun n (x : Int) => Path.stepChain (by
    show ((if Even n then x else 0 : Int) : ZMod m) = if Even n then (x : ZMod m) else 0
    rw [apply_ite (Int.cast : Int → ZMod m), Int.cast_zero])

/-- The class of an integer is zero exactly if it is a multiple of `m`. -/
theorem reduction_eq_zero_iff (m : Nat) (n x : Int) :
    (reduction m).cycleClass n x = (0 : ZMod m) ↔ (m : Int) ∣ x :=
  ZMod.intCast_zmod_eq_zero_iff_dvd x m

end MotivicCohomology
end ComputationalPaths
