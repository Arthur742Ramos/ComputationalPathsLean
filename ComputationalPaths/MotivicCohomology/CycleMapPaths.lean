/- 
# Motivic cohomology paths: cycle maps

This module records cycle-class map data from motivic complexes to target
cohomology theories, with explicit `Path.Step` rewrite infrastructure.
-/

import ComputationalPaths.MotivicCohomology.MotivicComplexPaths
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Data.ZMod.Basic

namespace ComputationalPaths
namespace MotivicCohomology

open Path

universe u v

/-- Path package for a cycle map out of a motivic complex. -/
structure CycleMapPathData
    {X : Type u}
    (C : MotivicComplexPathData X)
    (H : Int → Type v) where
  /-- Zero class in target cohomology. -/
  cohZero : (n : Int) → H n
  /-- Target differential. -/
  cohDifferential : (n : Int) → H n → H (n + 1)
  /-- Cycle class map in each degree. -/
  cycleClass : (n : Int) → C.term n → H n
  /-- Chain-map compatibility witness. -/
  cycleMapPath :
    ∀ (n : Int) (x : C.term n),
      Path (cycleClass (n + 1) (C.differential n x))
           (cohDifferential n (cycleClass n x))
  /-- Primitive rewrite witness for chain-map compatibility. -/
  cycleMapStep :
    ∀ (n : Int) (x : C.term n),
      Path.Step
        (Path.trans (cycleMapPath n x)
          (Path.refl (cohDifferential n (cycleClass n x))))
        (cycleMapPath n x)
  /-- Zero-cycle compatibility witness. -/
  zeroMapPath :
    ∀ n : Int, Path (cycleClass n (C.zero n)) (cohZero n)
  /-- Primitive rewrite witness for `zeroMapPath`. -/
  zeroMapStep :
    ∀ n : Int,
      Path.Step
        (Path.trans (Path.refl (cycleClass n (C.zero n))) (zeroMapPath n))
        (zeroMapPath n)

namespace CycleMapPathData

variable {X : Type u} {H : Int → Type v}
variable {C : MotivicComplexPathData X} (M : CycleMapPathData C H)

noncomputable def cycleMap_rweq (n : Int) (x : C.term n) :
    RwEq
      (Path.trans (M.cycleMapPath n x)
        (Path.refl (M.cohDifferential n (M.cycleClass n x))))
      (M.cycleMapPath n x) :=
  rweq_of_step (M.cycleMapStep n x)

noncomputable def zeroMap_rweq (n : Int) :
    RwEq
      (Path.trans (Path.refl (M.cycleClass n (C.zero n))) (M.zeroMapPath n))
      (M.zeroMapPath n) :=
  rweq_of_step (M.zeroMapStep n)

noncomputable def cycleMap_cancel_left_rweq (n : Int) (x : C.term n) :
    RwEq
      (Path.trans (Path.symm (M.cycleMapPath n x)) (M.cycleMapPath n x))
      (Path.refl (M.cohDifferential n (M.cycleClass n x))) :=
  rweq_cmpA_inv_left (M.cycleMapPath n x)

noncomputable def cycleMap_cancel_right_rweq (n : Int) (x : C.term n) :
    RwEq
      (Path.trans (M.cycleMapPath n x) (Path.symm (M.cycleMapPath n x)))
      (Path.refl (M.cycleClass (n + 1) (C.differential n x))) :=
  rweq_cmpA_inv_right (M.cycleMapPath n x)

/-- Constant cycle map package sending everything to chosen zero classes. -/
noncomputable def constant
    {X : Type u}
    (C : MotivicComplexPathData X)
    (H : Int → Type v)
    (hzero : ∀ n : Int, H n) :
    CycleMapPathData C H where
  cohZero := hzero
  cohDifferential := fun n _ => hzero (n + 1)
  cycleClass := fun n _ => hzero n
  cycleMapPath := fun n _ => Path.refl (hzero (n + 1))
  cycleMapStep := fun n _ => Path.Step.trans_refl_right (Path.refl (hzero (n + 1)))
  zeroMapPath := fun n => Path.refl (hzero n)
  zeroMapStep := fun n => Path.Step.trans_refl_left (Path.refl (hzero n))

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

/-- The complex of integers with the alternating differential. -/
noncomputable def alternatingComplex : MotivicComplexPathData PUnit where
  base := PUnit.unit
  term := fun _ => Int
  differential := fun n =>
    { toFun := fun x => alternating n x
      map_zero' := ite_self 0
      map_add' := fun x y => by
        show (if Even n then x + y else 0) = (if Even n then x else 0) + if Even n then y else 0
        by_cases h : Even n
        · rw [if_pos h, if_pos h, if_pos h]
        · rw [if_neg h, if_neg h, if_neg h, add_zero] }
  dSquaredPath := fun n x => Path.stepChain (by
    show (if Even (n + 1) then if Even n then x else 0 else 0) = 0
    by_cases h : Even n
    · rw [if_neg (Int.not_even_iff_odd.2 h.add_one)]
    · rw [if_neg h, ite_self])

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
      M.cycleClass = (fun n (x : Int) => n * x) ∧
        M.cohDifferential = fun n x => alternating n x := by
  rintro ⟨M, h1, h2⟩
  have h := fun n x => (M.cycleMapPath n x).toEq
  rw [h1, h2] at h
  have h3 := (multiples_iff fun n => n).1 h 0 (by decide)
  exact absurd h3 (by decide)

/-- Reduction modulo `m`, with the alternating differential on the residues. -/
noncomputable def reduction (m : Nat) : CycleMapPathData alternatingComplex (fun _ => ZMod m) where
  cohZero := fun _ => 0
  cohDifferential := fun n x => alternating n x
  cycleClass := fun _ (x : Int) => (x : ZMod m)
  cycleMapPath := fun n (x : Int) => Path.stepChain (by
    show ((if Even n then x else 0 : Int) : ZMod m) = if Even n then (x : ZMod m) else 0
    rw [apply_ite (Int.cast : Int → ZMod m), Int.cast_zero])
  cycleMapStep := fun _ _ => Path.Step.trans_refl_right _
  zeroMapPath := fun _ => Path.stepChain Int.cast_zero
  zeroMapStep := fun _ => Path.Step.trans_refl_left _

/-- The class of an integer is zero exactly if it is a multiple of `m`. -/
theorem reduction_eq_zero_iff (m : Nat) (n x : Int) :
    (reduction m).cycleClass n x = (0 : ZMod m) ↔ (m : Int) ∣ x :=
  ZMod.intCast_zmod_eq_zero_iff_dvd x m

end MotivicCohomology
end ComputationalPaths
