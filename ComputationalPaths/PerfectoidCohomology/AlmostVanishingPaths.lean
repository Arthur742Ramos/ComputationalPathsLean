/- 
# Perfectoid cohomology paths: almost vanishing

This module packages almost-vanishing behavior in perfectoid cohomology with
explicit `Path.Step` rewrite witnesses.
-/

import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.ZMod.Basic

namespace ComputationalPaths
namespace PerfectoidCohomology

open Path

universe u v

/-- Path package for almost-vanishing classes in perfectoid cohomology. -/
structure AlmostVanishingPathData (R : Type u) (H : Int → Type v) where
  /-- Zero class in each degree. -/
  zero : (n : Int) → H n
  /-- Scalar action by almost-ideal elements. -/
  scalar : R → (n : Int) → H n → H n
  /-- Cohomological differential. -/
  differential : (n : Int) → H n → H (n + 1)
  /-- Chosen ideal controlling almost vanishing. -/
  ideal : R → Prop
  /-- Almost-vanishing witness after scalar action and differential. -/
  almostVanishingPath :
    ∀ (n : Int) (ε : R) (x : H n),
      ideal ε → Path (differential n (scalar ε n x)) (zero (n + 1))
  /-- Primitive rewrite witness for `almostVanishingPath`. -/
  almostVanishingStep :
    ∀ (n : Int) (ε : R) (x : H n) (hε : ideal ε),
      Path.Step
        (Path.trans (almostVanishingPath n ε x hε) (Path.refl (zero (n + 1))))
        (almostVanishingPath n ε x hε)
  /-- Scalar action preserves the zero class. -/
  scalarZeroPath :
    ∀ (n : Int) (ε : R), ideal ε → Path (scalar ε n (zero n)) (zero n)
  /-- Primitive rewrite witness for `scalarZeroPath`. -/
  scalarZeroStep :
    ∀ (n : Int) (ε : R) (hε : ideal ε),
      Path.Step
        (Path.trans (Path.refl (scalar ε n (zero n))) (scalarZeroPath n ε hε))
        (scalarZeroPath n ε hε)

namespace AlmostVanishingPathData

variable {R : Type u} {H : Int → Type v}
variable (A : AlmostVanishingPathData R H)

noncomputable def almostVanishing_rweq
    (n : Int) (ε : R) (x : H n) (hε : A.ideal ε) :
    RwEq
      (Path.trans (A.almostVanishingPath n ε x hε) (Path.refl (A.zero (n + 1))))
      (A.almostVanishingPath n ε x hε) :=
  rweq_of_step (A.almostVanishingStep n ε x hε)

noncomputable def scalarZero_rweq
    (n : Int) (ε : R) (hε : A.ideal ε) :
    RwEq
      (Path.trans (Path.refl (A.scalar ε n (A.zero n))) (A.scalarZeroPath n ε hε))
      (A.scalarZeroPath n ε hε) :=
  rweq_of_step (A.scalarZeroStep n ε hε)

noncomputable def almostVanishing_cancel_left_rweq
    (n : Int) (ε : R) (x : H n) (hε : A.ideal ε) :
    RwEq
      (Path.trans
        (Path.symm (A.almostVanishingPath n ε x hε))
        (A.almostVanishingPath n ε x hε))
      (Path.refl (A.zero (n + 1))) :=
  rweq_cmpA_inv_left (A.almostVanishingPath n ε x hε)

/-- Canonical trivial almost-vanishing package on `PUnit`. -/
noncomputable def trivial (R : Type u) : AlmostVanishingPathData R (fun _ => PUnit) where
  zero := fun _ => PUnit.unit
  scalar := fun _ _ _ => PUnit.unit
  differential := fun _ _ => PUnit.unit
  ideal := fun _ => True
  almostVanishingPath := fun _ _ _ _ => Path.refl PUnit.unit
  almostVanishingStep := fun _ _ _ _ => Path.Step.trans_refl_right (Path.refl PUnit.unit)
  scalarZeroPath := fun _ _ _ => Path.refl PUnit.unit
  scalarZeroStep := fun _ _ _ => Path.Step.trans_refl_left (Path.refl PUnit.unit)

/-- An element that acts as the identity on a class isn't in the ideal, unless the differential of
the class is zero. -/
theorem not_ideal_of_fixed {n : Int} {ε : R} {x : H n} (h : A.scalar ε n x = x)
    (hx : A.differential n x ≠ A.zero (n + 1)) : ¬ A.ideal ε := fun hε =>
  hx (by rw [← h, (A.almostVanishingPath n ε x hε).toEq])

end AlmostVanishingPathData

/-! ## Residues modulo 4

In all degrees the group is the integers modulo 4, and the differential multiplies by 2. The
even integers kill the differentials, although these aren't zero. In almost mathematics the ideal
is equal to its square, which the ideal of the even integers isn't. -/

/-- The residues modulo 4 with the ideal of the even integers. -/
noncomputable def residues : AlmostVanishingPathData Int (fun _ => ZMod 4) where
  zero := fun _ => 0
  scalar := fun ε _ x => ε * x
  differential := fun _ x => 2 * x
  ideal := fun ε => Even ε
  almostVanishingPath := fun _ ε x hε => Path.stepChain (by
    obtain ⟨k, rfl⟩ := hε
    have h : ∀ k x : ZMod 4, 2 * ((k + k) * x) = 0 := by decide
    rw [Int.cast_add]
    exact h _ x)
  almostVanishingStep := fun _ _ _ _ => Path.Step.trans_refl_right _
  scalarZeroPath := fun _ ε _ => Path.stepChain (mul_zero (ε : ZMod 4))
  scalarZeroStep := fun _ _ _ => Path.Step.trans_refl_left _

/-- The differential isn't zero, and its square is. -/
theorem residues_differential (n : Int) :
    residues.differential n (1 : ZMod 4) ≠ (0 : ZMod 4) ∧
      ∀ x : ZMod 4, residues.differential (n + 1) (residues.differential n x) = (0 : ZMod 4) := by
  refine ⟨?_, ?_⟩
  · show (2 * 1 : ZMod 4) ≠ 0
    decide
  · show ∀ x : ZMod 4, 2 * (2 * x) = 0
    decide

/-- The ideal can't be larger: an odd integer doesn't kill the differential of 1. -/
theorem residues_ideal_iff (ε : Int) :
    (∀ (n : Int) (x : ZMod 4), residues.differential n (residues.scalar ε n x) = (0 : ZMod 4)) ↔
      Even ε := by
  constructor
  · intro h
    have h1 : (2 * ((ε : ZMod 4) * 1)) = 0 := h 0 1
    rw [mul_one] at h1
    have h2 : ((2 * ε : Int) : ZMod 4) = 0 := by
      rw [Int.cast_mul]
      exact h1
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 h2
    rw [Int.even_iff]
    omega
  · intro h n x
    exact (residues.almostVanishingPath n ε x h).toEq

end PerfectoidCohomology
end ComputationalPaths
