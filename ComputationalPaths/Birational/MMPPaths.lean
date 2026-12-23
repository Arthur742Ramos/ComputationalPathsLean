import ComputationalPaths.Birational.FlipsFlopsPaths

/-!
# Birational paths: path-preserving MMP

`MMPPathData` records three maps of a type, named after the elementary moves of the minimal model
program (flips, flops, divisorial contractions), and a function that is constant along all of them.
The three maps have the same law. The record says nothing about canonical divisors, nefness or
termination, and no minimal model program is proved.

The example `wallProgram` shows what the record leaves out. Its objects are a toric wall and a
number of exceptional divisors, and the moves act on the numbers alone. Here a number `defect`
counts the steps that are left. Flips and contractions lower it unless they do nothing
(`defect_lt_or_eq`). So a run without flops has at most `defect` moves that change something
(`changes_le_defect`). The run itself can go on: once nothing is left, a flip or a contraction can
be applied any number of times and does nothing. A flop keeps the defect (`defect_flop`), and runs
with flops can change the wall any number of times.

## References

- Kollár and Mori, "Birational Geometry of Algebraic Varieties", Section 2.2
-/

namespace ComputationalPaths
namespace Birational
namespace MMPPaths

open Path

universe u

/-- Flip and flop data with a third map `contract`, along which `canonical` is constant too. -/
structure MMPPathData (X : Type u) where
  birational : FlipsFlopsPaths.FlipFlopPathData X
  contract : X → X
  contractPath : ∀ x : X,
    Path (birational.canonical (contract x)) (birational.canonical x)

/-- Names for the elementary moves of the minimal model program. -/
inductive Move
  | flip
  | flop
  | contract
deriving Repr, DecidableEq

namespace MMPPathData

variable {X : Type u} (M : MMPPathData X)

/-- Apply one elementary MMP move to a birational model. -/
noncomputable def applyMove (m : Move) (x : X) : X :=
  match m with
  | Move.flip => M.birational.flip x
  | Move.flop => M.birational.flop x
  | Move.contract => M.contract x

/-- Canonical path associated to a single MMP move. -/
noncomputable def moveCanonicalPath (m : Move) (x : X) :
    Path (M.birational.canonical (M.applyMove m x)) (M.birational.canonical x) := by
  cases m with
  | flip =>
      simpa [applyMove] using (M.birational.flipPath x)
  | flop =>
      simpa [applyMove] using (M.birational.flopPath x)
  | contract =>
      simpa [applyMove] using (M.contractPath x)

/-- Canonical path associated to two consecutive MMP moves. -/
noncomputable def twoStepCanonicalPath (m₁ m₂ : Move) (x : X) :
    Path
      (M.birational.canonical (M.applyMove m₁ (M.applyMove m₂ x)))
      (M.birational.canonical x) :=
  Path.trans
    (M.moveCanonicalPath m₁ (M.applyMove m₂ x))
    (M.moveCanonicalPath m₂ x)

/-- Primitive right-unit normalization for two-step MMP canonical paths. -/
noncomputable def twoStepNormalize (m₁ m₂ : Move) (x : X) :
    RwEq
      (Path.trans (M.twoStepCanonicalPath m₁ m₂ x) (Path.refl (M.birational.canonical x)))
      (M.twoStepCanonicalPath m₁ m₂ x) :=
  rweq_of_step (Path.Step.trans_refl_right _)

/-- Any elementary MMP move canonical path cancels with its inverse on the left. -/
noncomputable def moveCancelLeft (m : Move) (x : X) :
    RwEq
      (Path.trans (Path.symm (M.moveCanonicalPath m x)) (M.moveCanonicalPath m x))
      (Path.refl (M.birational.canonical x)) :=
  rweq_cmpA_inv_left (M.moveCanonicalPath m x)

/-- Path for the standard `flip` then `flop` segment of an MMP run. -/
noncomputable def flipThenFlopPath (x : X) :
    Path (M.birational.canonical (M.birational.flip (M.birational.flop x)))
      (M.birational.canonical x) :=
  M.twoStepCanonicalPath Move.flip Move.flop x

/-- Primitive right-unit normalization for `flip` then `flop` paths. -/
noncomputable def flipThenFlopNormalize (x : X) :
    RwEq
      (Path.trans (M.flipThenFlopPath x) (Path.refl (M.birational.canonical x)))
      (M.flipThenFlopPath x) :=
  rweq_of_step (Path.Step.trans_refl_right _)

end MMPPathData

/-! ## Walls with exceptional divisors -/

open FlipsFlopsPaths in
/-- The moves on a toric wall together with a number of exceptional divisors: flips and flops act
on the wall, and a contraction removes one divisor if there is one. -/
noncomputable def wallProgram : MMPPathData (ToricWall × Nat) where
  birational :=
    { flip := fun x => (x.1.flip, x.2)
      flop := fun x => (x.1.flop, x.2)
      canonical := fun x => (x.1.base, 0)
      center := fun x => (x.1.base, 0)
      flipPath := fun x => Path.congrArg (fun w => (w, 0)) (toricFlipFlop.flipPath x.1)
      flopPath := fun x => Path.congrArg (fun w => (w, 0)) (toricFlipFlop.flopPath x.1) }
  contract := fun x => (x.1, x.2 - 1)
  contractPath := fun _ => Path.refl _

open FlipsFlopsPaths in
/-- The number of steps that are left: one for each exceptional divisor, and one if the canonical
divisor is negative on the curve of the wall. -/
def defect (x : ToricWall × Nat) : Nat := x.2 + if x.1.canonicalNumber < 0 then 1 else 0

open FlipsFlopsPaths in
/-- A flip or a contraction lowers the defect or does nothing. -/
theorem defect_lt_or_eq (m : Move) (hm : m ≠ Move.flop) (x : ToricWall × Nat) :
    defect (wallProgram.applyMove m x) < defect x ∨ wallProgram.applyMove m x = x := by
  obtain ⟨w, r⟩ := x
  cases m with
  | flop => exact absurd rfl hm
  | flip =>
    by_cases h : w.canonicalNumber < 0
    · refine Or.inl ?_
      show r + (if w.flip.canonicalNumber < 0 then 1 else 0) <
        r + if w.canonicalNumber < 0 then 1 else 0
      rw [if_neg (Int.not_lt.2 w.canonicalNumber_flip), if_pos h]
      omega
    · exact Or.inr (Prod.ext (if_neg h) rfl)
  | contract =>
    cases r with
    | zero => exact Or.inr rfl
    | succ r =>
      refine Or.inl ?_
      show r + (if w.canonicalNumber < 0 then 1 else 0) <
        r + 1 + if w.canonicalNumber < 0 then 1 else 0
      omega

open FlipsFlopsPaths Classical in
/-- The number of moves of a run that change something. The first move of the list is applied
first. -/
noncomputable def changes : List Move → ToricWall × Nat → Nat
  | [], _ => 0
  | m :: ms, x => (if wallProgram.applyMove m x = x then 0 else 1) +
      changes ms (wallProgram.applyMove m x)

open FlipsFlopsPaths in
/-- A run of flips and contractions has at most `defect x` moves that change something. -/
theorem changes_le_defect (ms : List Move) (hms : Move.flop ∉ ms) (x : ToricWall × Nat) :
    changes ms x ≤ defect x := by
  induction ms generalizing x with
  | nil => exact Nat.zero_le _
  | cons m ms ih =>
    rw [List.mem_cons, not_or] at hms
    have h := ih hms.2 (wallProgram.applyMove m x)
    rw [changes]
    split
    · next hx =>
      rw [hx] at h ⊢
      omega
    · next hx =>
      have := (defect_lt_or_eq m (Ne.symm hms.1) x).resolve_right hx
      omega

open FlipsFlopsPaths in
/-- A flop keeps the defect. -/
noncomputable def defect_flop (x : ToricWall × Nat) :
    Path (defect (wallProgram.applyMove Move.flop x)) (defect x) :=
  Path.stepChain (by
    show x.2 + (if x.1.flop.canonicalNumber < 0 then 1 else 0) = _
    rw [x.1.canonicalNumber_flop]
    rfl)

open FlipsFlopsPaths in
/-- The defect is zero exactly if there is no divisor to contract and the canonical divisor isn't
negative on the curve. -/
theorem defect_eq_zero_iff (x : ToricWall × Nat) : defect x = 0 ↔
    x.2 = 0 ∧ 0 ≤ x.1.canonicalNumber := by
  unfold defect
  split <;> omega

end MMPPaths
end Birational
end ComputationalPaths
