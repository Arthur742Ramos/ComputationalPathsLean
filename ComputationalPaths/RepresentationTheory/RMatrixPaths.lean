/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# R-matrices

This module records invertible solutions `R : A × A → A × A` of the Yang-Baxter equation,
with `Path` witnesses, their normalizations by `Path.Step`, and derived `RwEq` lemmas. They
are the version of an R-matrix for sets instead of vector spaces.

## Key Results

- `conjugation`: in a group `(a, b) ↦ (b, b⁻¹ a b)` is a solution
- `conjugation_sq_iff`: its square fixes `(a, b)` exactly if `a` and `b` commute, so the braiding
  isn't a symmetry in general
- `reflection`: the solution `(a, b) ↦ (b, 2 b - a)` on the integers, of infinite order
- `shear_not_yangBaxter`: the bijection `(a, b) ↦ (a + b, b)` is no solution

## References

- Drinfeld, "On some unsolved problems in quantum group theory"
-/

namespace ComputationalPaths
namespace Quantum
namespace RMatrixPaths

open Path

universe u

/-- Braiding on the first two factors of a triple tensor point. -/
noncomputable def braid12 {A : Type u} (R : A × A → A × A) (x : A × A × A) :
    A × A × A :=
  let (a, bc) := x
  let (b, c) := bc
  let (a', b') := R (a, b)
  (a', (b', c))

/-- Braiding on the last two factors of a triple tensor point. -/
noncomputable def braid23 {A : Type u} (R : A × A → A × A) (x : A × A × A) :
    A × A × A :=
  let (a, bc) := x
  let (b, c) := bc
  let (b', c') := R (b, c)
  (a, (b', c'))

/-- Yang-Baxter equation as a path family. -/
noncomputable def YangBaxter {A : Type u} (R : A × A → A × A) : Type u :=
  ∀ x : A × A × A,
    Path (braid12 R (braid23 R (braid12 R x)))
      (braid23 R (braid12 R (braid23 R x)))

/-- R-matrix package with path-preserving behavior and coherence paths. -/
structure RMatrixPathData (A : Type u) where
  braid : A × A → A × A
  braidInv : A × A → A × A
  mapPath : {x y : A × A} → Path x y → Path (braid x) (braid y)
  leftInvPath : ∀ x : A × A, Path (braidInv (braid x)) x
  rightInvPath : ∀ x : A × A, Path (braid (braidInv x)) x
  yangBaxterPath : YangBaxter braid

namespace RMatrixPathData

variable {A : Type u} (R : RMatrixPathData A)

/-- Step witness: right-unit normalization for mapped tensor paths. -/
noncomputable def mapPath_step {x y : A × A} (p : Path x y) :
    Path.Step
      (Path.trans (R.mapPath p) (Path.refl (R.braid y)))
      (R.mapPath p) :=
  Path.Step.trans_refl_right (R.mapPath p)

/-- The path `mapPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def mapPath_rweq {x y : A × A} (p : Path x y) :
    RwEq
      (Path.trans (R.mapPath p) (Path.refl (R.braid y)))
      (R.mapPath p) :=
  rweq_of_step (R.mapPath_step p)

/-- Step witness: right-unit normalization for the left inverse path. -/
noncomputable def leftInv_step (x : A × A) :
    Path.Step
      (Path.trans (R.leftInvPath x) (Path.refl x))
      (R.leftInvPath x) :=
  Path.Step.trans_refl_right (R.leftInvPath x)

/-- The path `leftInvPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def leftInv_rweq (x : A × A) :
    RwEq
      (Path.trans (R.leftInvPath x) (Path.refl x))
      (R.leftInvPath x) :=
  rweq_of_step (R.leftInv_step x)

/-- Step witness: right-unit normalization for the right inverse path. -/
noncomputable def rightInv_step (x : A × A) :
    Path.Step
      (Path.trans (R.rightInvPath x) (Path.refl x))
      (R.rightInvPath x) :=
  Path.Step.trans_refl_right (R.rightInvPath x)

/-- The path `rightInvPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def rightInv_rweq (x : A × A) :
    RwEq
      (Path.trans (R.rightInvPath x) (Path.refl x))
      (R.rightInvPath x) :=
  rweq_of_step (R.rightInv_step x)

/-- The inverse of `leftInvPath`, composed with it, is trivial. -/
noncomputable def leftInv_cancel_rweq (x : A × A) :
    RwEq
      (Path.trans (Path.symm (R.leftInvPath x)) (R.leftInvPath x))
      (Path.refl x) :=
  rweq_cmpA_inv_left (R.leftInvPath x)

/-- The inverse of `rightInvPath`, composed with it, is trivial. -/
noncomputable def rightInv_cancel_rweq (x : A × A) :
    RwEq
      (Path.trans (Path.symm (R.rightInvPath x)) (R.rightInvPath x))
      (Path.refl x) :=
  rweq_cmpA_inv_left (R.rightInvPath x)

/-- Step witness: right-unit normalization for Yang-Baxter coherence. -/
noncomputable def yangBaxter_step (x : A × A × A) :
    Path.Step
      (Path.trans
        (R.yangBaxterPath x)
        (Path.refl (braid23 R.braid (braid12 R.braid (braid23 R.braid x)))))
      (R.yangBaxterPath x) :=
  Path.Step.trans_refl_right (R.yangBaxterPath x)

/-- The path `yangBaxterPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def yangBaxter_rweq (x : A × A × A) :
    RwEq
      (Path.trans
        (R.yangBaxterPath x)
        (Path.refl (braid23 R.braid (braid12 R.braid (braid23 R.braid x)))))
      (R.yangBaxterPath x) :=
  rweq_of_step (R.yangBaxter_step x)

/-- The Yang-Baxter equation, read from right to left. -/
noncomputable def yangBaxter_symm (x : A × A × A) :
    Path
      (braid23 R.braid (braid12 R.braid (braid23 R.braid x)))
      (braid12 R.braid (braid23 R.braid (braid12 R.braid x))) :=
  Path.symm (R.yangBaxterPath x)

end RMatrixPathData

/-! ## Examples -/

/-- The exchange of two elements of a group with a conjugation. -/
noncomputable def conjugation (G : Type u) [Group G] : RMatrixPathData G where
  braid := fun x => (x.2, x.2⁻¹ * x.1 * x.2)
  braidInv := fun x => (x.1 * x.2 * x.1⁻¹, x.1)
  mapPath := fun p => Path.congrArg (fun x : G × G => (x.2, x.2⁻¹ * x.1 * x.2)) p
  leftInvPath := fun x => Path.stepChain (Prod.ext (by
    show x.2 * (x.2⁻¹ * x.1 * x.2) * x.2⁻¹ = x.1
    group) rfl)
  rightInvPath := fun x => Path.stepChain (Prod.ext rfl (by
    show x.1⁻¹ * (x.1 * x.2 * x.1⁻¹) * x.1 = x.2
    group))
  yangBaxterPath := fun x => Path.stepChain (Prod.ext rfl (Prod.ext rfl (by
    show x.2.2⁻¹ * (x.2.1⁻¹ * x.1 * x.2.1) * x.2.2 =
      (x.2.2⁻¹ * x.2.1 * x.2.2)⁻¹ * (x.2.2⁻¹ * x.1 * x.2.2) * (x.2.2⁻¹ * x.2.1 * x.2.2)
    group)))

/-- The double exchange fixes a pair exactly if its elements commute. -/
theorem conjugation_sq_iff {G : Type u} [Group G] (a b : G) :
    (conjugation G).braid ((conjugation G).braid (a, b)) = (a, b) ↔ a * b = b * a := by
  show (b⁻¹ * a * b, (b⁻¹ * a * b)⁻¹ * b * (b⁻¹ * a * b)) = (a, b) ↔ _
  constructor
  · intro h
    have h1 : b⁻¹ * a * b = a := _root_.congrArg Prod.fst h
    rw [mul_assoc] at h1
    exact eq_mul_of_inv_mul_eq h1
  · intro h
    have h1 : b⁻¹ * a * b = a := by rw [mul_assoc, h, inv_mul_cancel_left]
    rw [h1, mul_assoc, ← h, inv_mul_cancel_left]

/-- The exchange of two integers with a reflection. -/
noncomputable def reflection : RMatrixPathData Int where
  braid := fun x => (x.2, 2 * x.2 - x.1)
  braidInv := fun x => (2 * x.1 - x.2, x.1)
  mapPath := fun p => Path.congrArg (fun x : Int × Int => (x.2, 2 * x.2 - x.1)) p
  leftInvPath := fun x => Path.stepChain (Prod.ext (by
    show 2 * x.2 - (2 * x.2 - x.1) = x.1
    ring) rfl)
  rightInvPath := fun x => Path.stepChain (Prod.ext rfl (by
    show 2 * x.1 - (2 * x.1 - x.2) = x.2
    ring))
  yangBaxterPath := fun x => Path.stepChain (Prod.ext rfl (Prod.ext rfl (by
    show 2 * x.2.2 - (2 * x.2.1 - x.1) = 2 * (2 * x.2.2 - x.2.1) - (2 * x.2.2 - x.1)
    ring)))

/-- After `n` exchanges the pair `(0, 1)` is `(n, n + 1)`, so no power of the exchange is the
identity. -/
theorem reflection_iterate (n : Nat) :
    reflection.braid^[n] (0, 1) = ((n : Int), (n : Int) + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    show ((n : Int) + 1, 2 * ((n : Int) + 1) - n) = _
    refine Prod.ext ?_ ?_
    · show (n : Int) + 1 = ((n + 1 : Nat) : Int)
      omega
    · show 2 * ((n : Int) + 1) - n = ((n + 1 : Nat) : Int) + 1
      omega

/-- The bijection `(a, b) ↦ (a + b, b)` doesn't satisfy the Yang-Baxter equation. -/
theorem shear_not_yangBaxter :
    IsEmpty (YangBaxter (fun x : Int × Int => (x.1 + x.2, x.2))) :=
  ⟨fun h => absurd (show ((2, 1, 0) : Int × Int × Int) = (1, 1, 0) from (h (0, 1, 0)).toEq)
    (by decide)⟩
end RMatrixPaths
end Quantum
end ComputationalPaths
