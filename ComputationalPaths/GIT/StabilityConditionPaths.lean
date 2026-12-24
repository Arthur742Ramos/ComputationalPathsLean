/-
# Geometric invariant theory paths: stability conditions

A stability condition in the sense of Bridgeland gives each object of a triangulated
category a charge in the plane and, if it is semistable, a phase, which is the direction
of the charge. The shift by one adds 1 to the phase and changes the sign of the charge.
Semistable objects aren't zero, and the laws of the phase are only required for them: the zero
object is fixed by all shifts and has no phase. Phases are integers here, so the charges of
semistable objects lie on one line; charges in the upper half plane appear in the comparison
of slopes.

## Key Results

- `chargePath`: the shift by `n` multiplies the charge by the sign `(-1)ⁿ`
- `charge_ne_zero`: the charge of a semistable object isn't zero
- `shift_eq_self_iff`: only the shift by 0 fixes a semistable object
- `phase_not_invariant`: the phase of a semistable object isn't invariant under the shift
- `zeroCategory`: one object that isn't semistable satisfies the laws, and by
  `not_semistable_punit` a single object can't be semistable
- `stalks`: the shifted stalks of an integer as an example
- `seesaw`: if a charge is a sum, its slope lies between the slopes of the summands

## References

- Bridgeland, "Stability conditions on triangulated categories"
-/

import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Charges and integer phases

`StabilityConditionPathData` is a type with a shift, a charge in `Int × Int`, an integer
phase and a predicate of semistability, with the expected laws as fields. There is no
triangulated category and there are no Harder-Narasimhan filtrations.

* `charge_shift`, `charge_ne_zero`, `shift_eq_self_iff`, `phase_not_invariant`: consequences
  of those laws.
* `zeroCategory` and `stalks` are instances.
* `seesaw` and `sum_of_line_bundles` are inequalities between integers.
-/

namespace ComputationalPaths
namespace GIT
namespace StabilityConditionPaths

open Path

universe u

/-- Objects with a shift, a charge and a phase. -/
structure StabilityConditionPathData (Obj : Type u) where
  /-- The shift by an integer. -/
  shift : Obj → Int → Obj
  /-- The central charge. -/
  centralCharge : Obj → Int × Int
  /-- The phase. It has a meaning only for semistable objects. -/
  phase : Obj → Int
  /-- The semistable objects. The zero object isn't one of them. -/
  semistable : Obj → Prop
  /-- The shift by 0 changes nothing. -/
  shiftZeroPath : ∀ E : Obj, Path (shift E 0) E
  /-- Shifts add up. -/
  shiftAddPath : ∀ (E : Obj) (m n : Int), Path (shift (shift E m) n) (shift E (m + n))
  /-- The shift by `n` adds `n` to the phase of a semistable object. -/
  phaseShiftPath : ∀ (E : Obj) (n : Int), semistable E → Path (phase (shift E n)) (phase E + n)
  /-- The shift by 1 changes the sign of the charge. -/
  chargeShiftPath : ∀ E : Obj, Path (centralCharge (shift E 1)) (-centralCharge E)
  /-- Shifts of semistable objects are semistable. -/
  semistableShiftPath : ∀ (E : Obj) (n : Int), Path (semistable (shift E n)) (semistable E)
  /-- The phase `n` of a semistable object is the direction of its charge: the charge is a
  positive number times `(-1)ⁿ`. -/
  charge_phase : ∀ E : Obj, semistable E →
    ∃ m : Int, 0 < m ∧ centralCharge E = (phase E).negOnePow • ((m, 0) : Int × Int)

namespace StabilityConditionPathData

variable {Obj : Type u} (S : StabilityConditionPathData Obj)

/-- The shift by `n` and the shift by `-n` cancel. -/
noncomputable def roundtripPath (E : Obj) (n : Int) : Path (S.shift (S.shift E n) (-n)) E :=
  Path.trans (S.shiftAddPath E n (-n))
    (Path.trans (Path.stepChain (_root_.congrArg (S.shift E) (add_neg_cancel n)))
      (S.shiftZeroPath E))

private theorem units_neg_smul (e : Intˣ) (z : Int × Int) : -e • z = -(e • z) := by
  rw [Units.smul_def, Units.val_neg, neg_smul, Units.smul_def]

/-- The charge of a shift. -/
theorem charge_shift (E : Obj) (n : Int) :
    S.centralCharge (S.shift E n) = n.negOnePow • S.centralCharge E := by
  have h : ∀ m : Int, S.centralCharge (S.shift E (m + 1)) = -S.centralCharge (S.shift E m) :=
    fun m => by rw [← (S.shiftAddPath E m 1).toEq, (S.chargeShiftPath _).toEq]
  induction n using Int.induction_on with
  | zero => rw [(S.shiftZeroPath E).toEq, Int.negOnePow_zero, one_smul]
  | succ k ih => rw [h, ih, Int.negOnePow_succ, units_neg_smul]
  | pred k ih =>
    have h1 := h (-k - 1)
    rw [sub_add_cancel, ih] at h1
    rw [← neg_neg (S.centralCharge (S.shift E (-k - 1))), ← h1, Int.negOnePow_sub,
      Int.negOnePow_one, mul_neg, mul_one, units_neg_smul]

/-- The charge of a shift as a path. -/
noncomputable def chargePath (E : Obj) (n : Int) :
    Path (S.centralCharge (S.shift E n)) (n.negOnePow • S.centralCharge E) :=
  Path.stepChain (S.charge_shift E n)

/-- The charge of a semistable object isn't zero. -/
theorem charge_ne_zero {E : Obj} (hE : S.semistable E) : S.centralCharge E ≠ 0 := by
  obtain ⟨m, hm, h⟩ := S.charge_phase E hE
  intro h0
  rw [h, smul_eq_zero_iff_eq] at h0
  exact hm.ne' (_root_.congrArg Prod.fst h0)

/-- Only the shift by 0 fixes a semistable object. -/
theorem shift_eq_self_iff {E : Obj} (hE : S.semistable E) (n : Int) :
    S.shift E n = E ↔ n = 0 := by
  constructor
  · intro h
    have h1 := (S.phaseShiftPath E n hE).toEq
    rw [h] at h1
    omega
  · rintro rfl
    exact (S.shiftZeroPath E).toEq

/-- The phase of a semistable object isn't invariant under the shift by 1. -/
theorem phase_not_invariant {E : Obj} (hE : S.semistable E) :
    S.phase (S.shift E 1) ≠ S.phase E := by
  rw [(S.phaseShiftPath E 1 hE).toEq]
  omega

end StabilityConditionPathData

/-- The zero category: its only object has the charge 0 and isn't semistable. -/
noncomputable def zeroCategory : StabilityConditionPathData PUnit where
  shift := fun E _ => E
  centralCharge := fun _ => 0
  phase := fun _ => 0
  semistable := fun _ => False
  shiftZeroPath := fun E => Path.refl E
  shiftAddPath := fun E _ _ => Path.refl E
  phaseShiftPath := fun _ _ h => h.elim
  chargeShiftPath := fun _ => Path.stepChain neg_zero.symm
  semistableShiftPath := fun _ _ => Path.refl _
  charge_phase := fun _ h => h.elim

/-- If there is only one object, it isn't semistable, because all shifts fix it. -/
theorem not_semistable_punit (S : StabilityConditionPathData PUnit) :
    ¬ S.semistable PUnit.unit :=
  fun h => S.phase_not_invariant h rfl

/-- For `m > 0` the object `(m, n)` stands for a vector space of dimension `m` in degree `-n`. It
has the phase `n` and the charge `(-1)ⁿ m`, and it is semistable. The pairs with `m ≤ 0` are
formal objects that aren't semistable, and their second entry isn't a phase. -/
noncomputable def stalks : StabilityConditionPathData (Int × Int) where
  shift := fun E n => (E.1, E.2 + n)
  centralCharge := fun E => (E.2.negOnePow * E.1, 0)
  phase := Prod.snd
  semistable := fun E => 0 < E.1
  shiftZeroPath := fun E => Path.stepChain (Prod.ext rfl (add_zero E.2))
  shiftAddPath := fun E m n => Path.stepChain (Prod.ext rfl (add_assoc E.2 m n))
  phaseShiftPath := fun _ _ _ => Path.refl _
  chargeShiftPath := fun E => Path.stepChain (Prod.ext (by
    show ((E.2 + 1).negOnePow : Int) * E.1 = -(E.2.negOnePow * E.1)
    rw [Int.negOnePow_succ, Units.val_neg, neg_mul]) rfl)
  semistableShiftPath := fun _ _ => Path.refl _
  charge_phase := fun E h => ⟨E.1, h, Prod.ext rfl (mul_zero (E.2.negOnePow : Int)).symm⟩

/-- Let `(d₁, r₁)` and `(d₂, r₂)` be the degree and the rank of two objects. The slope `d₁ / r₁` is
smaller than that of the sum exactly if the slope of the sum is smaller than `d₂ / r₂`. The
slopes are compared after multiplication with the ranks. -/
theorem seesaw (d₁ r₁ d₂ r₂ : Int) :
    d₁ * (r₁ + r₂) < (d₁ + d₂) * r₁ ↔ (d₁ + d₂) * r₂ < d₂ * (r₁ + r₂) := by
  constructor <;> intro h <;> linarith [mul_comm d₁ r₂, mul_comm d₂ r₁]

/-- So a sum of two objects with ranks 1 and different degrees isn't semistable: one of the
summands has a greater slope than the sum. -/
theorem sum_of_line_bundles {d₁ d₂ : Int} (h : d₁ ≠ d₂) :
    (d₁ + d₂) * 1 < d₁ * (1 + 1) ∨ (d₁ + d₂) * 1 < d₂ * (1 + 1) := by
  omega

end StabilityConditionPaths
end GIT
end ComputationalPaths
