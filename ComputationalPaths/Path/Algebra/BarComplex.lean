/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Homotopy.HomologicalAlgebra
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Group.PUnit
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Tactic.Abel

/-!
# Bar Complexes and Resolutions for Computational Paths

This module introduces a lightweight bar complex/resolution interface
where the chain conditions are witnessed by computational `Path`s.

## Key Definitions

- `BarComplex`: chain complex data with `Path`-valued d ∘ d = 0 laws
- `BarResolution`: augmented bar complex resolving a pointed set
- `BarComplex.trivial`, `BarResolution.trivial`: basic examples
- `barComplex`: the bar complex of a monoid in degrees up to three

## Main results

- `bar_condition_iff`: the square of the differential is zero exactly if the multiplication is
  associative
- `lift_boundary_iff`: the homomorphisms that are zero on boundaries are the additive ones
- `sign_homology`: the class of the generator of the group with two elements is not zero, and
  its double is
- `moduloTwo_exact`, `trivial_not_exact`: a complex that is a resolution and one that isn't

## References

- Weibel, "An Introduction to Homological Algebra", Chapter 6
- Mac Lane, "Homology", Chapter VIII
-/

namespace ComputationalPaths
namespace Path
namespace Algebra

open HomologicalAlgebra

universe u

/-! ## Bar complex data -/

/-- A bar complex: a chain complex indexed by `Nat` with `Path`-valued d ∘ d = 0. -/
structure BarComplex where
  /-- The object in degree n. -/
  obj : Nat → PointedSet.{u}
  /-- The differential dₙ : C_{n+1} → Cₙ. -/
  d : (n : Nat) → PointedHom (obj (n + 1)) (obj n)
  /-- The chain condition, expressed as a computational `Path`. -/
  d_comp_zero :
    ∀ n,
      Path (PointedHom.comp (d n) (d (n + 1)))
        (zeroHom (obj (n + 2)) (obj n))

/-! ## Bar resolutions -/

/-- An augmented bar complex resolving a pointed set. -/
structure BarResolution (X : PointedSet.{u}) extends BarComplex.{u} where
  /-- The augmentation map ε : C₀ → X. -/
  augmentation : PointedHom (obj 0) X
  /-- The augmentation kills boundaries, witnessed by a `Path`. -/
  augmentation_zero :
    Path (PointedHom.comp augmentation (d 0))
      (zeroHom (obj 1) X)

namespace BarComplex

/-- The trivial bar complex with constant object and zero differentials. -/
noncomputable def trivial (X : PointedSet.{u}) : BarComplex.{u} where
  obj := fun _ => X
  d := fun _ => zeroHom X X
  d_comp_zero := by
    intro n
    let z : PointedHom X X := zeroHom X X
    have hz : Path z z := Path.symm (Path.stepChain rfl)
    have hcomp : Path (PointedHom.comp z z) (PointedHom.comp z z) :=
      Path.congrArg (fun f => PointedHom.comp f z) hz
    have hzero : Path (PointedHom.comp z z) z := by
      apply Path.stepChain
      apply PointedHom.ext
      rfl
    simpa [z] using Path.trans hcomp hzero

end BarComplex

namespace BarResolution

/-- The trivial bar resolution with zero differentials and identity augmentation. -/
noncomputable def trivial (X : PointedSet.{u}) : BarResolution X where
  obj := fun _ => X
  d := fun _ => zeroHom X X
  d_comp_zero := by
    intro n
    let z : PointedHom X X := zeroHom X X
    have hz : Path z z := Path.symm (Path.stepChain rfl)
    have hcomp : Path (PointedHom.comp z z) (PointedHom.comp z z) :=
      Path.congrArg (fun f => PointedHom.comp f z) hz
    have hzero : Path (PointedHom.comp z z) z := by
      apply Path.stepChain
      apply PointedHom.ext
      rfl
    simpa [z] using Path.trans hcomp hzero
  augmentation := PointedHom.id X
  augmentation_zero := by
    have hid : Path (PointedHom.id X) (PointedHom.id X) :=
      Path.symm (Path.stepChain rfl)
    have hcomp :
        Path (PointedHom.comp (PointedHom.id X) (zeroHom X X))
          (PointedHom.comp (PointedHom.id X) (zeroHom X X)) :=
      Path.congrArg (fun f => PointedHom.comp f (zeroHom X X)) hid
    have hzero :
        Path (PointedHom.comp (PointedHom.id X) (zeroHom X X))
          (zeroHom X X) := by
      apply Path.stepChain
      simpa using (PointedHom.id_comp (zeroHom X X))
    exact Path.trans hcomp hzero

end BarResolution

/-! ## The bar complex of a monoid -/

/-- An additive group as a pointed set. -/
def pointedGroup (A : Type) [AddCommGroup A] : PointedSet.{0} := ⟨A, 0⟩

/-- An additive homomorphism as a pointed map. -/
def pointedMap {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    PointedHom (pointedGroup A) (pointedGroup B) := ⟨f, map_zero f⟩

section Bar

variable {M : Type} (op : M → M → M)

/-- The boundary of `[x | y]` is `[y] - [x y] + [x]`. -/
def bar₁ : FreeAbelianGroup (M × M) →+ FreeAbelianGroup M :=
  FreeAbelianGroup.lift (fun p =>
    FreeAbelianGroup.of p.2 - FreeAbelianGroup.of (op p.1 p.2) + FreeAbelianGroup.of p.1)

/-- The boundary of `[x | y | z]` is `[y | z] - [x y | z] + [x | y z] - [x | y]`. -/
def bar₂ : FreeAbelianGroup (M × M × M) →+ FreeAbelianGroup (M × M) :=
  FreeAbelianGroup.lift (fun p =>
    FreeAbelianGroup.of (p.2.1, p.2.2) - FreeAbelianGroup.of (op p.1 p.2.1, p.2.2) +
      FreeAbelianGroup.of (p.1, op p.2.1 p.2.2) - FreeAbelianGroup.of (p.1, p.2.1))

/-- The boundary of the boundary of a generator is the defect of associativity. -/
noncomputable def bar_defect (x y z : M) :
    Path (bar₁ op (bar₂ op (FreeAbelianGroup.of (x, y, z))))
      (FreeAbelianGroup.of (op (op x y) z) - FreeAbelianGroup.of (op x (op y z))) :=
  Path.stepChain (by
    simp only [bar₂, FreeAbelianGroup.lift_apply_of, map_sub, map_add, bar₁]
    abel)

/-- The square of the differential is zero exactly if the operation is associative. -/
theorem bar_condition_iff :
    (∀ t, bar₁ op (bar₂ op t) = 0) ↔ ∀ x y z, op (op x y) z = op x (op y z) := by
  constructor
  · intro h x y z
    have h1 := (bar_defect op x y z).toEq
    rw [h] at h1
    exact FreeAbelianGroup.of_injective (sub_eq_zero.1 h1.symm)
  · intro h t
    have h1 : (bar₁ op).comp (bar₂ op) = 0 := by
      refine FreeAbelianGroup.lift_ext _ _ (fun p => ?_)
      show bar₁ op (bar₂ op (FreeAbelianGroup.of (p.1, p.2.1, p.2.2))) = 0
      rw [(bar_defect op _ _ _).toEq, h, sub_self]
    exact DFunLike.congr_fun h1 t

/-- With subtraction of integers it isn't a complex. -/
theorem subtraction_not_complex :
    ¬ ∀ t, bar₁ (fun x y : Int => x - y) (bar₂ (fun x y : Int => x - y) t) = 0 := by
  rw [bar_condition_iff]
  intro h
  exact absurd (h 0 0 1) (by decide)

/-- The objects of the bar complex, up to degree three. -/
def barObj (M : Type) : Nat → PointedSet.{0}
  | 0 => pointedGroup Int
  | 1 => pointedGroup (FreeAbelianGroup M)
  | 2 => pointedGroup (FreeAbelianGroup (M × M))
  | 3 => pointedGroup (FreeAbelianGroup (M × M × M))
  | _ + 4 => pointedGroup PUnit

/-- The differentials.  Coefficients are trivial, so the first one is zero. -/
def barDiff : (n : Nat) → PointedHom (barObj M (n + 1)) (barObj M n)
  | 0 => pointedMap 0
  | 1 => pointedMap (bar₁ op)
  | 2 => pointedMap (bar₂ op)
  | 3 => pointedMap 0
  | _ + 4 => pointedMap 0

/-- The bar complex of an associative operation, up to degree three. -/
noncomputable def barComplex (h : ∀ x y z, op (op x y) z = op x (op y z)) :
    BarComplex.{0} where
  obj := barObj M
  d := barDiff op
  d_comp_zero := fun n => Path.stepChain (PointedHom.ext (funext (fun t => by
    match n with
    | 0 => rfl
    | 1 => exact (bar_condition_iff op).2 h t
    | 2 => exact map_zero (bar₂ op)
    | 3 => rfl
    | _ + 4 => rfl)))

/-- A function on the monoid extends to a homomorphism that is zero on boundaries exactly if
it is additive.  So the first homology is the abelianization. -/
theorem lift_boundary_iff {A : Type} [AddCommGroup A] (f : M → A) :
    (∀ t, FreeAbelianGroup.lift f (bar₁ op t) = 0) ↔ ∀ x y, f (op x y) = f x + f y := by
  have h : ∀ x y, FreeAbelianGroup.lift f (bar₁ op (FreeAbelianGroup.of (x, y))) =
      f y - f (op x y) + f x := by
    intro x y
    simp only [bar₁, FreeAbelianGroup.lift_apply_of, map_sub, map_add]
  constructor
  · intro ht x y
    have h1 := (h x y).symm.trans (ht _)
    calc f (op x y) = f x + f y - (f y - f (op x y) + f x) := by abel
      _ = f x + f y := by rw [h1, sub_zero]
  · intro ha t
    have h1 : (FreeAbelianGroup.lift f).comp (bar₁ op) = 0 := by
      refine FreeAbelianGroup.lift_ext _ _ (fun p => ?_)
      show FreeAbelianGroup.lift f (bar₁ op (FreeAbelianGroup.of (p.1, p.2))) = 0
      rw [h, ha]
      abel
    exact DFunLike.congr_fun h1 t

end Bar

/-- In the bar complex of the group with elements 1 and -1 the generator is not a boundary, and
its double is.  So the first homology has two elements. -/
theorem sign_homology :
    (¬ ∃ t, bar₁ (fun x y : ℤˣ => x * y) t = FreeAbelianGroup.of (-1)) ∧
      ∃ t, bar₁ (fun x y : ℤˣ => x * y) t = 2 • FreeAbelianGroup.of (-1 : ℤˣ) := by
  constructor
  · rintro ⟨t, ht⟩
    have h := (lift_boundary_iff (fun x y : ℤˣ => x * y)
      (fun x => if x = -1 then (1 : ZMod 2) else 0)).2 (by decide) t
    rw [ht, FreeAbelianGroup.lift_apply_of] at h
    exact absurd h (by decide)
  · refine ⟨FreeAbelianGroup.of (-1, -1) + FreeAbelianGroup.of (1, 1), ?_⟩
    rw [map_add]
    simp only [bar₁, FreeAbelianGroup.lift_apply_of]
    rw [show (-1 : ℤˣ) * -1 = 1 by decide, mul_one, two_nsmul]
    abel

/-! ## Exactness -/

/-- A resolution is exact: everything that maps to zero comes from the next degree, and the
augmentation is surjective. -/
structure BarResolution.IsExact {X : PointedSet.{u}} (B : BarResolution X) : Prop where
  /-- The augmentation is surjective. -/
  surj : ∀ x, ∃ y, B.augmentation.toFun y = x
  /-- Exactness in degree zero. -/
  exact_zero : ∀ y, B.augmentation.toFun y = X.zero → ∃ z, (B.d 0).toFun z = y
  /-- Exactness in positive degrees. -/
  exact_succ : ∀ n y, (B.d n).toFun y = (B.obj n).zero → ∃ z, (B.d (n + 1)).toFun z = y

/-- The trivial resolution is exact only if the pointed set has no other element. -/
theorem trivial_not_exact {X : PointedSet.{u}} (x : X.carrier) (hx : x ≠ X.zero) :
    ¬ (BarResolution.trivial X).IsExact := by
  intro h
  obtain ⟨z, hz⟩ := h.exact_succ 0 x rfl
  exact hx hz.symm

/-- The integers in degrees zero and one, with multiplication by 2, resolve the integers
modulo 2. -/
noncomputable def moduloTwo : BarResolution (pointedGroup (ZMod 2)) where
  obj := fun n => match n with
    | 0 => pointedGroup Int
    | 1 => pointedGroup Int
    | _ + 2 => pointedGroup PUnit
  d := fun n => match n with
    | 0 => pointedMap (zmultiplesHom Int 2)
    | 1 => pointedMap 0
    | _ + 2 => pointedMap 0
  d_comp_zero := fun n => Path.stepChain (PointedHom.ext (funext (fun t => by
    match n with
    | 0 => exact map_zero (zmultiplesHom Int 2)
    | 1 => rfl
    | _ + 2 => rfl)))
  augmentation := pointedMap (Int.castAddHom (ZMod 2))
  augmentation_zero := Path.stepChain (PointedHom.ext (funext (fun t : Int =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd (t • (2 : Int)) 2).2 ⟨t, mul_comm t 2⟩)))

/-- It is exact. -/
theorem moduloTwo_exact : moduloTwo.IsExact where
  surj := fun x => ZMod.intCast_surjective (n := 2) x
  exact_zero := fun y h => by
    obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).1 h
    exact ⟨z, (mul_comm z 2).trans hz.symm⟩
  exact_succ := fun n y h => by
    match n with
    | 0 =>
        have h1 : (show Int from y) * 2 = 0 := h
        refine ⟨PUnit.unit, ?_⟩
        show (0 : Int) = y
        exact (mul_eq_zero.1 h1).resolve_right (by decide) |>.symm
    | 1 => exact ⟨PUnit.unit, rfl⟩
    | _ + 2 => exact ⟨PUnit.unit, rfl⟩

end Algebra
end Path
end ComputationalPaths
