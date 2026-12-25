/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Moser's Theorem and Applications

This module formalizes Moser's theorem and its applications using the
computational paths framework, in discrete and linear models. We define volume
forms on a row of cells, symplectic forms on the integer plane, their isotopies,
the Darboux normal form, and isotopy extension.

## Mathematical Background

Moser's trick is a fundamental technique in symplectic geometry:
- **Volume forms**: non-vanishing top forms on oriented manifolds
- **Moser's isotopy lemma**: cohomologous volume forms are isotopic
- **Moser stability**: nearby symplectic forms are symplectomorphic
- **Darboux via Moser**: local normal form for symplectic structures
- **Neighborhood theorems**: normal forms near submanifolds

## Main results

- `cohomologous_iff`: two volume forms have the same total volume exactly if they differ by
  the flux of a flow, which is the first step of Moser's argument
- `total_volume_pullback`: a permutation of the cells keeps the total volume
- `darboux_plane`: every alternating form on the plane is a multiple of the standard one
- `class_eq_of_isotopic`: the multiple doesn't change under maps of determinant 1
- `shearIsotopy`, `swap_not_symplectic`: an isotopy that keeps the form, and a map that
  does not
- `shearExtension`: a translation of a line extends to an isotopy of the plane, and by
  `IsotopyExtension.endpoint_restricts` the maps at the end restrict to each other

## References

- Moser, "On the volume elements on a manifold"
- McDuff-Salamon, "Introduction to Symplectic Topology", Chapter 3
- Cannas da Silva, "Lectures on Symplectic Geometry", Chapter 7
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace MoserTheorem

universe u v

/-! ## Volume Forms -/

/-- A volume form on a finite set of cells: a positive volume for each. -/
structure VolumeForm (M : Type u) where
  /-- The volume of a cell. -/
  eval : M → Int
  /-- It is positive. -/
  positive : ∀ x, 0 < eval x

/-- The total volume. -/
def VolumeForm.total {M : Type u} [Fintype M] (ω : VolumeForm M) : Int :=
  ∑ x, ω.eval x

/-- The pullback along a permutation of the cells. -/
def VolumeForm.pullback {M : Type u} (ω : VolumeForm M) (φ : M ≃ M) : VolumeForm M where
  eval := fun x => ω.eval (φ x)
  positive := fun x => ω.positive (φ x)

/-- It has the same total volume. -/
noncomputable def total_volume_pullback {M : Type u} [Fintype M] (ω : VolumeForm M)
    (φ : M ≃ M) : Path (ω.pullback φ).total ω.total :=
  Path.stepChain (Equiv.sum_comp φ ω.eval)

/-- Moser's equation on a row of `n` cells: the difference of two forms is the flux through
the walls between the cells, and nothing flows through the ends. -/
structure CohomologousVolumeForms (ω₀ ω₁ : Nat → Int) (n : Nat) where
  /-- The flux through the wall on the left of each cell. -/
  flux : Nat → Int
  /-- Nothing flows through the left end. -/
  left_end : Path (flux 0) 0
  /-- Nothing flows through the right end. -/
  right_end : Path (flux n) 0
  /-- The difference of the forms is the derivative of the flux. -/
  solves_moser : ∀ i, Path (ω₁ i - ω₀ i) (flux (i + 1) - flux i)

/-- The equation has a solution exactly if the total volumes agree. -/
theorem cohomologous_iff (ω₀ ω₁ : Nat → Int) (n : Nat) :
    Nonempty (CohomologousVolumeForms ω₀ ω₁ n) ↔
      ∑ i ∈ Finset.range n, ω₀ i = ∑ i ∈ Finset.range n, ω₁ i := by
  constructor
  · rintro ⟨c⟩
    have h : ∑ i ∈ Finset.range n, (ω₁ i - ω₀ i) = c.flux n - c.flux 0 := by
      rw [Finset.sum_congr rfl (fun i _ => (c.solves_moser i).toEq), Finset.sum_range_sub]
    rw [c.left_end.toEq, c.right_end.toEq, Finset.sum_sub_distrib] at h
    linarith
  · intro h
    refine ⟨⟨fun k => ∑ i ∈ Finset.range k, (ω₁ i - ω₀ i), Path.stepChain rfl,
      Path.stepChain ?_, fun i => Path.stepChain ?_⟩⟩
    · rw [Finset.sum_sub_distrib, h, sub_self]
    · rw [Finset.sum_range_succ]
      ring

/-! ## Diffeomorphisms and Isotopy -/

/-- A bijection. -/
structure Diffeomorphism (M : Type u) where
  /-- The map. -/
  toFun : M → M
  /-- Its inverse. -/
  invFun : M → M
  /-- It is a left inverse. -/
  left_inv : ∀ x, Path (invFun (toFun x)) x
  /-- It is a right inverse. -/
  right_inv : ∀ x, Path (toFun (invFun x)) x

/-- The identity. -/
noncomputable def Diffeomorphism.id (M : Type u) : Diffeomorphism M where
  toFun := _root_.id
  invFun := _root_.id
  left_inv := fun x => Path.refl x
  right_inv := fun x => Path.refl x

/-- Composition. -/
noncomputable def Diffeomorphism.comp {M : Type u} (g f : Diffeomorphism M) :
    Diffeomorphism M where
  toFun := fun x => g.toFun (f.toFun x)
  invFun := fun x => f.invFun (g.invFun x)
  left_inv := fun x => Path.trans (Path.congrArg f.invFun (g.left_inv (f.toFun x))) (f.left_inv x)
  right_inv := fun x => Path.trans (Path.congrArg g.toFun (f.right_inv (g.invFun x)))
    (g.right_inv x)

/-- The inverse. -/
noncomputable def Diffeomorphism.symm {M : Type u} (f : Diffeomorphism M) :
    Diffeomorphism M where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv

/-- An isotopy in steps of time one. -/
structure Isotopy (M : Type u) where
  /-- The map at each time. -/
  family : Nat → Diffeomorphism M
  /-- It starts at the identity. -/
  start_id : ∀ x, Path ((family 0).toFun x) x
  /-- The end time. -/
  steps : Nat

/-- The map at the end. -/
def Isotopy.endpoint {M : Type u} (φ : Isotopy M) : Diffeomorphism M :=
  φ.family φ.steps

/-! ## Symplectic Forms -/

/-- A symplectic form on a lattice. -/
structure SymplecticFormData (M : Type u) [AddCommGroup M] where
  /-- The form. -/
  eval : M →+ M →+ Int
  /-- It is alternating. -/
  alternating : ∀ x, Path (eval x x) 0
  /-- Only 0 is orthogonal to everything. -/
  nonDegenerate : ∀ x, (∀ y, eval x y = 0) → x = 0

/-- It is antisymmetric. -/
noncomputable def SymplecticFormData.antisymm {M : Type u} [AddCommGroup M]
    (ω : SymplecticFormData M) (x y : M) : Path (ω.eval x y) (-(ω.eval y x)) :=
  Path.stepChain (by
    have h := (ω.alternating (x + y)).toEq
    simp only [map_add, AddMonoidHom.add_apply] at h
    rw [(ω.alternating x).toEq, (ω.alternating y).toEq] at h
    linarith)

/-- The determinant of two vectors. -/
def det (v w : Int × Int) : Int :=
  v.1 * w.2 - v.2 * w.1

/-! ## Darboux Theorem -/

/-- An alternating form on the plane is a multiple of the determinant. -/
theorem darboux_of_alternating (ω : (Int × Int) →+ (Int × Int) →+ Int)
    (h : ∀ x, ω x x = 0) (v w : Int × Int) :
    ω v w = ω (1, 0) (0, 1) * det v w := by
  have hv : ∀ x : Int × Int, x = x.1 • ((1 : Int), (0 : Int)) + x.2 • ((0 : Int), (1 : Int)) := by
    intro x
    ext <;> simp
  have h1 := h ((1 : Int), (0 : Int))
  have h2 := h ((0 : Int), (1 : Int))
  have h3 := h (((1 : Int), (0 : Int)) + ((0 : Int), (1 : Int)))
  simp only [map_add, AddMonoidHom.add_apply] at h3
  rw [h1, h2] at h3
  conv_lhs => rw [hv v, hv w]
  simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.zsmul_apply, h1, h2,
    smul_eq_mul]
  have h4 : ω (0, 1) (1, 0) = - ω (1, 0) (0, 1) := by linarith
  rw [h4]
  unfold det
  ring

/-- Darboux's theorem for the plane: a symplectic form is a multiple of the standard one, and
the multiple is not 0. -/
theorem darboux_plane (ω : SymplecticFormData (Int × Int)) :
    ∃ c, c ≠ 0 ∧ ∀ v w, ω.eval v w = c * det v w := by
  refine ⟨ω.eval (1, 0) (0, 1), fun h0 => ?_,
    darboux_of_alternating ω.eval (fun x => (ω.alternating x).toEq)⟩
  have h1 := ω.nonDegenerate (1, 0) (fun y => by
    rw [darboux_of_alternating ω.eval (fun x => (ω.alternating x).toEq), h0, zero_mul])
  exact absurd (_root_.congrArg Prod.fst h1) (by decide)

/-- The form `c` times the determinant. -/
noncomputable def standardForm (c : Int) (hc : c ≠ 0) : SymplecticFormData (Int × Int) where
  eval := AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (fun w => c * det v w) (by
      intro a b
      show c * det v (a + b) = c * det v a + c * det v b
      simp only [det, Prod.fst_add, Prod.snd_add]
      ring)) (by
    intro a b
    ext w
    all_goals
      simp [det]
      try ring)
  alternating := fun x => Path.stepChain (by
    show c * det x x = 0
    unfold det
    ring)
  nonDegenerate := fun x h => by
    have h1 : c * det x (0, 1) = 0 := h (0, 1)
    have h2 : c * det x (1, 0) = 0 := h (1, 0)
    have h3 := (mul_eq_zero.1 h1).resolve_left hc
    have h4 := (mul_eq_zero.1 h2).resolve_left hc
    simp only [det] at h3 h4
    ext
    · show x.1 = 0
      linarith
    · show x.2 = 0
      linarith

/-! ## Moser Stability -/

/-- A linear map of the plane. -/
def linearMap (a b c d : Int) (v : Int × Int) : Int × Int :=
  (a * v.1 + b * v.2, c * v.1 + d * v.2)

/-- It multiplies the standard form by its determinant. -/
theorem det_linearMap (a b c d : Int) (v w : Int × Int) :
    det (linearMap a b c d v) (linearMap a b c d w) = (a * d - b * c) * det v w := by
  unfold det linearMap
  ring

/-- A family of symplectic forms with a family of linear maps that pull it back to the first
form. -/
structure MoserStability where
  /-- The class of the form at each time: its multiple of the standard form. -/
  cohomClass : Nat → Int
  /-- It is not 0, so the form is symplectic. -/
  class_ne_zero : ∀ t, cohomClass t ≠ 0
  /-- The entries of the linear maps. -/
  entries : Nat → Int × Int × Int × Int
  /-- They have determinant 1, as at the start. -/
  det_one : ∀ t, Path
    ((entries t).1 * (entries t).2.2.2 - (entries t).2.1 * (entries t).2.2.1) 1
  /-- The pullback is the first form. -/
  pullback_eq : ∀ t v w, Path
    (cohomClass t * det
      (linearMap (entries t).1 (entries t).2.1 (entries t).2.2.1 (entries t).2.2.2 v)
      (linearMap (entries t).1 (entries t).2.1 (entries t).2.2.1 (entries t).2.2.2 w))
    (cohomClass 0 * det v w)

/-- The symplectic form at each time. -/
noncomputable def MoserStability.form (m : MoserStability) (t : Nat) :
    SymplecticFormData (Int × Int) :=
  standardForm (m.cohomClass t) (m.class_ne_zero t)

/-- A constant family of forms, with shears as the maps. -/
noncomputable def shearStability (c : Int) (hc : c ≠ 0) : MoserStability where
  cohomClass := fun _ => c
  class_ne_zero := fun _ => hc
  entries := fun t => (1, (t : Int), 0, 1)
  det_one := fun t => Path.stepChain (by
    show (1 : Int) * 1 - (t : Int) * 0 = 1
    ring)
  pullback_eq := fun t v w => Path.stepChain (by
    show c * det (linearMap 1 t 0 1 v) (linearMap 1 t 0 1 w) = c * det v w
    rw [det_linearMap]
    ring)

/-- In a stable family the class is constant. -/
noncomputable def MoserStability.constant_class (m : MoserStability) (t : Nat) :
    Path (m.cohomClass t) (m.cohomClass 0) :=
  Path.stepChain (by
    have h := (m.pullback_eq t (1, 0) (0, 1)).toEq
    rw [det_linearMap, (m.det_one t).toEq, one_mul] at h
    have h1 : det (1, 0) (0, 1) = 1 := by decide
    rwa [h1, mul_one, mul_one] at h)

/-- Forms of different class are not related by a map of determinant 1. -/
theorem class_eq_of_isotopic (a b c d k l : Int) (h : a * d - b * c = 1)
    (hp : ∀ v w, k * det (linearMap a b c d v) (linearMap a b c d w) = l * det v w) :
    k = l := by
  have h1 := hp (1, 0) (0, 1)
  rw [det_linearMap, h, one_mul] at h1
  have h2 : det (1, 0) (0, 1) = 1 := by decide
  rwa [h2, mul_one, mul_one] at h1

/-- The shear `(x, y) ↦ (x + t y, y)`. -/
noncomputable def shear (t : Int) : Diffeomorphism (Int × Int) where
  toFun := fun v => (v.1 + t * v.2, v.2)
  invFun := fun v => (v.1 - t * v.2, v.2)
  left_inv := fun v => Path.stepChain (Prod.ext (by
    show v.1 + t * v.2 - t * v.2 = v.1
    ring) rfl)
  right_inv := fun v => Path.stepChain (Prod.ext (by
    show v.1 - t * v.2 + t * v.2 = v.1
    ring) rfl)

/-- The shears are an isotopy. -/
noncomputable def shearIsotopy (n : Nat) : Isotopy (Int × Int) where
  family := fun t => shear t
  start_id := fun v => Path.stepChain (Prod.ext (by
    show v.1 + ((0 : Nat) : Int) * v.2 = v.1
    simp) rfl)
  steps := n

/-- They keep the symplectic form. -/
noncomputable def shear_symplectic (t : Int) (v w : Int × Int) :
    Path (det ((shear t).toFun v) ((shear t).toFun w)) (det v w) :=
  Path.stepChain (by
    show det (v.1 + t * v.2, v.2) (w.1 + t * w.2, w.2) = det v w
    unfold det
    ring)

/-- The exchange of the coordinates. -/
noncomputable def swap : Diffeomorphism (Int × Int) where
  toFun := fun v => (v.2, v.1)
  invFun := fun v => (v.2, v.1)
  left_inv := fun v => Path.refl v
  right_inv := fun v => Path.refl v

/-- It doesn't keep the form. -/
theorem swap_not_symplectic : ¬ ∀ v w, det (swap.toFun v) (swap.toFun w) = det v w := by
  intro h
  have h1 : det (0, 1) (1, 0) = det (1, 0) (0, 1) := h (1, 0) (0, 1)
  exact absurd h1 (by decide)

/-! ## Isotopy Extension -/

/-- An isotopy of a subset that extends to the whole space. -/
structure IsotopyExtension (M : Type u) where
  /-- The subset. -/
  submanifold : Type u
  /-- The inclusion. -/
  incl : submanifold → M
  /-- The isotopy of the subset. -/
  sub_isotopy : Isotopy submanifold
  /-- The isotopy of the space. -/
  ambient_isotopy : Isotopy M
  /-- The two isotopies end at the same time. -/
  steps_eq : Path sub_isotopy.steps ambient_isotopy.steps
  /-- It restricts to the isotopy of the subset. -/
  restricts : ∀ t x, Path ((ambient_isotopy.family t).toFun (incl x))
    (incl ((sub_isotopy.family t).toFun x))

/-- The map at the end of the isotopy of the space restricts to the one of the subset. -/
noncomputable def IsotopyExtension.endpoint_restricts {M : Type u} (E : IsotopyExtension M)
    (x : E.submanifold) :
    Path (E.ambient_isotopy.endpoint.toFun (E.incl x))
      (E.incl (E.sub_isotopy.endpoint.toFun x)) :=
  Path.stepChain (by
    unfold Isotopy.endpoint
    rw [← E.steps_eq.toEq]
    exact (E.restricts _ x).toEq)

/-- The translation of a line. -/
noncomputable def translation (n : Nat) : Isotopy Int where
  family := fun t =>
    { toFun := fun x => x + t
      invFun := fun x => x - t
      left_inv := fun x => Path.stepChain (by ring)
      right_inv := fun x => Path.stepChain (by ring) }
  start_id := fun x => Path.stepChain (by
    show x + ((0 : Nat) : Int) = x
    simp)
  steps := n

/-- The translation of the line `y = 1` extends to the shears of the plane. -/
noncomputable def shearExtension (n : Nat) : IsotopyExtension (Int × Int) where
  submanifold := Int
  incl := fun x => (x, 1)
  sub_isotopy := translation n
  ambient_isotopy := shearIsotopy n
  steps_eq := Path.refl n
  restricts := fun t x => Path.stepChain (Prod.ext (by
    show x + (t : Int) * 1 = x + t
    ring) rfl)

/-- On the line `y = 0` the shears are constant, so they don't extend its translation. -/
theorem shear_fixes_axis (t : Int) (x : Int) : (shear t).toFun (x, 0) = (x, 0) := by
  show (x + t * 0, (0 : Int)) = (x, 0)
  simp

end MoserTheorem
end Topology
end Path
end ComputationalPaths
