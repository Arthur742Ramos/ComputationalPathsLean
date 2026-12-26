/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import Mathlib.CategoryTheory.Groupoid

/-!
# Cancelling inverses in a groupoid without choice

Mathlib's simplifier turns the inverse `Groupoid.inv f` into `inv f`, which is defined for every
isomorphism of a category by choice.  The lemmas here cancel `Groupoid.inv` itself.  The tactic
`cancel_inverses` uses them, so a proof with it depends on no more than its other steps do.
-/

namespace ComputationalPaths.DependentPath

namespace GroupoidCancel

open CategoryTheory

universe v u

variable {C : Type u} [Groupoid.{v} C] {X Y Z : C}

theorem inv_comp_assoc (f : X ⟶ Y) (g : Y ⟶ Z) : Groupoid.inv f ≫ f ≫ g = g := by
  rw [← Category.assoc, Groupoid.inv_comp, Category.id_comp]

theorem comp_inv_assoc (f : X ⟶ Y) (g : X ⟶ Z) : f ≫ Groupoid.inv f ≫ g = g := by
  rw [← Category.assoc, Groupoid.comp_inv, Category.id_comp]

/-- An arrow with `f ≫ g = 𝟙` is the inverse of `f`. -/
theorem eq_inv {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X) : g = Groupoid.inv f := by
  rw [← inv_comp_assoc f g, h, Category.comp_id]

theorem inv_inv (f : X ⟶ Y) : Groupoid.inv (Groupoid.inv f) = f :=
  (eq_inv (Groupoid.inv_comp f)).symm

theorem inv_id : Groupoid.inv (𝟙 X) = 𝟙 X := (eq_inv (Category.id_comp (𝟙 X))).symm

theorem inv_trans (f : X ⟶ Y) (g : Y ⟶ Z) :
    Groupoid.inv (f ≫ g) = Groupoid.inv g ≫ Groupoid.inv f :=
  (eq_inv (by rw [Category.assoc, comp_inv_assoc, Groupoid.comp_inv])).symm

/-- Arrows that agree after a further arrow are equal. -/
theorem of_comp_right {f g : X ⟶ Y} (h : Y ⟶ Z) (e : f ≫ h = g ≫ h) : f = g := by
  have := congrArg (· ≫ Groupoid.inv h) e
  simpa only [Category.assoc, Groupoid.comp_inv, Category.comp_id] using this

end GroupoidCancel

/-- Close an equation between composites of arrows and their inverses in a groupoid, by cancelling
neighbours.  It uses no choice. -/
macro "cancel_inverses" : tactic => `(tactic|
  simp only [CategoryTheory.Category.assoc, CategoryTheory.Category.id_comp,
    CategoryTheory.Category.comp_id, CategoryTheory.Groupoid.inv_comp,
    CategoryTheory.Groupoid.comp_inv, GroupoidCancel.inv_comp_assoc, GroupoidCancel.comp_inv_assoc,
    GroupoidCancel.inv_inv, GroupoidCancel.inv_id, GroupoidCancel.inv_trans])

end ComputationalPaths.DependentPath
