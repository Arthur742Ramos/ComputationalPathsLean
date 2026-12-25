/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Bicategory

/-!
# Groupoid-enriched categories of computational paths

This module packages bicategories with invertible 2-cells, the weak form of a category
enriched over groupoids: composition of 1-cells is associative and unital up to the
associator and the unitors.  The laws of composition come from `WeakBicategory`, and the
structure adds the inverses of 2-cells.

Computational paths form such a category (`pathGroupoidEnriched`).  Its 2-cells are
rewrite equalities truncated to propositions (`RwEqProp`), so all laws on 2-cells hold
there by proof irrelevance.  The laws are not automatic in general: a commutative monoid is a bicategory
with one object and one 1-cell (`twoFoldDeloopingBicategory`), and it underlies a
groupoid-enriched category exactly when all its elements have inverses
(`twoFoldDelooping_groupoidEnriched_iff`).  So the integers under addition give one and the
natural numbers do not.  A weak 2-groupoid gives one by forgetting the inverses of 1-cells.
-/

namespace ComputationalPaths
namespace Path

universe u v w

/-! ## Groupoid-enriched categories -/

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- A category weakly enriched over groupoids: a bicategory whose 2-cells are invertible.
Associativity, units and interchange are fields of `WeakBicategory`. -/
structure GroupoidEnrichedCategory.{u_1, u_2} (Obj : Type u)
    extends WeakBicategory.{_, u_1, u_2} (Obj := Obj) where
  /-- Inversion of 2-cells in each hom-groupoid. -/
  inv₂ :
    ∀ {a b : Obj} {f g : Hom a b}, TwoCell f g → TwoCell g f
  /-- Left inverse for vertical composition. -/
  vcomp_left_inv :
    ∀ {a b : Obj} {f g : Hom a b} (η : TwoCell f g),
      vcomp (inv₂ η) η = id₂ g
  /-- Right inverse for vertical composition. -/
  vcomp_right_inv :
    ∀ {a b : Obj} {f g : Hom a b} (η : TwoCell f g),
      vcomp η (inv₂ η) = id₂ f

/-- A weak 2-groupoid is in particular a groupoid-enriched category: forget the inverses
of 1-cells. -/
def _root_.ComputationalPaths.Path.WeakTwoGroupoid.toGroupoidEnrichedCategory.{u_1, u_2}
    {Obj : Type u} (G : WeakTwoGroupoid.{u, u_1, u_2} Obj) :
    GroupoidEnrichedCategory.{u, u_1, u_2} Obj where
  toWeakBicategory := G.toWeakBicategory
  inv₂ := G.inv₂
  vcomp_left_inv := G.vcomp_left_inv
  vcomp_right_inv := G.vcomp_right_inv

/-! ## The path category enriched over groupoids -/

section PathEnriched

/-- The groupoid-enriched category of computational paths on a type `A`. -/
noncomputable def pathGroupoidEnriched (A : Type u) : GroupoidEnrichedCategory (Obj := A) where
  toWeakBicategory := weakBicategory A
  inv₂ := fun {_a _b} {_f _g} ⟨η⟩ => ⟨η.symm⟩
  vcomp_left_inv := by
    intro a b f g η
    apply Subsingleton.elim
  vcomp_right_inv := by
    intro a b f g η
    apply Subsingleton.elim

/-! ## Associativity of composition -/

/-- Composition in the enriched path groupoid is associative as a path equality. -/
noncomputable def pathGroupoidEnriched_assoc (A : Type u) {a b c d : A}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path
      ((pathGroupoidEnriched A).comp ((pathGroupoidEnriched A).comp p q) r)
      ((pathGroupoidEnriched A).comp p ((pathGroupoidEnriched A).comp q r)) := by
  refine Path.stepChain ?_
  simp [pathGroupoidEnriched, weakBicategory]

end PathEnriched

/-! ## When a commutative monoid is groupoid-enriched -/

section Delooping

variable {M : Type v} {mul : M → M → M} {one : M}

/-- The one-object bicategory of a commutative monoid underlies a groupoid-enriched category
exactly when every element of the monoid has an inverse. -/
theorem twoFoldDelooping_groupoidEnriched_iff
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (one_mul : ∀ x, mul one x = x) (mul_one : ∀ x, mul x one = x)
    (comm : ∀ x y, mul x y = mul y x) :
    (∃ G : GroupoidEnrichedCategory Unit,
        G.toWeakBicategory =
          twoFoldDeloopingBicategory M mul one assoc one_mul mul_one comm) ↔
      ∀ x : M, ∃ y : M, mul x y = one := by
  constructor
  · rintro ⟨⟨B, inv, _, right_inv⟩, hB⟩ x
    change B = _ at hB
    subst hB
    exact ⟨inv (a := ()) (b := ()) (f := ()) (g := ()) x,
      right_inv (a := ()) (b := ()) (f := ()) (g := ()) x⟩
  · intro h
    let inv : M → M := fun x => Classical.choose (h x)
    have hinv : ∀ x, mul x (inv x) = one := fun x => Classical.choose_spec (h x)
    exact ⟨{ toWeakBicategory :=
               twoFoldDeloopingBicategory M mul one assoc one_mul mul_one comm
             inv₂ := fun η => inv η
             vcomp_left_inv := fun η => (comm (inv η) η).trans (hinv η)
             vcomp_right_inv := fun η => hinv η }, rfl⟩

/-- The integers under addition give a groupoid-enriched category. -/
example : ∃ G : GroupoidEnrichedCategory Unit,
    G.toWeakBicategory = twoFoldDeloopingBicategory Int (· + ·) 0 Int.add_assoc
      Int.zero_add Int.add_zero Int.add_comm :=
  (twoFoldDelooping_groupoidEnriched_iff Int.add_assoc Int.zero_add Int.add_zero
    Int.add_comm).2 fun x => ⟨-x, Int.add_right_neg x⟩

/-- The natural numbers under addition don't: `1` has no inverse. -/
example : ¬ ∃ G : GroupoidEnrichedCategory Unit,
    G.toWeakBicategory = twoFoldDeloopingBicategory Nat (· + ·) 0 Nat.add_assoc
      Nat.zero_add Nat.add_zero Nat.add_comm := by
  rw [twoFoldDelooping_groupoidEnriched_iff Nat.add_assoc Nat.zero_add Nat.add_zero
    Nat.add_comm]
  intro h
  obtain ⟨y, hy⟩ := h 1
  omega

end Delooping

end Path
end ComputationalPaths
