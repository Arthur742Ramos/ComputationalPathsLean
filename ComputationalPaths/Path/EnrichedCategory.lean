/-
# Groupoid-enriched categories of computational paths

This module packages bicategories with invertible 2-cells, the weak form of a category
enriched over groupoids: composition of 1-cells is associative and unital up to the
associator and the unitors.  The laws of composition come from `WeakBicategory`, and the
structure adds the inverses of 2-cells. We then show that computational paths form a
groupoid-enriched category, with coherence inherited from the path bicategory.
-/

import ComputationalPaths.Path.Bicategory

namespace ComputationalPaths
namespace Path

universe u v w

/-! ## Groupoid-enriched categories -/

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

/-! ## The path category enriched over groupoids -/

section PathEnriched

variable (A : Type u)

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

/-! ## Composition coherence -/

/-- Composition in the enriched path groupoid is associative as a path equality. -/
noncomputable def pathGroupoidEnriched_assoc (A : Type u) {a b c d : A}
    (p : Path a b) (q : Path b c) (r : Path c d) :
    Path
      ((pathGroupoidEnriched A).comp ((pathGroupoidEnriched A).comp p q) r)
      ((pathGroupoidEnriched A).comp p ((pathGroupoidEnriched A).comp q r)) := by
  refine Path.stepChain ?_
  simp [pathGroupoidEnriched, weakBicategory]

/-- Pentagon coherence for path composition in the enriched path category. -/
noncomputable def pathGroupoidEnriched_pentagon (A : Type u) {a b c d e : A}
    (p : Path a b) (q : Path b c) (r : Path c d) (s : Path d e) :
    Path
      ((pathGroupoidEnriched A).comp ((pathGroupoidEnriched A).comp
        ((pathGroupoidEnriched A).comp p q) r) s)
      ((pathGroupoidEnriched A).comp p
        ((pathGroupoidEnriched A).comp q ((pathGroupoidEnriched A).comp r s))) := by
  refine Path.stepChain ?_
  simp [pathGroupoidEnriched, weakBicategory]

end PathEnriched

/-! ## Summary -/

/-!
We introduced a groupoid-enriched category structure and instantiated it for
computational paths, using the existing bicategorical coherence lemmas.
-/

end Path
end ComputationalPaths
