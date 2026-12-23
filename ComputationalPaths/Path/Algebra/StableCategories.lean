/-
# Stable Categories with Path-valued Structure

This module adds to `ComputationalPaths.Path.Homotopy.StableCategory` a suspension with paths for
its laws, exact triangles with paths, parts of the data of a Verdier quotient, and rewrite steps.

## Key Results

- `StableStep`: inductive rewrite steps for stable category identities
- `StableSuspension`: suspension functor with Path-valued data
- `ExactTrianglePath`: exact triangles with Path witnesses
- `OctahedralPath`: the composite of two maps is the first map of a distinguished triangle.  The
  octahedral axiom itself is `OctahedralAxiom`, which every `TriangulatedCategory` satisfies.
- `VerdierData`: a map on objects that is constant on a class of objects.  The Verdier quotient, its
  morphisms and its universal property are not constructed.
- `StableInfinityData`: stable infinity-category skeleton

## References

- Neeman, *Triangulated Categories*
- Hovey–Palmieri–Strickland, *Axiomatic Stable Homotopy Theory*
- Verdier, *Des catégories dérivées des catégories abéliennes*
-/

import ComputationalPaths.Path.Homotopy.StableCategory
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace StableCategories

open Homotopy.StableCategory

universe u

/-! ## Stable step relation -/

/-- Atomic rewrite steps for stable category identities. -/
inductive StableStep : {A : Type u} → {a b : A} → Path a b → Path a b → Type u
  | susp_refl {A : Type u} (a : A) :
      StableStep (Path.refl a) (Path.refl a)
  | susp_symm_refl {A : Type u} (a : A) :
      StableStep (Path.symm (Path.refl a)) (Path.refl a)
  | susp_trans_refl {A : Type u} (a : A) :
      StableStep (Path.trans (Path.refl a) (Path.refl a)) (Path.refl a)
  | triangle_rotate {A : Type u} {a b : A} (p : Path a b) :
      StableStep p p
  | exact_compose {A : Type u} {a b : A} (p : Path a b) :
      StableStep p p

/-! ## Suspension with Path witnesses -/

/-- A suspension functor with Path-valued naturality. -/
structure StableSuspension (C : PreAdditiveCategory) where
  /-- The underlying shift functor. -/
  shift : ShiftFunctor C
  /-- Path witness for shift of identity. -/
  shift_id_path : ∀ X : C.Obj,
    Path (shift.shiftHom (C.id X)) (C.id (shift.shiftObj X))
  /-- Path witness for shift of composition. -/
  shift_comp_path : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    Path (shift.shiftHom (C.comp f g))
         (C.comp (shift.shiftHom f) (shift.shiftHom g))

/-- Build a StableSuspension from a ShiftFunctor. -/
noncomputable def StableSuspension.ofShift (C : PreAdditiveCategory)
    (T : ShiftFunctor C) : StableSuspension C where
  shift := T
  shift_id_path := fun X => Path.stepChain (T.shift_id X)
  shift_comp_path := fun f g => Path.stepChain (T.shift_comp f g)

/-! ## Desuspension -/

/-- Maps on objects and on morphisms, with the unit and the counit that a right adjoint of the
suspension has.  The laws of a functor, naturality and the triangle identities are not recorded. -/
structure Desuspension (C : PreAdditiveCategory) (S : StableSuspension C) where
  /-- Desuspension on objects. -/
  desuspObj : C.Obj → C.Obj
  /-- Desuspension on morphisms. -/
  desuspHom : ∀ {X Y : C.Obj}, C.Hom X Y →
    C.Hom (desuspObj X) (desuspObj Y)
  /-- Unit: id → Ω ∘ Σ. -/
  unit : ∀ X : C.Obj, C.Hom X (desuspObj (S.shift.shiftObj X))
  /-- Counit: Σ ∘ Ω → id. -/
  counit : ∀ X : C.Obj, C.Hom (S.shift.shiftObj (desuspObj X)) X

/-! ## Exact triangles with Path witnesses -/

/-- An exact triangle with Path witnesses for the compositions. -/
structure ExactTrianglePath (C : PreAdditiveCategory)
    (T : ShiftFunctor C) where
  /-- The underlying triangle. -/
  tri : Triangle C T
  /-- Path witness: g ∘ f = 0. -/
  gf_zero_path : Path (C.comp tri.f tri.g) (C.zero tri.X tri.Z)
  /-- Path witness: h ∘ g = 0. -/
  hg_zero_path : Path (C.comp tri.g tri.h) (C.zero tri.Y (T.shiftObj tri.X))

/-- Build an ExactTrianglePath from an ExactTriangle. -/
noncomputable def ExactTrianglePath.ofExact {C : PreAdditiveCategory}
    {T : ShiftFunctor C} (Tr : Triangle C T)
    (ex : ExactTriangle Tr) : ExactTrianglePath C T where
  tri := Tr
  gf_zero_path := Path.stepChain ex.gf_zero
  hg_zero_path := Path.stepChain ex.hg_zero

/-! ## Octahedral axiom as Path -/

/-- Part of the octahedral axiom: the composite of the first maps of two distinguished triangles is
the first map of a third.  The maps between the third objects and their triangle are not recorded
here; they are in `OctahedralAxiom`, which is one of the axioms of `TriangulatedCategory`. -/
structure OctahedralPath (TC : TriangulatedCategory) where
  /-- A distinguished triangle from the source of the first map to the target of the second. -/
  octahedral :
    ∀ {X Y Z : TC.cat.Obj}
      (_f : TC.cat.Hom X Y) (_g : TC.cat.Hom Y Z)
      (Tf : Triangle TC.cat TC.shift)
      (_ : TC.distinguished Tf) (_ : Tf.X = X) (_ : Tf.Y = Y)
      (Tg : Triangle TC.cat TC.shift)
      (_ : TC.distinguished Tg) (_ : Tg.X = Y) (_ : Tg.Y = Z),
    ∃ (Tgf : Triangle TC.cat TC.shift),
      TC.distinguished Tgf ∧ Tgf.X = X ∧ Tgf.Y = Z

/-- This part of the axiom follows from `tr2_complete`. -/
noncomputable def trivialOctahedral (TC : TriangulatedCategory) :
    OctahedralPath TC where
  octahedral := fun f g _Tf _ _hX _hY _Tg _ _ _ =>
    let ⟨Z', g', h', dist⟩ := TC.tr2_complete (TC.cat.comp f g)
    ⟨⟨_, _, Z', TC.cat.comp f g, g', h'⟩, dist, rfl, rfl⟩

/-! ## Verdier quotient data -/

/-- A class of objects that is closed under the shift and contains the zero objects.  A thick
subcategory is also closed under the inverse shift, isomorphisms, third objects of distinguished
triangles and direct summands; these conditions are not recorded. -/
structure ThickSubcategory (TC : TriangulatedCategory) where
  /-- Membership predicate on objects. -/
  mem : TC.cat.Obj → Prop
  /-- Closed under shift. -/
  shift_closed : ∀ X, mem X → mem (TC.shift.shiftObj X)
  /-- Contains zero (if it exists). -/
  zero_mem : ∀ (Z : ZeroObject TC.cat), mem Z.zero

/-- A map on objects that sends all objects of the subcategory to one value.  This is not the
Verdier quotient: it has no morphisms here, and in the usual construction the objects of the
subcategory become isomorphic to zero, not equal. -/
structure VerdierData (TC : TriangulatedCategory) where
  /-- The class of objects to quotient by. -/
  sub : ThickSubcategory TC
  /-- The values of the map. -/
  quotObj : Type u
  /-- Projection on objects. -/
  proj : TC.cat.Obj → quotObj
  /-- Objects in the subcategory have the same value. -/
  proj_eq : ∀ X, sub.mem X → ∀ Y, sub.mem Y → proj X = proj Y

/-- A triangulated category with a class of objects and `VerdierData` for which the objects of the
class are exactly those with the same value as one of its members.  The functors of a localization
sequence are not recorded. -/
structure LocalizationSequence.{u_1, u_2} where
  /-- The ambient triangulated category. -/
  ambient : TriangulatedCategory.{u_1}
  /-- The subcategory. -/
  sub : ThickSubcategory ambient
  /-- The map on objects.  Its own class `verdier.sub` is not required to be `sub`. -/
  verdier : VerdierData.{u_2, _} ambient
  /-- An object with the same value as an object of `sub` is in `sub`. -/
  kernel_eq : ∀ X : ambient.cat.Obj,
    sub.mem X ↔ ∃ Y, sub.mem Y ∧ verdier.proj X = verdier.proj Y

/-! ## Stable infinity-category skeleton -/

/-- Skeleton data for a stable ∞-category. -/
structure StableInfinityData where
  /-- Objects. -/
  Obj : Type u
  /-- Mapping spaces (as types). -/
  Map : Obj → Obj → Type u
  /-- Suspension equivalence. -/
  susp : Obj → Obj
  /-- Loop equivalence (desuspension). -/
  loop : Obj → Obj
  /-- Suspension-loop adjunction on objects. -/
  susp_loop : ∀ X, Path (loop (susp X)) X
  /-- Loop-suspension adjunction on objects. -/
  loop_susp : ∀ X, Path (susp (loop X)) X
  /-- Exact triangles. -/
  fiber_seq : Obj → Obj → Obj → Prop

/-- The trivial stable ∞-category data on any type. -/
noncomputable def trivialStableInfinity (A : Type u) : StableInfinityData.{u} where
  Obj := A
  Map := fun _ _ => PUnit
  susp := id
  loop := id
  susp_loop := fun X => Path.refl X
  loop_susp := fun X => Path.refl X
  fiber_seq := fun _ _ _ => True

/-! ## RwEq lemmas -/

noncomputable def stableStep_rweq {A : Type u} {a b : A} {p q : Path a b}
    (h : StableStep p q) : RwEq p q := by
  cases h with
  | susp_refl => exact RwEq.refl _
  | susp_symm_refl => exact rweq_of_rw (rw_of_step (Step.symm_refl _))
  | susp_trans_refl => exact rweq_of_rw (rw_of_step (Step.trans_refl_left _))
  | triangle_rotate => exact RwEq.refl _
  | exact_compose => exact RwEq.refl _

theorem stableStep_toEq {A : Type u} {a b : A} {p q : Path a b}
    (h : StableStep p q) : p.toEq = q.toEq :=
  rweq_toEq (stableStep_rweq h)

end StableCategories
end Algebra
end Path
end ComputationalPaths
