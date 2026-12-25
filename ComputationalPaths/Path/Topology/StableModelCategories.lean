/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.ModelCategory
import ComputationalPaths.Path.Homotopy.StableCategory
import ComputationalPaths.Path.Rewrite.Rw
import Mathlib.Data.Int.Order.Basic

/-!
# Triangles in categories with a shift

The part of the theory of stable model categories that can be stated with composites only: triangles
`X → Y → Z → ΣX`, cones, rotation, and the octahedral axiom.

## Main results

- `ExactTriangleData.rotate`: the rotation of a triangle with trivial composites has trivial
  composites
- `ExactTriangleData.ofIso`: so has every isomorphic triangle
- `OctahedralData.fourth`: in the octahedral axiom the cones themselves form a triangle with trivial
  composites
- `triangulatedFromStable`: cones, rotation and isomorphisms for a stable model category
- `StableEquivData.map_composite_zero`: a functor that preserves zero maps preserves trivial
  composites
- `mulCategory`: the integers under multiplication, as a category with one object.
  `mul_composites_iff` says which triples are triangles with trivial composites, and
  `mulStable` shows that the axioms can be satisfied
- `mulTriangleIso_f`: an isomorphism of triangles there has `1` or `-1` as its first map
- `ones_not_octahedral`: maps of cones there that commute with the triangles but are not octahedral
- `not_all_distinguished`: calling every triangle distinguished is not a triangulation there

## What "exact" means here

A distinguished triangle in topology is one that comes from a cofiber sequence. The condition here
is that the three composites of neighbouring maps are zero, which is necessary and not sufficient.
The octahedral axiom is stated for chosen cones, and its fourth triangle is exact in this sense
only.

## References

- Hovey, "Model Categories", Chapter 7
- Neeman, "Triangulated Categories"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace StableModelCategories

open Homotopy.StableCategory

universe u

/-! ## The shift -/

/-- A shift functor with an inverse on objects, and its laws as paths. -/
structure StableShiftData (C : PreAdditiveCategory) where
  /-- Underlying shift functor. -/
  shift : ShiftFunctor C
  /-- The shift preserves identities. -/
  shift_id_path : ∀ X : C.Obj,
    Path (shift.shiftHom (C.id X)) (C.id (shift.shiftObj X))
  /-- The shift preserves composition. -/
  shift_comp_path : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    Path (shift.shiftHom (C.comp f g))
         (C.comp (shift.shiftHom f) (shift.shiftHom g))
  /-- Inverse shift on objects. -/
  unshift : C.Obj → C.Obj
  /-- Shifting after the inverse shift. -/
  shift_unshift : ∀ X : C.Obj,
    Path (shift.shiftObj (unshift X)) X
  /-- The inverse shift after shifting. -/
  unshift_shift : ∀ X : C.Obj,
    Path (unshift (shift.shiftObj X)) X

/-- The data from a shift functor and an inverse on objects. -/
noncomputable def StableShiftData.ofShift (C : PreAdditiveCategory)
    (T : ShiftFunctor C)
    (unshift : C.Obj → C.Obj)
    (shift_unshift : ∀ X : C.Obj, Path (T.shiftObj (unshift X)) X)
    (unshift_shift : ∀ X : C.Obj, Path (unshift (T.shiftObj X)) X) :
    StableShiftData C where
  shift := T
  shift_id_path := fun X => Path.stepChain (T.shift_id X)
  shift_comp_path := fun f g => Path.stepChain (T.shift_comp f g)
  unshift := unshift
  shift_unshift := shift_unshift
  unshift_shift := unshift_shift

/-- How zero maps and negatives behave under composition and shift. These laws hold in every
preadditive category with a shift: see `zeroLaws`. -/
structure ZeroLaws (C : PreAdditiveCategory) (S : StableShiftData C) : Prop where
  /-- Zero before a map. -/
  zero_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z), C.comp (C.zero X Y) g = C.zero X Z
  /-- Zero after a map. -/
  comp_zero : ∀ {X Y Z : C.Obj} (f : C.Hom X Y), C.comp f (C.zero Y Z) = C.zero X Z
  /-- A negative in the first place. -/
  neg_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    C.comp (C.neg f) g = C.neg (C.comp f g)
  /-- A negative in the second place. -/
  comp_neg : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    C.comp f (C.neg g) = C.neg (C.comp f g)
  /-- The negative of zero. -/
  neg_zero : ∀ X Y : C.Obj, C.neg (C.zero X Y) = C.zero X Y
  /-- The shift of zero. -/
  shift_zero : ∀ X Y : C.Obj,
    S.shift.shiftHom (C.zero X Y) = C.zero (S.shift.shiftObj X) (S.shift.shiftObj Y)

/-- The laws for zero follow from the additivity of composition and of the shift. -/
theorem zeroLaws (C : PreAdditiveCategory) (S : StableShiftData C) : ZeroLaws C S where
  zero_comp := PreAdditiveCategory.zero_comp
  comp_zero := PreAdditiveCategory.comp_zero
  neg_comp := PreAdditiveCategory.neg_comp
  comp_neg := PreAdditiveCategory.comp_neg
  neg_zero := PreAdditiveCategory.neg_zero
  shift_zero := S.shift.shift_zero

/-! ## Triangles with trivial composites -/

variable {C : PreAdditiveCategory} {S : StableShiftData C}

/-- The three composites of neighbouring maps are zero. -/
def HasZeroComposites (T : Triangle C S.shift) : Prop :=
  C.comp T.f T.g = C.zero T.X T.Z ∧
    C.comp T.g T.h = C.zero T.Y (S.shift.shiftObj T.X) ∧
    C.comp T.h (S.shift.shiftHom T.f) = C.zero T.Z (S.shift.shiftObj T.Y)

/-- A triangle with paths from its composites to zero. -/
structure ExactTriangleData (C : PreAdditiveCategory)
    (S : StableShiftData C) where
  /-- The underlying triangle. -/
  triangle : Triangle C S.shift
  /-- The composite at `Y`. -/
  gf_zero_path : Path (C.comp triangle.f triangle.g)
                       (C.zero triangle.X triangle.Z)
  /-- The composite at `Z`. -/
  hg_zero_path : Path (C.comp triangle.g triangle.h)
                       (C.zero triangle.Y (S.shift.shiftObj triangle.X))
  /-- The composite at `ΣX`. -/
  fh_zero_path : Path (C.comp triangle.h (S.shift.shiftHom triangle.f))
                       (C.zero triangle.Z (S.shift.shiftObj triangle.Y))

/-- The paths from the equations. -/
noncomputable def ExactTriangleData.ofZeroComposites
    (T : Triangle C S.shift) (h : HasZeroComposites T) : ExactTriangleData C S where
  triangle := T
  gf_zero_path := Path.stepChain h.1
  hg_zero_path := Path.stepChain h.2.1
  fh_zero_path := Path.stepChain h.2.2

/-- The equations from the paths. -/
theorem ExactTriangleData.zeroComposites (E : ExactTriangleData C S) :
    HasZeroComposites E.triangle :=
  ⟨E.gf_zero_path.toEq, E.hg_zero_path.toEq, E.fh_zero_path.toEq⟩

/-! ## Rotation -/

/-- The triangle `Y → Z → ΣX → ΣY`, with a sign in the last map. -/
noncomputable def rotateTriangle (T : Triangle C S.shift) : Triangle C S.shift where
  X := T.Y
  Y := T.Z
  Z := S.shift.shiftObj T.X
  f := T.g
  g := T.h
  h := C.neg (S.shift.shiftHom T.f)

/-- Rotation keeps the composites zero. -/
theorem HasZeroComposites.rotate (L : ZeroLaws C S) {T : Triangle C S.shift}
    (h : HasZeroComposites T) : HasZeroComposites (rotateTriangle T) := by
  refine ⟨h.2.1, ?_, ?_⟩
  · show C.comp T.h (C.neg (S.shift.shiftHom T.f)) = _
    rw [L.comp_neg, h.2.2, L.neg_zero]
    rfl
  · show C.comp (C.neg (S.shift.shiftHom T.f)) (S.shift.shiftHom T.g) = _
    rw [L.neg_comp, ← (S.shift_comp_path T.f T.g).toEq, h.1, L.shift_zero, L.neg_zero]
    rfl

/-- The rotation of a triangle with its paths. -/
noncomputable def ExactTriangleData.rotate (L : ZeroLaws C S) (E : ExactTriangleData C S) :
    ExactTriangleData C S :=
  ExactTriangleData.ofZeroComposites (rotateTriangle E.triangle) (E.zeroComposites.rotate L)

/-! ## Isomorphisms of triangles -/

/-- A morphism of triangles whose three maps have two-sided inverses. -/
structure TriangleIso (T₁ T₂ : Triangle C S.shift) extends TriangleMorphism T₁ T₂ where
  /-- Inverse of the first map. -/
  f_inv : C.Hom T₂.X T₁.X
  /-- Inverse of the second map. -/
  g_inv : C.Hom T₂.Y T₁.Y
  /-- Inverse of the third map. -/
  h_inv : C.Hom T₂.Z T₁.Z
  /-- The inverse of the first map, then the first map. -/
  f_inv_f : C.comp f_inv f_map = C.id T₂.X
  /-- The inverse of the second map, then the second map. -/
  g_inv_g : C.comp g_inv g_map = C.id T₂.Y
  /-- The inverse of the third map, then the third map. -/
  h_inv_h : C.comp h_inv h_map = C.id T₂.Z
  /-- The first map, then its inverse. -/
  f_f_inv : C.comp f_map f_inv = C.id T₁.X
  /-- The second map, then its inverse. -/
  g_g_inv : C.comp g_map g_inv = C.id T₁.Y
  /-- The third map, then its inverse. -/
  h_h_inv : C.comp h_map h_inv = C.id T₁.Z

/-- The identity isomorphism. -/
noncomputable def TriangleIso.refl (T : Triangle C S.shift) : TriangleIso T T where
  toTriangleMorphism := TriangleMorphism.id T
  f_inv := C.id T.X
  g_inv := C.id T.Y
  h_inv := C.id T.Z
  f_inv_f := C.id_comp _
  g_inv_g := C.id_comp _
  h_inv_h := C.id_comp _
  f_f_inv := C.id_comp _
  g_g_inv := C.id_comp _
  h_h_inv := C.id_comp _

/-- Its underlying morphism is an isomorphism in the sense of `TriangleMorphism.IsIso`. -/
theorem TriangleIso.isIso {T₁ T₂ : Triangle C S.shift} (i : TriangleIso T₁ T₂) :
    i.toTriangleMorphism.IsIso :=
  ⟨⟨i.f_inv, i.f_f_inv, i.f_inv_f⟩, ⟨i.g_inv, i.g_g_inv, i.g_inv_g⟩,
    ⟨i.h_inv, i.h_h_inv, i.h_inv_h⟩⟩

/-- If `a` is invertible on the left by `i`, a square determines its other side. -/
private theorem square_solve {X X' Y Y' : C.Obj} {i : C.Hom X' X} {a : C.Hom X X'}
    {b : C.Hom Y Y'} {f : C.Hom X Y} {f' : C.Hom X' Y'} (hi : C.comp i a = C.id X')
    (h : C.comp f b = C.comp a f') : f' = C.comp i (C.comp f b) := by
  rw [h, ← C.assoc, hi, C.id_comp]

/-- A triangle that is isomorphic to one with zero composites has zero composites. -/
theorem HasZeroComposites.of_iso (L : ZeroLaws C S) {T₁ T₂ : Triangle C S.shift}
    (h : HasZeroComposites T₁) (i : TriangleIso T₁ T₂) : HasZeroComposites T₂ := by
  have ef := square_solve i.f_inv_f i.comm_f
  have eg := square_solve i.g_inv_g i.comm_g
  have eh := square_solve i.h_inv_h i.comm_h
  refine ⟨?_, ?_, ?_⟩
  · rw [ef, C.assoc, C.assoc, ← i.comm_g, ← C.assoc T₁.f, h.1, L.zero_comp, L.comp_zero]
  · rw [eg, C.assoc, C.assoc, ← i.comm_h, ← C.assoc T₁.g, h.2.1, L.zero_comp, L.comp_zero]
  · rw [eh, C.assoc, C.assoc, ← (S.shift_comp_path _ _).toEq, ← i.comm_f,
      (S.shift_comp_path _ _).toEq, ← C.assoc T₁.h, h.2.2, L.zero_comp, L.comp_zero]

/-- The paths for a triangle that is isomorphic to a given one. -/
noncomputable def ExactTriangleData.ofIso (L : ZeroLaws C S) (E : ExactTriangleData C S)
    {T : Triangle C S.shift} (i : TriangleIso E.triangle T) : ExactTriangleData C S :=
  ExactTriangleData.ofZeroComposites T (E.zeroComposites.of_iso L i)

/-! ## Cones and the octahedral axiom -/

/-- A completion of a map to a triangle with zero composites. -/
structure Cone (S : StableShiftData C) {X Y : C.Obj} (f : C.Hom X Y) where
  /-- The third object. -/
  obj : C.Obj
  /-- The second map. -/
  incl : C.Hom Y obj
  /-- The third map. -/
  bdry : C.Hom obj (S.shift.shiftObj X)
  /-- The composites are zero. -/
  zero : HasZeroComposites (S := S)
    { X := X, Y := Y, Z := obj, f := f, g := incl, h := bdry }

/-- The octahedral axiom for composable maps `f` and `g` with cones: maps between the cones that
commute with the maps of the triangles and have composite zero. `OctahedralData.fourth` shows that
the cones then form a triangle with zero composites. -/
structure OctahedralData {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    (Cf : Cone S f) (Cg : Cone S g) (Cfg : Cone S (C.comp f g)) where
  /-- The map from the cone of `f` to the cone of the composite. -/
  u_map : C.Hom Cf.obj Cfg.obj
  /-- The map from the cone of the composite to the cone of `g`. -/
  v_map : C.Hom Cfg.obj Cg.obj
  /-- `u` and the second maps. -/
  u_incl : Path (C.comp Cf.incl u_map) (C.comp g Cfg.incl)
  /-- `u` and the third maps. -/
  u_bdry : Path (C.comp u_map Cfg.bdry) Cf.bdry
  /-- `v` and the second maps. -/
  v_incl : Path (C.comp Cfg.incl v_map) Cg.incl
  /-- `v` and the third maps. -/
  v_bdry : Path (C.comp v_map Cg.bdry) (C.comp Cfg.bdry (S.shift.shiftHom f))
  /-- `u` and then `v` is zero. The four squares don't imply this: see `ones_not_octahedral`. -/
  u_v : Path (C.comp u_map v_map) (C.zero Cf.obj Cg.obj)

/-- After the second map of the cone of `f`, the composite of `u` and `v` is zero. This follows from
the squares alone. -/
noncomputable def OctahedralData.incl_u_v {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    {Cf : Cone S f} {Cg : Cone S g} {Cfg : Cone S (C.comp f g)} (O : OctahedralData Cf Cg Cfg) :
    Path (C.comp Cf.incl (C.comp O.u_map O.v_map)) (C.zero Y Cg.obj) :=
  Path.stepChain (by
    rw [← C.assoc, O.u_incl.toEq, C.assoc, O.v_incl.toEq]
    exact Cg.zero.1)

/-- The fourth triangle of the octahedron, from the cone of `f` through the cone of the composite to
the cone of `g`. Its last map is the third map of the cone of `g`, then the shift of the second map
of the cone of `f`. -/
def OctahedralData.fourthTriangle {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    {Cf : Cone S f} {Cg : Cone S g} {Cfg : Cone S (C.comp f g)} (O : OctahedralData Cf Cg Cfg) :
    Triangle C S.shift where
  X := Cf.obj
  Y := Cfg.obj
  Z := Cg.obj
  f := O.u_map
  g := O.v_map
  h := C.comp Cg.bdry (S.shift.shiftHom Cf.incl)

/-- The composites of the fourth triangle are zero. -/
theorem OctahedralData.fourth (L : ZeroLaws C S) {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    {Cf : Cone S f} {Cg : Cone S g} {Cfg : Cone S (C.comp f g)} (O : OctahedralData Cf Cg Cfg) :
    HasZeroComposites O.fourthTriangle := by
  have hf : C.comp f Cf.incl = C.zero X Cf.obj := Cf.zero.1
  have hg : C.comp Cg.bdry (S.shift.shiftHom g) = C.zero _ _ := Cg.zero.2.2
  refine ⟨O.u_v.toEq, ?_, ?_⟩
  · show C.comp O.v_map (C.comp Cg.bdry (S.shift.shiftHom Cf.incl)) = C.zero _ _
    rw [← C.assoc, O.v_bdry.toEq, C.assoc, ← (S.shift_comp_path f Cf.incl).toEq, hf, L.shift_zero,
      L.comp_zero]
  · show C.comp (C.comp Cg.bdry (S.shift.shiftHom Cf.incl)) (S.shift.shiftHom O.u_map) = C.zero _ _
    rw [C.assoc, ← (S.shift_comp_path Cf.incl O.u_map).toEq, O.u_incl.toEq,
      (S.shift_comp_path g Cfg.incl).toEq, ← C.assoc, hg, L.zero_comp]

/-! ## Stable model categories -/

/-- A stable model category, as far as it is used here: a model structure on the paths between
objects, a shift, the laws for zero, a cone for each map, and the octahedral axiom for these
cones. -/
structure StableModelCatData (C : PreAdditiveCategory)
    extends ModelCategory C.Obj where
  /-- The shift. -/
  shiftData : StableShiftData C
  /-- The laws for zero. -/
  laws : ZeroLaws C shiftData
  /-- The cone of a map. -/
  cone : ∀ {X Y : C.Obj} (f : C.Hom X Y), Cone shiftData f
  /-- The octahedral axiom. -/
  octahedral : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    OctahedralData (cone f) (cone g) (cone (C.comp f g))

/-- Distinguished triangles: their composites are zero, every map is part of one, and they are
closed under rotation and isomorphism. -/
structure TriangulatedStructure (C : PreAdditiveCategory) (S : StableShiftData C) where
  /-- The distinguished triangles. -/
  distinguished : Triangle C S.shift → Prop
  /-- Their composites are zero. -/
  zeroComposites : ∀ T, distinguished T → HasZeroComposites T
  /-- Every map is the first map of a distinguished triangle. -/
  complete : ∀ {X Y : C.Obj} (f : C.Hom X Y), ∃ (Z : C.Obj) (g : C.Hom Y Z)
    (h : C.Hom Z (S.shift.shiftObj X)),
    distinguished { X := X, Y := Y, Z := Z, f := f, g := g, h := h }
  /-- Rotation. -/
  rot_dist : ∀ T, distinguished T → distinguished (rotateTriangle T)
  /-- Isomorphism. -/
  iso_dist : ∀ T₁ T₂, distinguished T₁ → TriangleIso T₁ T₂ → distinguished T₂

/-- The triangles with zero composites of a stable model category. -/
noncomputable def triangulatedFromStable
    (C : PreAdditiveCategory)
    (SM : StableModelCatData C) : TriangulatedStructure C SM.shiftData where
  distinguished := HasZeroComposites
  zeroComposites _ h := h
  complete f := ⟨(SM.cone f).obj, (SM.cone f).incl, (SM.cone f).bdry, (SM.cone f).zero⟩
  rot_dist _ h := h.rotate SM.laws
  iso_dist _ _ h i := h.of_iso SM.laws i

/-! ## Functors -/

/-- A functor between categories with a shift that preserves zero maps and commutes with the shift
on objects. -/
structure StableEquivData
    (C D : PreAdditiveCategory)
    (SM : StableModelCatData C)
    (SN : StableModelCatData D) where
  /-- Object map. -/
  obj : C.Obj → D.Obj
  /-- Morphism map. -/
  mapHom : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  /-- Identities. -/
  map_id : ∀ X : C.Obj, Path (mapHom (C.id X)) (D.id (obj X))
  /-- Composites. -/
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    Path (mapHom (C.comp f g)) (D.comp (mapHom f) (mapHom g))
  /-- Zero maps. -/
  map_zero : ∀ X Y : C.Obj, Path (mapHom (C.zero X Y)) (D.zero (obj X) (obj Y))
  /-- The shift. -/
  shift_comm : ∀ X : C.Obj,
    Path (obj (SM.shiftData.shift.shiftObj X))
         (SN.shiftData.shift.shiftObj (obj X))

/-- The identity functor. -/
noncomputable def stableEquivId
    (C : PreAdditiveCategory)
    (SM : StableModelCatData C) : StableEquivData C C SM SM where
  obj := id
  mapHom := id
  map_id := fun _X => Path.refl _
  map_comp := fun _f _g => Path.refl _
  map_zero := fun _ _ => Path.refl _
  shift_comm := fun _X => Path.refl _

/-- Two maps with zero composite go to maps with zero composite. -/
noncomputable def StableEquivData.map_composite_zero
    {C D : PreAdditiveCategory} {SM : StableModelCatData C} {SN : StableModelCatData D}
    (F : StableEquivData C D SM SN) {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    (h : Path (C.comp f g) (C.zero X Z)) :
    Path (D.comp (F.mapHom f) (F.mapHom g)) (D.zero (F.obj X) (F.obj Z)) :=
  Path.trans (Path.symm (F.map_comp f g))
    (Path.trans (Path.congrArg F.mapHom h) (F.map_zero X Z))

/-! ## The integers under multiplication -/

/-- The category with one object whose maps are the integers, with multiplication as
composition. -/
def mulCategory : PreAdditiveCategory.{0} where
  Obj := Unit
  Hom _ _ := Int
  id _ := (1 : Int)
  comp a b := (a * b : Int)
  add a b := (a + b : Int)
  zero _ _ := (0 : Int)
  neg a := (-a : Int)
  id_comp := Int.one_mul
  comp_id := Int.mul_one
  assoc := Int.mul_assoc
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add_cancel := Int.add_left_neg
  add_comp := Int.add_mul
  comp_add := Int.mul_add

/-- The identity as a shift. -/
noncomputable def mulShift : StableShiftData mulCategory where
  shift := ShiftFunctor.identity mulCategory
  shift_id_path _ := Path.refl _
  shift_comp_path _ _ := Path.refl _
  unshift X := X
  shift_unshift _ := Path.refl _
  unshift_shift _ := Path.refl _

theorem mulLaws : ZeroLaws mulCategory mulShift := zeroLaws _ _

/-- The triangle with maps `a`, `b` and `c`. -/
def mulTriangle (a b c : Int) : Triangle mulCategory mulShift.shift where
  X := ()
  Y := ()
  Z := ()
  f := a
  g := b
  h := c

/-- Its composites are zero exactly if the three products are. -/
theorem mul_composites_iff (a b c : Int) :
    HasZeroComposites (mulTriangle a b c) ↔ a * b = 0 ∧ b * c = 0 ∧ c * a = 0 := Iff.rfl

/-- At most one of the three maps is not zero. -/
theorem mul_composites_ne {a b c : Int} (h : HasZeroComposites (mulTriangle a b c)) (ha : a ≠ 0) :
    b = 0 ∧ c = 0 :=
  ⟨(Int.mul_eq_zero.1 ((mul_composites_iff a b c).1 h).1).resolve_left ha,
    (Int.mul_eq_zero.1 ((mul_composites_iff a b c).1 h).2.2).resolve_right ha⟩

/-- Multiplication by two and by three don't form a triangle, whatever the third map. -/
theorem two_three_not_triangle (c : Int) : ¬ HasZeroComposites (mulTriangle 2 3 c) := fun h =>
  absurd (mul_composites_ne h (by decide)).1 (by decide)

/-- The first map of an isomorphism of triangles is `1` or `-1`. In particular multiplication by two
is not part of one. -/
theorem mulTriangleIso_f {T₁ T₂ : Triangle mulCategory mulShift.shift} (i : TriangleIso T₁ T₂) :
    i.f_map = (1 : Int) ∨ i.f_map = (-1 : Int) := by
  have h : Int.natAbs i.f_map * Int.natAbs i.f_inv = 1 :=
    (Int.natAbs_mul i.f_map i.f_inv).symm.trans (_root_.congrArg Int.natAbs i.f_f_inv)
  have e := Int.natAbs_eq i.f_map
  rw [Nat.eq_one_of_mul_eq_one_right h] at e
  exact e

/-- No triangulation makes every triangle distinguished. -/
theorem not_all_distinguished (T : TriangulatedStructure mulCategory mulShift) :
    ¬ ∀ t, T.distinguished t := fun h =>
  two_three_not_triangle 0 (T.zeroComposites _ (h (mulTriangle 2 3 0)))

/-- One for the zero map, and zero for the others. -/
def zeroTest (a : Int) : Int := if a = 0 then 1 else 0

theorem mul_zeroTest (a : Int) : a * zeroTest a = 0 := by
  unfold zeroTest
  split
  · next h => rw [h, Int.zero_mul]
  · exact Int.mul_zero a

theorem zeroTest_mul (a b : Int) : zeroTest a * zeroTest (a * b) = zeroTest a := by
  unfold zeroTest
  split
  · next h => rw [h, Int.zero_mul, if_pos rfl, Int.mul_one]
  · exact Int.zero_mul _

theorem mul_zeroTest_mul (a b : Int) : zeroTest a * b = b * zeroTest (a * b) := by
  by_cases ha : a = 0
  · rw [ha, Int.zero_mul]
    exact Int.mul_comm _ _
  · by_cases hb : b = 0
    · rw [hb, Int.mul_zero, Int.zero_mul]
    · rw [show zeroTest a = 0 from if_neg ha,
        show zeroTest (a * b) = 0 from if_neg fun h => (Int.mul_eq_zero.1 h).elim ha hb,
        Int.zero_mul, Int.mul_zero]

theorem zeroTest_mul_mul (a b : Int) : zeroTest (a * b) * zeroTest b = zeroTest b := by
  rw [Int.mul_comm a b, Int.mul_comm, zeroTest_mul]

/-- The cone of `a` in `mulCategory`. -/
def mulCone (a : Int) : Cone (C := mulCategory) mulShift (X := ()) (Y := ()) a where
  obj := ()
  incl := zeroTest a
  bdry := (0 : Int)
  zero := ⟨mul_zeroTest a, Int.mul_zero _, Int.zero_mul _⟩

/-- For the cones of `1`, `1` and their product, the maps `1` and `1` between the cones satisfy the
four squares of the octahedral axiom. -/
theorem ones_squares :
    let c := mulCone 1
    let d := mulCone (1 * 1)
    mulCategory.comp c.incl (1 : Int) = mulCategory.comp (1 : Int) d.incl ∧
      mulCategory.comp (1 : Int) d.bdry = c.bdry ∧
      mulCategory.comp d.incl (1 : Int) = c.incl ∧
      mulCategory.comp (1 : Int) c.bdry =
        mulCategory.comp d.bdry (mulShift.shift.shiftHom (X := ()) (Y := ()) (1 : Int)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- They are not octahedral, because their composite is not zero. -/
theorem ones_not_octahedral :
    ¬ ∃ O : OctahedralData (C := mulCategory) (f := (1 : Int)) (g := (1 : Int))
        (mulCone 1) (mulCone 1) (mulCone (1 * 1)),
      O.u_map = (1 : Int) ∧ O.v_map = (1 : Int) := by
  rintro ⟨O, hu, hv⟩
  have h : mulCategory.comp O.u_map O.v_map = (0 : Int) := O.u_v.toEq
  rw [hu, hv] at h
  exact absurd (show (1 * 1 : Int) = 0 from h) (by decide)

/-- The integers satisfy the axioms, so the definitions are not empty. -/
noncomputable def mulStable : StableModelCatData mulCategory where
  comp := Path.trans
  id := Path.refl _
  assoc p q r := rw_of_step (Step.trans_assoc p q r)
  left_id p := rw_of_step (Step.trans_refl_left p)
  right_id p := rw_of_step (Step.trans_refl_right p)
  weq _ := True
  fib _ := True
  cof _ := True
  weq_comp _ _ _ _ := trivial
  weq_cancel_left _ _ _ _ := trivial
  weq_cancel_right _ _ _ _ := trivial
  weq_retract _ _ _ _ := trivial
  fib_retract _ _ _ _ := trivial
  cof_retract _ _ _ _ := trivial
  cof_lifts i p _ _ _ := path_liftsAgainst Unit i p
  triv_cof_lifts i p _ _ _ := path_liftsAgainst Unit i p
  factorization_cof_triv_fib p :=
    ⟨_, Path.refl _, p, trivial, trivial, trivial, rw_of_step (Step.trans_refl_left p)⟩
  factorization_triv_cof_fib p :=
    ⟨_, Path.refl _, p, trivial, trivial, trivial, rw_of_step (Step.trans_refl_left p)⟩
  shiftData := mulShift
  laws := mulLaws
  cone a := mulCone a
  octahedral a b :=
    { u_map := b
      v_map := zeroTest b
      u_incl := Path.stepChain (mul_zeroTest_mul a b)
      u_bdry := Path.stepChain (Int.mul_zero b)
      v_incl := Path.stepChain (zeroTest_mul_mul a b)
      v_bdry := Path.stepChain ((Int.mul_zero _).trans (Int.zero_mul _).symm)
      u_v := Path.stepChain (mul_zeroTest b) }

end StableModelCategories
end Topology
end Path
end ComputationalPaths
