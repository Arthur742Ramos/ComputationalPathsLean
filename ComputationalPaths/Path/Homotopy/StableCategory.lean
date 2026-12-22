/-
# Stable Categories

Stable category structure via computational paths.  Provides the core algebraic
scaffolding — pre-additive categories, shift functors, triangles, triangulated
categories — consumed by downstream modules (StableCategories, TorsionTheory,
DerivedCategories, StableModelCategories).

The residues mod 4 form a category with one object, in which
`2, 2, 2` is an exact triangle and `1, 1, 1` is not
(`modFour_exact_iff`, `modFour_identities_not_exact`).
-/

import ComputationalPaths.Path.Homotopy.Loops
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Data.ZMod.Basic

namespace ComputationalPaths.Path.Homotopy.StableCategory

universe u v

/-! ## Pre-additive category -/

/-- Minimal pre-additive category bundle: objects, hom-sets, identity,
    composition, zero morphisms, negation, and the standard axioms. -/
structure PreAdditiveCategory where
  /-- Objects of the category. -/
  Obj : Type u
  /-- Morphisms between objects. -/
  Hom : Obj → Obj → Type u
  /-- Identity morphism. -/
  id  : (X : Obj) → Hom X X
  /-- Composition of morphisms. -/
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  /-- Zero morphism between any two objects. -/
  zero : (X Y : Obj) → Hom X Y
  /-- Negation of a morphism. -/
  neg  : {X Y : Obj} → Hom X Y → Hom X Y
  /-- Left identity law. -/
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  /-- Right identity law. -/
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  /-- Associativity of composition. -/
  assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-! ## Shift functor -/

/-- A shift (suspension) endofunctor on a pre-additive category. -/
structure ShiftFunctor (C : PreAdditiveCategory.{u}) where
  /-- Action on objects. -/
  shiftObj : C.Obj → C.Obj
  /-- Action on morphisms. -/
  shiftHom : {X Y : C.Obj} → C.Hom X Y → C.Hom (shiftObj X) (shiftObj Y)
  /-- Preserves identity. -/
  shift_id : (X : C.Obj) → shiftHom (C.id X) = C.id (shiftObj X)
  /-- Preserves composition. -/
  shift_comp : {X Y Z : C.Obj} → (f : C.Hom X Y) → (g : C.Hom Y Z) →
    shiftHom (C.comp f g) = C.comp (shiftHom f) (shiftHom g)

/-! ## Triangles -/

/-- A distinguished triangle  X —f→ Y —g→ Z —h→ Σ(X). -/
structure Triangle (C : PreAdditiveCategory.{u}) (T : ShiftFunctor C) where
  X : C.Obj
  Y : C.Obj
  Z : C.Obj
  f : C.Hom X Y
  g : C.Hom Y Z
  h : C.Hom Z (T.shiftObj X)

/-! ## Triangle morphisms -/

/-- A morphism between two triangles over the same shift functor. -/
structure TriangleMorphism {C : PreAdditiveCategory.{u}} {T : ShiftFunctor C}
    (S₁ S₂ : Triangle C T) where
  f_map : C.Hom S₁.X S₂.X
  g_map : C.Hom S₁.Y S₂.Y
  h_map : C.Hom S₁.Z S₂.Z
  comm_f : C.comp S₁.f g_map = C.comp f_map S₂.f
  comm_g : C.comp S₁.g h_map = C.comp g_map S₂.g

namespace TriangleMorphism

/-- Identity morphism of a triangle. -/
noncomputable def id {C : PreAdditiveCategory.{u}} {T : ShiftFunctor C}
    (Tr : Triangle C T) : TriangleMorphism Tr Tr where
  f_map := C.id Tr.X
  g_map := C.id Tr.Y
  h_map := C.id Tr.Z
  comm_f := by rw [C.comp_id, C.id_comp]
  comm_g := by rw [C.comp_id, C.id_comp]

end TriangleMorphism

/-! ## Exact triangles -/

/-- An exact triangle witnesses g∘f = 0 and h∘g = 0. -/
structure ExactTriangle {C : PreAdditiveCategory.{u}} {T : ShiftFunctor C}
    (Tr : Triangle C T) where
  gf_zero : C.comp Tr.f Tr.g = C.zero Tr.X Tr.Z
  hg_zero : C.comp Tr.g Tr.h = C.zero Tr.Y (T.shiftObj Tr.X)

/-! ## Zero object -/

/-- A zero object in a pre-additive category. -/
structure ZeroObject (C : PreAdditiveCategory.{u}) where
  /-- The zero object. -/
  zero : C.Obj
  /-- Morphism from zero to any object. -/
  from_zero : (X : C.Obj) → C.Hom zero X
  /-- Morphism from any object to zero. -/
  to_zero : (X : C.Obj) → C.Hom X zero

/-! ## Triangulated category -/

/-- A triangulated category: a pre-additive category with a shift functor
    and a class of distinguished triangles satisfying the standard axioms. -/
structure TriangulatedCategory where
  /-- The underlying pre-additive category. -/
  cat : PreAdditiveCategory.{u}
  /-- The shift functor. -/
  shift : ShiftFunctor cat
  /-- Predicate selecting distinguished triangles. -/
  distinguished : Triangle cat shift → Prop
  /-- Every morphism extends to a distinguished triangle (TR2). -/
  tr2_complete : {X Y : cat.Obj} → (f : cat.Hom X Y) →
    ∃ (Z : cat.Obj) (g : cat.Hom Y Z) (h : cat.Hom Z (shift.shiftObj X)),
      distinguished ⟨X, Y, Z, f, g, h⟩

/-! ## An example: the ring of integers mod 4 -/

section ModFour

/-- The integers mod 4 as a category with one object: morphisms are residues, and
composition is multiplication. -/
def modFourCategory : PreAdditiveCategory.{0} where
  Obj := Unit
  Hom := fun _ _ => ZMod 4
  id := fun _ => 1
  comp := fun f g => f * g
  zero := fun _ _ => 0
  neg := fun f => -f
  id_comp := fun f => one_mul f
  comp_id := fun f => mul_one f
  assoc := fun f g h => mul_assoc f g h

/-- The identity shift on this category. -/
def modFourShift : ShiftFunctor modFourCategory where
  shiftObj := fun X => X
  shiftHom := fun f => f
  shift_id := fun _ => rfl
  shift_comp := fun _ _ => rfl

/-- The triangle with the three given residues as its maps. -/
def modFourTriangle (f g h : ZMod 4) : Triangle modFourCategory modFourShift where
  X := ()
  Y := ()
  Z := ()
  f := f
  g := g
  h := h

/-- Such a triangle is exact precisely when both products vanish mod 4. -/
theorem modFour_exact_iff (f g h : ZMod 4) :
    Nonempty (ExactTriangle (modFourTriangle f g h)) ↔ f * g = 0 ∧ g * h = 0 :=
  ⟨fun ⟨E⟩ => ⟨E.gf_zero, E.hg_zero⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2⟩⟩⟩

/-- Multiplication by 2, three times, is an exact triangle with nonzero maps. -/
def modFourExact : ExactTriangle (modFourTriangle 2 2 2) where
  gf_zero := by show (2 : ZMod 4) * 2 = 0; decide
  hg_zero := by show (2 : ZMod 4) * 2 = 0; decide

/-- Its composite `g ∘ f = 0`, as a computational path between residues. -/
noncomputable def modFourExact_path :
    Path (modFourCategory.comp (modFourTriangle 2 2 2).f (modFourTriangle 2 2 2).g)
      (modFourCategory.zero () ()) :=
  Path.stepChain modFourExact.gf_zero

/-- The triangle of three identities is not exact. -/
theorem modFour_identities_not_exact :
    IsEmpty (ExactTriangle (modFourTriangle 1 1 1)) := by
  constructor
  intro E
  have h : (1 : ZMod 4) * 1 = 0 := E.gf_zero
  revert h
  decide

/-- A morphism of triangles is a pair of commuting squares: from the exact triangle
to itself, multiplication by 3 in each place is one. -/
def modFourMorphism :
    TriangleMorphism (modFourTriangle 2 2 2) (modFourTriangle 2 2 2) where
  f_map := (3 : ZMod 4)
  g_map := (3 : ZMod 4)
  h_map := (3 : ZMod 4)
  comm_f := by show (2 : ZMod 4) * 3 = 3 * 2; decide
  comm_g := by show (2 : ZMod 4) * 3 = 3 * 2; decide

/-- No morphism from the exact triangle to itself has first components 1 and 0. -/
theorem modFour_no_morphism :
    ¬ ∃ m : TriangleMorphism (modFourTriangle 2 2 2) (modFourTriangle 2 2 2),
        m.f_map = (1 : ZMod 4) ∧ m.g_map = (0 : ZMod 4) := by
  rintro ⟨m, h1, h2⟩
  have h := m.comm_f
  rw [h1, h2] at h
  exact absurd (show (2 : ZMod 4) * 0 = 1 * 2 from h) (by decide)

end ModFour

end ComputationalPaths.Path.Homotopy.StableCategory
