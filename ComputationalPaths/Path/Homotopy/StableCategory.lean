/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.Loops
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic

/-!
# Triangulated categories

Preadditive categories, shift functors, triangles, and triangulated categories with Verdier's axioms
TR1 to TR4.  The modules `DerivedCategories` and `StableModelCategories` use these definitions.

## Main definitions

- `PreAdditiveCategory`: morphisms can be added, and composition is additive in each variable
- `ShiftFunctor`: an additive functor from the category to itself that is an equivalence
- `TriangleMorphism`: all three squares commute.  `TriangleMorphism.IsIso` are the isomorphisms.
- `IsTriangulation`: Verdier's axioms for a class of triangles, with `OctahedralAxiom` as TR4
- `TriangulatedCategory`: an additive category with a shift and a triangulation

## Consequences of the axioms

- `IsTriangulation.comp_f_g`, `comp_g_h`, `comp_h_f`: neighbouring maps have composite zero
- `IsTriangulation.factor_through_g`, `factor_through_f`: the second map is a weak cokernel of the
  first, and the first a weak kernel of the second
- `IsTriangulation.eq_zero_of_all`: if every triangle is distinguished, every morphism is zero

## Examples

The residues mod 4 form a category with one object, in which
`2, 2, 2` is an exact triangle and `1, 1, 1` is not
(`modFour_exact_iff`, `modFour_identities_not_exact`).  That category has no zero object
(`modFour_no_zeroObject`); matrices over the same ring do (`modFourMatrixZero`).  No triangulation
is claimed for either.  An example of a triangulated category is in
`ComputationalPaths.Path.Homotopy.GradedVectorSpaces`.

## References

- Verdier, *Des catégories dérivées des catégories abéliennes*
- Neeman, *Triangulated Categories*
- The Stacks Project, Tag 0145
-/

namespace ComputationalPaths.Path.Homotopy.StableCategory

universe u v

/-! ## Pre-additive category -/

/-- A preadditive category (Mac Lane, *Categories for the Working Mathematician*, I.8): a
category whose morphisms `X ⟶ Y` form an abelian group for all `X` and `Y`, with composition
additive in each variable. -/
structure PreAdditiveCategory where
  /-- Objects of the category. -/
  Obj : Type u
  /-- Morphisms between objects. -/
  Hom : Obj → Obj → Type u
  /-- Identity morphism. -/
  id  : (X : Obj) → Hom X X
  /-- Composition of morphisms, first `X ⟶ Y`, then `Y ⟶ Z`. -/
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  /-- Addition of morphisms. -/
  add : {X Y : Obj} → Hom X Y → Hom X Y → Hom X Y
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
  /-- Addition is associative. -/
  add_assoc : ∀ {X Y : Obj} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  /-- Addition is commutative. -/
  add_comm : ∀ {X Y : Obj} (f g : Hom X Y), add f g = add g f
  /-- Zero is neutral for addition. -/
  zero_add : ∀ {X Y : Obj} (f : Hom X Y), add (zero X Y) f = f
  /-- A morphism and its negative add up to zero. -/
  neg_add_cancel : ∀ {X Y : Obj} (f : Hom X Y), add (neg f) f = zero X Y
  /-- Composition is additive in the first morphism. -/
  add_comp : ∀ {X Y Z : Obj} (f g : Hom X Y) (h : Hom Y Z),
    comp (add f g) h = add (comp f h) (comp g h)
  /-- Composition is additive in the second morphism. -/
  comp_add : ∀ {X Y Z : Obj} (f : Hom X Y) (g h : Hom Y Z),
    comp f (add g h) = add (comp f g) (comp f h)

namespace PreAdditiveCategory

variable (C : PreAdditiveCategory.{u})

/-- The abelian group of morphisms between two objects. -/
instance homGroup (X Y : C.Obj) : AddCommGroup (C.Hom X Y) where
  add := C.add
  zero := C.zero X Y
  neg := C.neg
  add_assoc := C.add_assoc
  zero_add := C.zero_add
  add_zero f := (C.add_comm _ _).trans (C.zero_add f)
  neg_add_cancel := C.neg_add_cancel
  add_comm := C.add_comm
  nsmul := @nsmulRec _ ⟨C.zero X Y⟩ ⟨C.add⟩
  zsmul := @zsmulRec _ ⟨C.zero X Y⟩ ⟨C.add⟩ ⟨C.neg⟩ (@nsmulRec _ ⟨C.zero X Y⟩ ⟨C.add⟩)

variable {C} {X Y Z : C.Obj}

/-- Zero, then a morphism. -/
theorem zero_comp (g : C.Hom Y Z) : C.comp (C.zero X Y) g = C.zero X Z := by
  have h := C.add_comp (C.zero X Y) (C.zero X Y) g
  rw [C.zero_add] at h
  exact left_eq_add.1 h

/-- A morphism, then zero. -/
theorem comp_zero (f : C.Hom X Y) : C.comp f (C.zero Y Z) = C.zero X Z := by
  have h := C.comp_add f (C.zero Y Z) (C.zero Y Z)
  rw [C.zero_add] at h
  exact left_eq_add.1 h

/-- A negative in the first place. -/
theorem neg_comp (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp (C.neg f) g = C.neg (C.comp f g) := by
  have h := C.add_comp (C.neg f) f g
  rw [C.neg_add_cancel, zero_comp] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- A negative in the second place. -/
theorem comp_neg (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp f (C.neg g) = C.neg (C.comp f g) := by
  have h := C.comp_add f (C.neg g) g
  rw [C.neg_add_cancel, comp_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The negative of zero. -/
theorem neg_zero (X Y : C.Obj) : C.neg (C.zero X Y) = C.zero X Y :=
  _root_.neg_zero (G := C.Hom X Y)

/-- The negative of a negative. -/
theorem neg_neg (f : C.Hom X Y) : C.neg (C.neg f) = f :=
  _root_.neg_neg (G := C.Hom X Y) f

/-- A morphism with a two-sided inverse. -/
def IsIso (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y

theorem isIso_id (X : C.Obj) : IsIso (C.id X) := ⟨C.id X, C.id_comp _, C.id_comp _⟩

end PreAdditiveCategory

open PreAdditiveCategory (IsIso zero_comp comp_zero neg_comp comp_neg)

/-! ## Shift functor -/

/-- A shift (suspension) functor on a preadditive category: an additive functor from the category
to itself that is an equivalence, which is stated as fully faithful and essentially surjective.
Verdier and Neeman ask for an automorphism, which is a special case. -/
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
  /-- Preserves addition. -/
  shift_add : {X Y : C.Obj} → (f g : C.Hom X Y) →
    shiftHom (C.add f g) = C.add (shiftHom f) (shiftHom g)
  /-- Faithful. -/
  shift_faithful : {X Y : C.Obj} → {f g : C.Hom X Y} → shiftHom f = shiftHom g → f = g
  /-- Full. -/
  shift_full : {X Y : C.Obj} → (g : C.Hom (shiftObj X) (shiftObj Y)) →
    ∃ f : C.Hom X Y, shiftHom f = g
  /-- Every object is isomorphic to a shift. -/
  shift_essSurj : (Y : C.Obj) → ∃ (X : C.Obj) (a : C.Hom (shiftObj X) Y), IsIso a

namespace ShiftFunctor

variable {C : PreAdditiveCategory.{u}} (T : ShiftFunctor C)

/-- The identity functor as a shift. -/
def identity (C : PreAdditiveCategory.{u}) : ShiftFunctor C where
  shiftObj X := X
  shiftHom f := f
  shift_id _ := rfl
  shift_comp _ _ := rfl
  shift_add _ _ := rfl
  shift_faithful h := h
  shift_full g := ⟨g, rfl⟩
  shift_essSurj Y := ⟨Y, C.id Y, PreAdditiveCategory.isIso_id Y⟩

/-- The shift of zero. -/
theorem shift_zero (X Y : C.Obj) :
    T.shiftHom (C.zero X Y) = C.zero (T.shiftObj X) (T.shiftObj Y) := by
  have h := T.shift_add (C.zero X Y) (C.zero X Y)
  rw [C.zero_add] at h
  exact left_eq_add.1 h

/-- The shift of a negative. -/
theorem shift_neg {X Y : C.Obj} (f : C.Hom X Y) :
    T.shiftHom (C.neg f) = C.neg (T.shiftHom f) := by
  have h := T.shift_add (C.neg f) f
  rw [C.neg_add_cancel, T.shift_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The shift of an isomorphism. -/
theorem shift_isIso {X Y : C.Obj} {f : C.Hom X Y} (h : IsIso f) : IsIso (T.shiftHom f) := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨T.shiftHom g, by rw [← T.shift_comp, h1, T.shift_id],
    by rw [← T.shift_comp, h2, T.shift_id]⟩

end ShiftFunctor

/-! ## Triangles -/

/-- A triangle  X —f→ Y —g→ Z —h→ Σ(X).  No condition is put on the three maps. -/
structure Triangle (C : PreAdditiveCategory.{u}) (T : ShiftFunctor C) where
  X : C.Obj
  Y : C.Obj
  Z : C.Obj
  f : C.Hom X Y
  g : C.Hom Y Z
  h : C.Hom Z (T.shiftObj X)

/-- The rotated triangle  Y —g→ Z —h→ Σ(X) —-Σ(f)→ Σ(Y). -/
abbrev Triangle.rotate {C : PreAdditiveCategory.{u}} {T : ShiftFunctor C} (S : Triangle C T) :
    Triangle C T where
  X := S.Y
  Y := S.Z
  Z := T.shiftObj S.X
  f := S.g
  g := S.h
  h := C.neg (T.shiftHom S.f)

/-! ## Triangle morphisms -/

/-- A morphism of triangles: maps between the three objects that commute with the three maps of
the triangles, where the last square uses the shift of the first map. -/
structure TriangleMorphism {C : PreAdditiveCategory.{u}} {T : ShiftFunctor C}
    (S₁ S₂ : Triangle C T) where
  f_map : C.Hom S₁.X S₂.X
  g_map : C.Hom S₁.Y S₂.Y
  h_map : C.Hom S₁.Z S₂.Z
  comm_f : C.comp S₁.f g_map = C.comp f_map S₂.f
  comm_g : C.comp S₁.g h_map = C.comp g_map S₂.g
  comm_h : C.comp S₁.h (T.shiftHom f_map) = C.comp h_map S₂.h

namespace TriangleMorphism

variable {C : PreAdditiveCategory.{u}} {T : ShiftFunctor C} {S₁ S₂ S₃ : Triangle C T}

/-- Identity morphism of a triangle. -/
noncomputable def id {C : PreAdditiveCategory.{u}} {T : ShiftFunctor C}
    (Tr : Triangle C T) : TriangleMorphism Tr Tr where
  f_map := C.id Tr.X
  g_map := C.id Tr.Y
  h_map := C.id Tr.Z
  comm_f := by rw [C.comp_id, C.id_comp]
  comm_g := by rw [C.comp_id, C.id_comp]
  comm_h := by rw [T.shift_id, C.comp_id, C.id_comp]

/-- The zero morphism between two triangles. -/
def zero (S₁ S₂ : Triangle C T) : TriangleMorphism S₁ S₂ where
  f_map := C.zero _ _
  g_map := C.zero _ _
  h_map := C.zero _ _
  comm_f := by rw [comp_zero, zero_comp]
  comm_g := by rw [comp_zero, zero_comp]
  comm_h := by rw [T.shift_zero, comp_zero, zero_comp]

/-- An isomorphism of triangles: all three maps are isomorphisms. -/
def IsIso (m : TriangleMorphism S₁ S₂) : Prop :=
  PreAdditiveCategory.IsIso m.f_map ∧ PreAdditiveCategory.IsIso m.g_map ∧
    PreAdditiveCategory.IsIso m.h_map

/-- If `a` and `b` are isomorphisms, a commutative square can be read backwards. -/
private theorem square_inv {X X' Y Y' : C.Obj} {a : C.Hom X X'} {a' : C.Hom X' X}
    {b : C.Hom Y Y'} {b' : C.Hom Y' Y} {f : C.Hom X Y} {f' : C.Hom X' Y'}
    (ha : C.comp a' a = C.id X') (hb : C.comp b b' = C.id Y)
    (h : C.comp f b = C.comp a f') : C.comp f' b' = C.comp a' f := by
  rw [← C.comp_id f, ← hb, ← C.assoc f, h, C.assoc, ← C.assoc a', ha, C.id_comp]

/-- The inverse maps of an isomorphism of triangles form a morphism of triangles. -/
theorem IsIso.inverse {m : TriangleMorphism S₁ S₂} (h : m.IsIso) :
    ∃ n : TriangleMorphism S₂ S₁, n.IsIso ∧
      C.comp m.f_map n.f_map = C.id _ ∧ C.comp n.f_map m.f_map = C.id _ ∧
      C.comp m.g_map n.g_map = C.id _ ∧ C.comp n.g_map m.g_map = C.id _ ∧
      C.comp m.h_map n.h_map = C.id _ ∧ C.comp n.h_map m.h_map = C.id _ := by
  obtain ⟨⟨a, a1, a2⟩, ⟨b, b1, b2⟩, ⟨c, c1, c2⟩⟩ := h
  exact ⟨⟨a, b, c, square_inv a2 b1 m.comm_f, square_inv b2 c1 m.comm_g,
      square_inv c2 (by rw [← T.shift_comp, a1, T.shift_id]) m.comm_h⟩,
    ⟨⟨_, a2, a1⟩, ⟨_, b2, b1⟩, ⟨_, c2, c1⟩⟩, a1, a2, b1, b2, c1, c2⟩

end TriangleMorphism

/-! ## Exact triangles -/

/-- An exact triangle witnesses g∘f = 0 and h∘g = 0.  Every distinguished triangle of a
triangulated category satisfies this (`TriangulatedCategory.exactTriangle`), but the condition does
not make a triangle distinguished. -/
structure ExactTriangle {C : PreAdditiveCategory.{u}} {T : ShiftFunctor C}
    (Tr : Triangle C T) where
  gf_zero : C.comp Tr.f Tr.g = C.zero Tr.X Tr.Z
  hg_zero : C.comp Tr.g Tr.h = C.zero Tr.Y (T.shiftObj Tr.X)

/-! ## Zero object -/

/-- A zero object in a pre-additive category: an object with exactly one morphism to and
from every object. -/
structure ZeroObject (C : PreAdditiveCategory.{u}) where
  /-- The zero object. -/
  zero : C.Obj
  /-- Morphism from zero to any object. -/
  from_zero : (X : C.Obj) → C.Hom zero X
  /-- Morphism from any object to zero. -/
  to_zero : (X : C.Obj) → C.Hom X zero
  /-- There is no other morphism from zero. -/
  from_zero_unique : ∀ {X : C.Obj} (f : C.Hom zero X), f = from_zero X
  /-- There is no other morphism to zero. -/
  to_zero_unique : ∀ {X : C.Obj} (f : C.Hom X zero), f = to_zero X

namespace ZeroObject

variable {C : PreAdditiveCategory.{u}}

/-- The identity of a zero object is the zero morphism. -/
theorem id_eq_zero (Z : ZeroObject C) : C.id Z.zero = C.zero Z.zero Z.zero :=
  (Z.from_zero_unique _).trans (Z.from_zero_unique _).symm

/-- Going from one zero object to another and back is the identity.  With the two exchanged
this says that they are isomorphic. -/
noncomputable def isoPath (Z W : ZeroObject C) :
    Path (C.comp (Z.from_zero W.zero) (W.from_zero Z.zero)) (C.id Z.zero) :=
  Path.trans (Path.stepChain (Z.from_zero_unique _))
    (Path.symm (Path.stepChain (Z.from_zero_unique (C.id Z.zero))))

/-- An object whose identity is zero is a zero object. -/
def ofIdEqZero (X : C.Obj) (h : C.id X = C.zero X X) : ZeroObject C where
  zero := X
  from_zero Y := C.zero X Y
  to_zero Y := C.zero Y X
  from_zero_unique f := by rw [← C.id_comp f, h, zero_comp]
  to_zero_unique f := by rw [← C.comp_id f, h, comp_zero]

/-- The morphism from a zero object is the zero morphism. -/
theorem from_eq_zero (Z : ZeroObject C) {X : C.Obj} (f : C.Hom Z.zero X) : f = C.zero _ _ :=
  (Z.from_zero_unique f).trans (Z.from_zero_unique _).symm

/-- The morphism to a zero object is the zero morphism. -/
theorem to_eq_zero (Z : ZeroObject C) {X : C.Obj} (f : C.Hom X Z.zero) : f = C.zero _ _ :=
  (Z.to_zero_unique f).trans (Z.to_zero_unique _).symm

/-- The shift of a zero object. -/
def shift (Z : ZeroObject C) (T : ShiftFunctor C) : ZeroObject C :=
  ofIdEqZero (T.shiftObj Z.zero) (by rw [← T.shift_id, Z.id_eq_zero, T.shift_zero])

end ZeroObject

/-! ## Biproducts -/

/-- A biproduct of two objects (Mac Lane, VIII.2): an object with projections and injections that
satisfy the five equations below.  It is then a product and a coproduct. -/
structure Biproduct (C : PreAdditiveCategory.{u}) (X Y : C.Obj) where
  /-- The biproduct. -/
  obj : C.Obj
  /-- First injection. -/
  inl : C.Hom X obj
  /-- Second injection. -/
  inr : C.Hom Y obj
  /-- First projection. -/
  fst : C.Hom obj X
  /-- Second projection. -/
  snd : C.Hom obj Y
  inl_fst : C.comp inl fst = C.id X
  inr_snd : C.comp inr snd = C.id Y
  inl_snd : C.comp inl snd = C.zero X Y
  inr_fst : C.comp inr fst = C.zero Y X
  total : C.add (C.comp fst inl) (C.comp snd inr) = C.id obj

/-! ## Triangulated category -/

/-- The octahedral axiom for a class of triangles (Verdier's TR4), in the form of Beilinson,
Bernstein and Deligne, *Faisceaux pervers*, 1.1.6, and of the Stacks Project, Tag 0145.  Given
distinguished triangles on `f`, on `g` and on their composite, with third objects `Cf`, `Cg` and
`Cfg`, there are maps `Cf ⟶ Cfg ⟶ Cg` that complete to a distinguished triangle with last map
`Cg ⟶ Σ Y ⟶ Σ Cf`, such that `(id, g, u)` and `(f, id, v)` are morphisms of triangles. -/
def OctahedralAxiom {C : PreAdditiveCategory.{u}} {T : ShiftFunctor C}
    (distinguished : Triangle C T → Prop) : Prop :=
  ∀ {X Y Z Cf Cg Cfg : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z)
    (i : C.Hom Y Cf) (p : C.Hom Cf (T.shiftObj X))
    (j : C.Hom Z Cg) (q : C.Hom Cg (T.shiftObj Y))
    (k : C.Hom Z Cfg) (r : C.Hom Cfg (T.shiftObj X)),
    distinguished ⟨X, Y, Cf, f, i, p⟩ →
    distinguished ⟨Y, Z, Cg, g, j, q⟩ →
    distinguished ⟨X, Z, Cfg, C.comp f g, k, r⟩ →
    ∃ (u : C.Hom Cf Cfg) (v : C.Hom Cfg Cg),
      distinguished ⟨Cf, Cfg, Cg, u, v, C.comp q (T.shiftHom i)⟩ ∧
      C.comp i u = C.comp g k ∧ C.comp u r = p ∧
      C.comp k v = j ∧ C.comp v q = C.comp r (T.shiftHom f)

/-- Verdier's axioms TR1 to TR4 for a class of distinguished triangles (Verdier, *Des catégories
dérivées des catégories abéliennes*, II.1; Neeman, *Triangulated Categories*, 1.1.2 and 1.3.13, who
states TR4 with mapping cones instead of the octahedron). -/
structure IsTriangulation (C : PreAdditiveCategory.{u}) (T : ShiftFunctor C)
    (distinguished : Triangle C T → Prop) : Prop where
  /-- TR1: a triangle that is isomorphic to a distinguished one is distinguished. -/
  iso_closed : ∀ {S₁ S₂ : Triangle C T} (m : TriangleMorphism S₁ S₂), m.IsIso →
    distinguished S₁ → distinguished S₂
  /-- TR1: the triangle `X ⟶ X ⟶ 0 ⟶ Σ X` on an identity is distinguished. -/
  identity : ∀ (O : ZeroObject C) (X : C.Obj),
    distinguished ⟨X, X, O.zero, C.id X, C.zero _ _, C.zero _ _⟩
  /-- TR1: every morphism is the first map of a distinguished triangle. -/
  complete : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    ∃ (Z : C.Obj) (g : C.Hom Y Z) (h : C.Hom Z (T.shiftObj X)),
      distinguished ⟨X, Y, Z, f, g, h⟩
  /-- TR2: a triangle is distinguished exactly if its rotation is. -/
  rotate : ∀ S : Triangle C T, distinguished S ↔ distinguished S.rotate
  /-- TR3: a commutative square between the first maps of two distinguished triangles extends to a
  morphism of triangles. -/
  extend : ∀ {S₁ S₂ : Triangle C T}, distinguished S₁ → distinguished S₂ →
    ∀ (a : C.Hom S₁.X S₂.X) (b : C.Hom S₁.Y S₂.Y), C.comp S₁.f b = C.comp a S₂.f →
      ∃ m : TriangleMorphism S₁ S₂, m.f_map = a ∧ m.g_map = b
  /-- TR4: the octahedral axiom. -/
  octahedral : OctahedralAxiom distinguished

namespace IsTriangulation

variable {C : PreAdditiveCategory.{u}} {T : ShiftFunctor C} {distinguished : Triangle C T → Prop}

/-- In a distinguished triangle the second map after the first is zero. -/
theorem comp_f_g (H : IsTriangulation C T distinguished) (O : ZeroObject C) {S : Triangle C T}
    (hS : distinguished S) : C.comp S.f S.g = C.zero S.X S.Z := by
  obtain ⟨m, -, hb⟩ := H.extend (H.identity O S.X) hS (C.id S.X) S.f rfl
  have h : C.comp (C.zero S.X O.zero) m.h_map = C.comp m.g_map S.g := m.comm_g
  rw [zero_comp, hb] at h
  exact h.symm

/-- In a distinguished triangle the third map after the second is zero. -/
theorem comp_g_h (H : IsTriangulation C T distinguished) (O : ZeroObject C) {S : Triangle C T}
    (hS : distinguished S) : C.comp S.g S.h = C.zero S.Y (T.shiftObj S.X) :=
  H.comp_f_g O ((H.rotate S).1 hS)

/-- In a distinguished triangle the shift of the first map after the third is zero. -/
theorem comp_h_f (H : IsTriangulation C T distinguished) (O : ZeroObject C) {S : Triangle C T}
    (hS : distinguished S) : C.comp S.h (T.shiftHom S.f) = C.zero S.Z (T.shiftObj S.Y) := by
  have h : C.comp S.h (C.neg (T.shiftHom S.f)) = C.zero _ _ :=
    H.comp_g_h O ((H.rotate S).1 hS)
  rw [comp_neg] at h
  exact neg_eq_zero.1 h

/-- A map out of the second object that is zero after the first map factors through the second
map. -/
theorem factor_through_g (H : IsTriangulation C T distinguished) (O : ZeroObject C)
    {S : Triangle C T} (hS : distinguished S) {W : C.Obj} (b : C.Hom S.Y W)
    (hb : C.comp S.f b = C.zero S.X W) : ∃ c : C.Hom S.Z W, C.comp S.g c = b := by
  have h0 : distinguished ⟨O.zero, W, W, C.zero _ _, C.id W, C.zero _ _⟩ := by
    refine (H.rotate _).2 ?_
    have h := H.identity (O.shift T) W
    show distinguished ⟨W, W, T.shiftObj O.zero, C.id W, C.zero _ _,
      C.neg (T.shiftHom (C.zero _ _))⟩
    rw [T.shift_zero, PreAdditiveCategory.neg_zero]
    exact h
  obtain ⟨m, -, hm⟩ := H.extend hS h0 (C.zero _ _) b (by rw [hb, zero_comp])
  have h : C.comp S.g m.h_map = C.comp m.g_map (C.id W) := m.comm_g
  exact ⟨m.h_map, by rw [h, hm, C.comp_id]⟩

/-- A map into the second object that is zero before the second map factors through the first
map. -/
theorem factor_through_f (H : IsTriangulation C T distinguished) (O : ZeroObject C)
    {S : Triangle C T} (hS : distinguished S) {W : C.Obj} (a : C.Hom W S.Y)
    (ha : C.comp a S.g = C.zero W S.Z) : ∃ c : C.Hom W S.X, C.comp c S.f = a := by
  have h0 := (H.rotate _).1 (H.identity O W)
  obtain ⟨⟨a', _, d, _, _, h⟩, hm, -⟩ := H.extend h0 ((H.rotate S).1 hS) a (C.zero _ _)
    (by show C.comp (C.zero _ _) (C.zero _ _) = C.comp a S.g; rw [ha, zero_comp])
  change C.Hom W S.Y at a'
  change C.Hom (T.shiftObj W) (T.shiftObj S.X) at d
  obtain rfl : a' = a := hm
  obtain ⟨c, rfl⟩ := T.shift_full d
  have h : C.comp (C.neg (T.shiftHom (C.id W))) (T.shiftHom a') =
    C.comp (T.shiftHom c) (C.neg (T.shiftHom S.f)) := h
  rw [neg_comp, comp_neg, T.shift_id, C.id_comp] at h
  refine ⟨c, T.shift_faithful ?_⟩
  rw [T.shift_comp]
  exact (neg_injective h).symm

/-- The triangle `X ⟶ X ⟶ Σ X ⟶ Σ X` on an identity, with zero as its other maps, is distinguished
only if `X` is a zero object. -/
theorem id_eq_zero_of_shift_cone (H : IsTriangulation C T distinguished) (O : ZeroObject C)
    {X : C.Obj} (h : distinguished ⟨X, X, T.shiftObj X, C.id X, C.zero _ _, C.zero _ _⟩) :
    C.id X = C.zero X X := by
  obtain ⟨c, hc⟩ := H.factor_through_f O ((H.rotate _).1 h) (W := T.shiftObj X)
    (C.id (T.shiftObj X)) (C.id_comp _)
  change C.comp c (C.zero X (T.shiftObj X)) = C.id (T.shiftObj X) at hc
  rw [comp_zero] at hc
  exact T.shift_faithful (by rw [T.shift_id, T.shift_zero, hc])

/-- If every triangle is distinguished, every morphism is zero. -/
theorem eq_zero_of_all (H : IsTriangulation C T distinguished) (O : ZeroObject C)
    (h : ∀ S, distinguished S) {X Y : C.Obj} (f : C.Hom X Y) : f = C.zero X Y := by
  have e : C.comp (C.id X) f = C.zero X Y :=
    H.comp_f_g O (h ⟨X, X, Y, C.id X, f, C.zero _ _⟩)
  rwa [C.id_comp] at e

/-- Closing the distinguished triangles under all morphisms of triangles, instead of the
isomorphisms, makes every triangle distinguished and every morphism zero. -/
theorem eq_zero_of_closed_under_morphisms (H : IsTriangulation C T distinguished)
    (O : ZeroObject C)
    (h : ∀ S₁ S₂ : Triangle C T, distinguished S₁ → TriangleMorphism S₁ S₂ → distinguished S₂)
    {X Y : C.Obj} (f : C.Hom X Y) : f = C.zero X Y :=
  H.eq_zero_of_all O (fun S => h _ S (H.identity O O.zero) (TriangleMorphism.zero _ S)) f

end IsTriangulation

/-- A triangulated category (Verdier, II.1.1): an additive category, which is a preadditive
category with a zero object and biproducts, with a shift functor and a class of distinguished
triangles that satisfies the axioms TR1 to TR4. -/
structure TriangulatedCategory where
  /-- The underlying pre-additive category. -/
  cat : PreAdditiveCategory.{u}
  /-- A zero object. -/
  zeroObj : ZeroObject cat
  /-- Biproducts. -/
  biprod : ∀ X Y : cat.Obj, Biproduct cat X Y
  /-- The shift functor. -/
  shift : ShiftFunctor cat
  /-- Predicate selecting distinguished triangles. -/
  distinguished : Triangle cat shift → Prop
  /-- The axioms TR1 to TR4. -/
  triangulation : IsTriangulation cat shift distinguished

namespace TriangulatedCategory

variable (TC : TriangulatedCategory.{u})

/-- Every morphism extends to a distinguished triangle (part of Verdier's TR1, in spite of the
name). -/
theorem tr2_complete {X Y : TC.cat.Obj} (f : TC.cat.Hom X Y) :
    ∃ (Z : TC.cat.Obj) (g : TC.cat.Hom Y Z) (h : TC.cat.Hom Z (TC.shift.shiftObj X)),
      TC.distinguished ⟨X, Y, Z, f, g, h⟩ :=
  TC.triangulation.complete f

/-- A distinguished triangle is exact in the sense of `ExactTriangle`. -/
theorem exactTriangle {S : Triangle TC.cat TC.shift} (h : TC.distinguished S) :
    ExactTriangle S :=
  ⟨TC.triangulation.comp_f_g TC.zeroObj h, TC.triangulation.comp_g_h TC.zeroObj h⟩

/-- The composite of the first two maps of a distinguished triangle, as a path to zero. -/
noncomputable def compPath {S : Triangle TC.cat TC.shift} (h : TC.distinguished S) :
    Path (TC.cat.comp S.f S.g) (TC.cat.zero S.X S.Z) :=
  Path.stepChain (TC.exactTriangle h).gf_zero

end TriangulatedCategory

/-! ## An example: the ring of integers mod 4 -/

section ModFour

/-- The integers mod 4 as a category with one object: morphisms are residues, and
composition is multiplication. -/
def modFourCategory : PreAdditiveCategory.{0} where
  Obj := Unit
  Hom := fun _ _ => ZMod 4
  id := fun _ => 1
  comp := fun f g => f * g
  add := fun f g => f + g
  zero := fun _ _ => 0
  neg := fun f => -f
  id_comp := fun f => one_mul f
  comp_id := fun f => mul_one f
  assoc := fun f g h => mul_assoc f g h
  add_assoc := fun f g h => add_assoc f g h
  add_comm := fun f g => add_comm f g
  zero_add := fun f => zero_add f
  neg_add_cancel := fun f => neg_add_cancel f
  add_comp := fun f g h => add_mul f g h
  comp_add := fun f g h => mul_add f g h

/-- There is no preadditive category with an object whose endomorphisms are `0, 1, 2` with the
minimum as composition.  This is a category with one object and identity `2`, and `0` is absorbing,
but no addition is compatible with it. -/
theorem min_not_preadditive :
    ¬ ∃ (C : PreAdditiveCategory.{0}) (X : C.Obj) (e : C.Hom X X ≃ Fin 3),
      ∀ f g, e (C.comp f g) = min (e f) (e g) := by
  rintro ⟨C, X, e, he⟩
  have h2 : e (C.id X) = 2 := by
    have h := he (C.id X) (e.symm 2)
    rw [C.id_comp, e.apply_symm_apply] at h
    revert h; generalize e (C.id X) = x; revert x; decide
  have h0 : e (C.zero X X) = 0 := by
    have h := he (C.zero X X) (e.symm 0)
    rw [zero_comp, e.apply_symm_apply] at h
    revert h; generalize e (C.zero X X) = x; revert x; decide
  have hn : C.neg (C.id X) = C.id X := by
    have h := he (C.neg (C.id X)) (C.neg (C.id X))
    rw [neg_comp, comp_neg, PreAdditiveCategory.neg_neg, C.id_comp, h2, min_self] at h
    exact e.injective (h.symm.trans h2.symm)
  obtain ⟨a, ha⟩ := e.surjective 1
  have cases3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases cases3 (e (C.add a (C.id X))) with h | h | h
  · have h' : a + C.id X = 0 := e.injective (h.trans h0.symm)
    have h'' : a = C.id X := (eq_neg_of_add_eq_zero_left h').trans hn
    rw [h'', h2] at ha
    exact absurd ha (by decide)
  · have h' : a + C.id X = a := e.injective (h.trans ha.symm)
    rw [show C.id X = C.zero X X from left_eq_add.1 h'.symm, h0] at h2
    exact absurd h2 (by decide)
  · have h' : a + C.id X = C.id X := e.injective (h.trans h2.symm)
    rw [show a = C.zero X X from right_eq_add.1 h'.symm, h0] at ha
    exact absurd ha (by decide)

/-- The identity shift on this category. -/
def modFourShift : ShiftFunctor modFourCategory :=
  ShiftFunctor.identity modFourCategory

/-- Squaring preserves `1` and products mod 4, but it is not a shift functor: it is not additive,
since `(1 + 1)² = 0` and `1² + 1² = 2`. -/
theorem modFour_square_not_shift :
    ¬ ∃ T : ShiftFunctor modFourCategory, ∀ f :
    ZMod 4, T.shiftHom (X := ()) (Y := ()) f = f * f := by
  rintro ⟨T, h⟩
  have e := T.shift_add (X := ()) (Y := ()) (1 : ZMod 4) (1 : ZMod 4)
  rw [h 1] at e
  have e' : (1 + 1 : ZMod 4) * (1 + 1) = 1 * 1 + 1 * 1 := (h (1 + 1)).symm.trans e
  exact absurd e' (by decide)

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
theorem modFourExact : ExactTriangle (modFourTriangle 2 2 2) where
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

/-- Multiplication by 3 in each place commutes with the maps of the exact triangle. -/
def modFourMorphism :
    TriangleMorphism (modFourTriangle 2 2 2) (modFourTriangle 2 2 2) where
  f_map := (3 : ZMod 4)
  g_map := (3 : ZMod 4)
  h_map := (3 : ZMod 4)
  comm_f := by show (2 : ZMod 4) * 3 = 3 * 2; decide
  comm_g := by show (2 : ZMod 4) * 3 = 3 * 2; decide
  comm_h := by show (2 : ZMod 4) * 3 = 3 * 2; decide

/-- The maps `1`, `1`, `0` commute with the first two maps of the triangle `0, 0, 1`, but they are
not a morphism of triangles, because the third square fails. -/
theorem modFour_third_square :
    ((0 : ZMod 4) * 1 = 1 * 0 ∧ (0 : ZMod 4) * 0 = 1 * 0) ∧
      ¬ ∃ m : TriangleMorphism (modFourTriangle 0 0 1) (modFourTriangle 0 0 1),
        m.f_map = (1 : ZMod 4) ∧ m.g_map = (1 : ZMod 4) ∧ m.h_map = (0 : ZMod 4) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨m, h1, -, h3⟩
  have h := m.comm_h
  rw [h1, h3] at h
  exact absurd (show (1 : ZMod 4) * 1 = 0 * 1 from h) (by decide)

/-- No morphism from the exact triangle to itself has first components 1 and 0. -/
theorem modFour_no_morphism :
    ¬ ∃ m : TriangleMorphism (modFourTriangle 2 2 2) (modFourTriangle 2 2 2),
        m.f_map = (1 : ZMod 4) ∧ m.g_map = (0 : ZMod 4) := by
  rintro ⟨m, h1, h2⟩
  have h := m.comm_f
  rw [h1, h2] at h
  exact absurd (show (2 : ZMod 4) * 0 = 1 * 2 from h) (by decide)

/-- This category has no zero object, because `1 ≠ 0` mod 4. -/
theorem modFour_no_zeroObject : IsEmpty (ZeroObject modFourCategory) := by
  constructor
  intro Z
  have h : (1 : ZMod 4) = 0 := Z.id_eq_zero
  exact absurd h (by decide)

/-- Matrices of integers mod 4: the objects are natural numbers, and a morphism `m → n` is
an `m × n` matrix. -/
def modFourMatrixCategory : PreAdditiveCategory.{0} where
  Obj := Nat
  Hom := fun m n => Matrix (Fin m) (Fin n) (ZMod 4)
  id := fun _ => 1
  comp := fun f g => f * g
  add := fun f g => f + g
  zero := fun _ _ => 0
  neg := fun f => -f
  id_comp := fun f => Matrix.one_mul f
  comp_id := fun f => Matrix.mul_one f
  assoc := fun f g h => Matrix.mul_assoc f g h
  add_assoc := fun f g h => add_assoc f g h
  add_comm := fun f g => add_comm f g
  zero_add := fun f => zero_add f
  neg_add_cancel := fun f => neg_add_cancel f
  add_comp := fun f g h => Matrix.add_mul f g h
  comp_add := fun f g h => Matrix.mul_add f g h

/-- Its zero object is `0`: a matrix with no rows or no columns has no entries. -/
def modFourMatrixZero : ZeroObject modFourMatrixCategory where
  zero := (0 : Nat)
  from_zero := fun _ => fun i _ => i.elim0
  to_zero := fun _ => fun _ j => j.elim0
  from_zero_unique := fun _ => funext fun i => i.elim0
  to_zero_unique := fun _ => funext fun _ => funext fun j => j.elim0

/-- The object `1` is not a zero object. -/
theorem modFourMatrix_zero_ne_one (Z : ZeroObject modFourMatrixCategory) :
    Z.zero ≠ (1 : Nat) := by
  intro h
  obtain ⟨z, a, b, ha, hb⟩ := Z
  change z = (1 : Nat) at h
  subst h
  have h' := congrFun (congrFun (ZeroObject.id_eq_zero ⟨_, a, b, ha, hb⟩) (0 : Fin 1)) (0 : Fin 1)
  exact absurd (show (1 : ZMod 4) = 0 from h') (by decide)

end ModFour

end ComputationalPaths.Path.Homotopy.StableCategory
