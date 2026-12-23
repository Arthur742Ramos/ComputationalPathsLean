/-
# Gray-categories and the interchange law

A Gray-category is a category enriched in 2-categories with the Gray tensor product.  It has
3-cells as data, composition of 1-cells is strictly associative and unital, and the two ways
to compose a 2-cell `η` beside a 2-cell `θ` are joined by an invertible 3-cell, the
interchanger, that need not be an identity.  `GrayEnrichedCategory` is this notion, written
out as in Gordon, Power and Street and in Crans.

`InterchangeTwoCategory` is a smaller structure: a 2-category together with a `CellPath`
for the interchange law.  A `CellPath` between two 2-cells is an equality of them, so this
is the case where interchange holds as an equation, and the theorems in its namespace are
theorems about 2-categories.  The Gray tensor product of 2-categories and tricategories
are not defined here.

## Main definitions

- `GrayEnrichedCategory`: Gray-categories
- `TwoCategory.toGray`: a 2-category is a Gray-category whose 3-cells are equalities
- `wordGray`, `wordGray_interchange_fails`: a Gray-category where the two sides of
  interchange are different 2-cells, which can't happen in an `InterchangeTwoCategory`
- `braidedIntGray`, `braidedIntGray_interchanger_ne_id`: a Gray-category where the two sides
  agree and the interchanger is still not an identity
- `InterchangeTwoCategory`, `pathInterchangeTwoCategory`: 2-categories with interchange as a
  `CellPath`

## References

- Gordon, Power and Street, "Coherence for tricategories"
- Crans, "A tensor product for Gray-categories"
-/

import ComputationalPaths.Path.TwoCategory
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path

universe u

/-! ## Gray-categories -/

section GrayEnriched

universe v w x

/-- Everything in a Gray-category except the interchanger: a category of 1-cells, strict
2-categories of 2-cells and 3-cells between them, and whiskering by 1-cells on both sides,
which is strictly functorial.  Equations between cells with different boundaries are
heterogeneous; the boundaries agree by the strict laws one dimension below. -/
structure GrayPrecategory (Obj : Type u) where
  /-- 1-cells. -/
  Hom : Obj → Obj → Type v
  /-- 2-cells. -/
  TwoCell : ∀ {a b : Obj}, Hom a b → Hom a b → Sort w
  /-- 3-cells. -/
  ThreeCell : ∀ {a b : Obj} {f g : Hom a b}, TwoCell f g → TwoCell f g → Type x
  id₁ : ∀ a, Hom a a
  comp : ∀ {a b c : Obj}, Hom a b → Hom b c → Hom a c
  comp_assoc : ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id₁ a) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id₁ b) = f
  id₂ : ∀ {a b : Obj} (f : Hom a b), TwoCell f f
  /-- Composition of 2-cells. -/
  vcomp : ∀ {a b : Obj} {f g h : Hom a b}, TwoCell f g → TwoCell g h → TwoCell f h
  vcomp_assoc : ∀ {a b : Obj} {f g h i : Hom a b}
    (η : TwoCell f g) (θ : TwoCell g h) (ι : TwoCell h i),
    vcomp (vcomp η θ) ι = vcomp η (vcomp θ ι)
  id_vcomp : ∀ {a b : Obj} {f g : Hom a b} (η : TwoCell f g), vcomp (id₂ f) η = η
  vcomp_id : ∀ {a b : Obj} {f g : Hom a b} (η : TwoCell f g), vcomp η (id₂ g) = η
  id₃ : ∀ {a b : Obj} {f g : Hom a b} (η : TwoCell f g), ThreeCell η η
  /-- Composition of 3-cells along a 2-cell. -/
  comp₃ : ∀ {a b : Obj} {f g : Hom a b} {η θ ι : TwoCell f g},
    ThreeCell η θ → ThreeCell θ ι → ThreeCell η ι
  comp₃_assoc : ∀ {a b : Obj} {f g : Hom a b} {η θ ι κ : TwoCell f g}
    (Γ : ThreeCell η θ) (Δ : ThreeCell θ ι) (Λ : ThreeCell ι κ),
    comp₃ (comp₃ Γ Δ) Λ = comp₃ Γ (comp₃ Δ Λ)
  id_comp₃ : ∀ {a b : Obj} {f g : Hom a b} {η θ : TwoCell f g} (Γ : ThreeCell η θ),
    comp₃ (id₃ η) Γ = Γ
  comp₃_id : ∀ {a b : Obj} {f g : Hom a b} {η θ : TwoCell f g} (Γ : ThreeCell η θ),
    comp₃ Γ (id₃ θ) = Γ
  /-- Composition of 3-cells along a 1-cell, inside one hom 2-category. -/
  vcomp₃ : ∀ {a b : Obj} {f g h : Hom a b} {η η' : TwoCell f g} {θ θ' : TwoCell g h},
    ThreeCell η η' → ThreeCell θ θ' → ThreeCell (vcomp η θ) (vcomp η' θ')
  vcomp₃_id : ∀ {a b : Obj} {f g h : Hom a b} (η : TwoCell f g) (θ : TwoCell g h),
    vcomp₃ (id₃ η) (id₃ θ) = id₃ (vcomp η θ)
  vcomp₃_comp₃ : ∀ {a b : Obj} {f g h : Hom a b}
    {η η' η'' : TwoCell f g} {θ θ' θ'' : TwoCell g h}
    (Γ : ThreeCell η η') (Γ' : ThreeCell η' η'')
    (Δ : ThreeCell θ θ') (Δ' : ThreeCell θ' θ''),
    vcomp₃ (comp₃ Γ Γ') (comp₃ Δ Δ') = comp₃ (vcomp₃ Γ Δ) (vcomp₃ Γ' Δ')
  vcomp₃_assoc : ∀ {a b : Obj} {f g h i : Hom a b}
    {η η' : TwoCell f g} {θ θ' : TwoCell g h} {ι ι' : TwoCell h i}
    (Γ : ThreeCell η η') (Δ : ThreeCell θ θ') (Λ : ThreeCell ι ι'),
    HEq (vcomp₃ (vcomp₃ Γ Δ) Λ) (vcomp₃ Γ (vcomp₃ Δ Λ))
  id_vcomp₃ : ∀ {a b : Obj} {f g : Hom a b} {η η' : TwoCell f g} (Γ : ThreeCell η η'),
    HEq (vcomp₃ (id₃ (id₂ f)) Γ) Γ
  vcomp₃_id₂ : ∀ {a b : Obj} {f g : Hom a b} {η η' : TwoCell f g} (Γ : ThreeCell η η'),
    HEq (vcomp₃ Γ (id₃ (id₂ g))) Γ
  /-- Whiskering of 2-cells by a 1-cell on the left. -/
  whiskerLeft : ∀ {a b c : Obj} (f : Hom a b) {g h : Hom b c},
    TwoCell g h → TwoCell (comp f g) (comp f h)
  /-- Whiskering of 2-cells by a 1-cell on the right. -/
  whiskerRight : ∀ {a b c : Obj} {f g : Hom a b} (h : Hom b c),
    TwoCell f g → TwoCell (comp f h) (comp g h)
  /-- Whiskering of 3-cells by a 1-cell on the left. -/
  whiskerLeft₃ : ∀ {a b c : Obj} (f : Hom a b) {g h : Hom b c} {η θ : TwoCell g h},
    ThreeCell η θ → ThreeCell (whiskerLeft f η) (whiskerLeft f θ)
  /-- Whiskering of 3-cells by a 1-cell on the right. -/
  whiskerRight₃ : ∀ {a b c : Obj} {f g : Hom a b} (h : Hom b c) {η θ : TwoCell f g},
    ThreeCell η θ → ThreeCell (whiskerRight h η) (whiskerRight h θ)
  whiskerLeft_id₂ : ∀ {a b c : Obj} (f : Hom a b) (g : Hom b c),
    whiskerLeft f (id₂ g) = id₂ (comp f g)
  whiskerRight_id₂ : ∀ {a b c : Obj} (f : Hom a b) (g : Hom b c),
    whiskerRight g (id₂ f) = id₂ (comp f g)
  whiskerLeft_vcomp : ∀ {a b c : Obj} (f : Hom a b) {g h i : Hom b c}
    (η : TwoCell g h) (θ : TwoCell h i),
    whiskerLeft f (vcomp η θ) = vcomp (whiskerLeft f η) (whiskerLeft f θ)
  whiskerRight_vcomp : ∀ {a b c : Obj} {f g h : Hom a b} (i : Hom b c)
    (η : TwoCell f g) (θ : TwoCell g h),
    whiskerRight i (vcomp η θ) = vcomp (whiskerRight i η) (whiskerRight i θ)
  whiskerLeft₃_id₃ : ∀ {a b c : Obj} (f : Hom a b) {g h : Hom b c} (η : TwoCell g h),
    whiskerLeft₃ f (id₃ η) = id₃ (whiskerLeft f η)
  whiskerRight₃_id₃ : ∀ {a b c : Obj} {f g : Hom a b} (h : Hom b c) (η : TwoCell f g),
    whiskerRight₃ h (id₃ η) = id₃ (whiskerRight h η)
  whiskerLeft₃_comp₃ : ∀ {a b c : Obj} (f : Hom a b) {g h : Hom b c}
    {η θ ι : TwoCell g h} (Γ : ThreeCell η θ) (Δ : ThreeCell θ ι),
    whiskerLeft₃ f (comp₃ Γ Δ) = comp₃ (whiskerLeft₃ f Γ) (whiskerLeft₃ f Δ)
  whiskerRight₃_comp₃ : ∀ {a b c : Obj} {f g : Hom a b} (h : Hom b c)
    {η θ ι : TwoCell f g} (Γ : ThreeCell η θ) (Δ : ThreeCell θ ι),
    whiskerRight₃ h (comp₃ Γ Δ) = comp₃ (whiskerRight₃ h Γ) (whiskerRight₃ h Δ)
  whiskerLeft₃_vcomp₃ : ∀ {a b c : Obj} (f : Hom a b) {g h i : Hom b c}
    {η η' : TwoCell g h} {θ θ' : TwoCell h i} (Γ : ThreeCell η η') (Δ : ThreeCell θ θ'),
    HEq (whiskerLeft₃ f (vcomp₃ Γ Δ)) (vcomp₃ (whiskerLeft₃ f Γ) (whiskerLeft₃ f Δ))
  whiskerRight₃_vcomp₃ : ∀ {a b c : Obj} {f g h : Hom a b} (i : Hom b c)
    {η η' : TwoCell f g} {θ θ' : TwoCell g h} (Γ : ThreeCell η η') (Δ : ThreeCell θ θ'),
    HEq (whiskerRight₃ i (vcomp₃ Γ Δ)) (vcomp₃ (whiskerRight₃ i Γ) (whiskerRight₃ i Δ))
  id₁_whiskerLeft : ∀ {a b : Obj} {f g : Hom a b} (η : TwoCell f g),
    HEq (whiskerLeft (id₁ a) η) η
  whiskerRight_id₁ : ∀ {a b : Obj} {f g : Hom a b} (η : TwoCell f g),
    HEq (whiskerRight (id₁ b) η) η
  comp_whiskerLeft : ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) {h i : Hom c d}
    (η : TwoCell h i), HEq (whiskerLeft (comp f g) η) (whiskerLeft f (whiskerLeft g η))
  whiskerRight_comp : ∀ {a b c d : Obj} {f g : Hom a b} (h : Hom b c) (i : Hom c d)
    (η : TwoCell f g), HEq (whiskerRight i (whiskerRight h η)) (whiskerRight (comp h i) η)
  whisker_assoc : ∀ {a b c d : Obj} (f : Hom a b) {g h : Hom b c} (i : Hom c d)
    (η : TwoCell g h), HEq (whiskerRight i (whiskerLeft f η)) (whiskerLeft f (whiskerRight i η))
  id₁_whiskerLeft₃ : ∀ {a b : Obj} {f g : Hom a b} {η θ : TwoCell f g} (Γ : ThreeCell η θ),
    HEq (whiskerLeft₃ (id₁ a) Γ) Γ
  whiskerRight₃_id₁ : ∀ {a b : Obj} {f g : Hom a b} {η θ : TwoCell f g} (Γ : ThreeCell η θ),
    HEq (whiskerRight₃ (id₁ b) Γ) Γ
  comp_whiskerLeft₃ : ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) {h i : Hom c d}
    {η θ : TwoCell h i} (Γ : ThreeCell η θ),
    HEq (whiskerLeft₃ (comp f g) Γ) (whiskerLeft₃ f (whiskerLeft₃ g Γ))
  whiskerRight₃_comp : ∀ {a b c d : Obj} {f g : Hom a b} (h : Hom b c) (i : Hom c d)
    {η θ : TwoCell f g} (Γ : ThreeCell η θ),
    HEq (whiskerRight₃ i (whiskerRight₃ h Γ)) (whiskerRight₃ (comp h i) Γ)
  whisker_assoc₃ : ∀ {a b c d : Obj} (f : Hom a b) {g h : Hom b c} (i : Hom c d)
    {η θ : TwoCell g h} (Γ : ThreeCell η θ),
    HEq (whiskerRight₃ i (whiskerLeft₃ f Γ)) (whiskerLeft₃ f (whiskerRight₃ i Γ))

/-- The identity 3-cell along an equation between 2-cells. -/
def GrayPrecategory.eqCell {Obj : Type u} (G : GrayPrecategory.{u, v, w, x} Obj)
    {a b : Obj} {f g : G.Hom a b} {η θ : G.TwoCell f g} (h : η = θ) : G.ThreeCell η θ :=
  h ▸ G.id₃ η

/-- A Gray-category.  For 2-cells `η : f ⇒ f'` and `θ : g ⇒ g'` side by side there is an
invertible 3-cell, the interchanger, from "first `η`, then `θ`" to "first `θ`, then `η`".
It is natural in both variables, trivial when one of them is an identity, compatible with
composition of 2-cells in both variables, and compatible with whiskering by a 1-cell on the
left, in the middle and on the right. -/
structure GrayEnrichedCategory (Obj : Type u) extends GrayPrecategory.{u, v, w, x} Obj where
  /-- The interchanger. -/
  interchanger : ∀ {a b c : Obj} {f f' : Hom a b} {g g' : Hom b c}
    (η : TwoCell f f') (θ : TwoCell g g'),
    ThreeCell (vcomp (whiskerRight g η) (whiskerLeft f' θ))
      (vcomp (whiskerLeft f θ) (whiskerRight g' η))
  /-- The inverse of the interchanger. -/
  interchangerInv : ∀ {a b c : Obj} {f f' : Hom a b} {g g' : Hom b c}
    (η : TwoCell f f') (θ : TwoCell g g'),
    ThreeCell (vcomp (whiskerLeft f θ) (whiskerRight g' η))
      (vcomp (whiskerRight g η) (whiskerLeft f' θ))
  interchanger_inv : ∀ {a b c : Obj} {f f' : Hom a b} {g g' : Hom b c}
    (η : TwoCell f f') (θ : TwoCell g g'),
    comp₃ (interchanger η θ) (interchangerInv η θ) = id₃ _
  inv_interchanger : ∀ {a b c : Obj} {f f' : Hom a b} {g g' : Hom b c}
    (η : TwoCell f f') (θ : TwoCell g g'),
    comp₃ (interchangerInv η θ) (interchanger η θ) = id₃ _
  interchanger_natural : ∀ {a b c : Obj} {f f' : Hom a b} {g g' : Hom b c}
    {η η' : TwoCell f f'} {θ θ' : TwoCell g g'} (Γ : ThreeCell η η') (Δ : ThreeCell θ θ'),
    comp₃ (vcomp₃ (whiskerRight₃ g Γ) (whiskerLeft₃ f' Δ)) (interchanger η' θ') =
      comp₃ (interchanger η θ) (vcomp₃ (whiskerLeft₃ f Δ) (whiskerRight₃ g' Γ))
  interchanger_id_left : ∀ {a b c : Obj} (f : Hom a b) {g g' : Hom b c}
    (θ : TwoCell g g'), HEq (interchanger (id₂ f) θ) (id₃ (whiskerLeft f θ))
  interchanger_id_right : ∀ {a b c : Obj} {f f' : Hom a b} (g : Hom b c)
    (η : TwoCell f f'), HEq (interchanger η (id₂ g)) (id₃ (whiskerRight g η))
  interchanger_vcomp_left : ∀ {a b c : Obj} {f f' f'' : Hom a b} {g g' : Hom b c}
    (η : TwoCell f f') (η' : TwoCell f' f'') (θ : TwoCell g g'),
    HEq (interchanger (vcomp η η') θ)
      (comp₃ (comp₃ (vcomp₃ (id₃ (whiskerRight g η)) (interchanger η' θ))
          (toGrayPrecategory.eqCell (vcomp_assoc _ _ _).symm))
        (vcomp₃ (interchanger η θ) (id₃ (whiskerRight g' η'))))
  interchanger_vcomp_right : ∀ {a b c : Obj} {f f' : Hom a b} {g g' g'' : Hom b c}
    (η : TwoCell f f') (θ : TwoCell g g') (θ' : TwoCell g' g''),
    HEq (interchanger η (vcomp θ θ'))
      (comp₃ (comp₃ (vcomp₃ (interchanger η θ) (id₃ (whiskerLeft f' θ')))
          (toGrayPrecategory.eqCell (vcomp_assoc _ _ _)))
        (vcomp₃ (id₃ (whiskerLeft f θ)) (interchanger η θ')))
  interchanger_whiskerLeft : ∀ {a b c d : Obj} (e : Hom a b) {f f' : Hom b c}
    {g g' : Hom c d} (η : TwoCell f f') (θ : TwoCell g g'),
    HEq (interchanger (whiskerLeft e η) θ) (whiskerLeft₃ e (interchanger η θ))
  interchanger_middle : ∀ {a b c d : Obj} {f f' : Hom a b} (m : Hom b c)
    {g g' : Hom c d} (η : TwoCell f f') (θ : TwoCell g g'),
    HEq (interchanger (whiskerRight m η) θ) (interchanger η (whiskerLeft m θ))
  interchanger_whiskerRight : ∀ {a b c d : Obj} {f f' : Hom a b} {g g' : Hom b c}
    (k : Hom c d) (η : TwoCell f f') (θ : TwoCell g g'),
    HEq (interchanger η (whiskerRight k θ)) (whiskerRight₃ k (interchanger η θ))

end GrayEnriched

/-! ### 2-categories are Gray-categories -/

section StrictCase

private theorem plift_heq' {p q : Prop} (x : PLift p) (y : PLift q) : HEq x y := by
  have h : p = q := propext ⟨fun _ => y.down, fun _ => x.down⟩
  subst h
  exact heq_of_eq (Subsingleton.elim x y)

variable {Obj : Type u}

private theorem vcomp_heq_left {C : TwoCategory (Obj := Obj)} {a b : Obj}
    {p q r : C.Hom a b} (η : C.TwoCell p q) (α : C.TwoCell q r) (h : q = r)
    (hα : HEq α (C.id₂ q)) : HEq (C.vcomp η α) η := by
  subst h
  rw [eq_of_heq hα, C.vcomp_right_id]

private theorem vcomp_heq_right {C : TwoCategory (Obj := Obj)} {a b : Obj}
    {p q r : C.Hom a b} (α : C.TwoCell p q) (η : C.TwoCell q r) (h : p = q)
    (hα : HEq α (C.id₂ p)) : HEq (C.vcomp α η) η := by
  subst h
  rw [eq_of_heq hα, C.vcomp_left_id]

/-- In a 2-category, two 2-cells that a naturality square with identity sides relates are
equal up to the change of boundary. -/
private theorem heq_of_square {C : TwoCategory (Obj := Obj)} {a b : Obj}
    {p q p' q' : C.Hom a b} {η : C.TwoCell p q} {θ : C.TwoCell p' q'}
    {α : C.TwoCell p p'} {β : C.TwoCell q q'} (hp : p = p') (hq : q = q')
    (hα : HEq α (C.id₂ p)) (hβ : HEq β (C.id₂ q))
    (h : C.vcomp η β = C.vcomp α θ) : HEq η θ :=
  (vcomp_heq_left η β hq hβ).symm.trans
    ((heq_of_eq h).trans (vcomp_heq_right α θ hp hα))

/-- A 2-category is a Gray-category whose 3-cells are the equalities of 2-cells. -/
def TwoCategory.toGray.{v, w} (C : TwoCategory.{u, v + 1, w} (Obj := Obj)) :
    GrayEnrichedCategory.{u, v, w, 0} Obj where
  Hom := C.Hom
  TwoCell := C.TwoCell
  ThreeCell := fun η θ => PLift (η = θ)
  id₁ := C.id₁
  comp := C.comp
  comp_assoc := C.comp_assoc
  id_comp := C.id_comp
  comp_id := C.comp_id
  id₂ := C.id₂
  vcomp := C.vcomp
  vcomp_assoc := C.vcomp_assoc
  id_vcomp := C.vcomp_left_id
  vcomp_id := C.vcomp_right_id
  id₃ := fun _ => ⟨rfl⟩
  comp₃ := fun Γ Δ => ⟨Γ.down.trans Δ.down⟩
  comp₃_assoc := fun _ _ _ => Subsingleton.elim _ _
  id_comp₃ := fun _ => Subsingleton.elim _ _
  comp₃_id := fun _ => Subsingleton.elim _ _
  vcomp₃ := fun Γ Δ => ⟨by rw [Γ.down, Δ.down]⟩
  vcomp₃_id := fun _ _ => Subsingleton.elim _ _
  vcomp₃_comp₃ := fun _ _ _ _ => Subsingleton.elim _ _
  vcomp₃_assoc := fun _ _ _ => plift_heq' _ _
  id_vcomp₃ := fun _ => plift_heq' _ _
  vcomp₃_id₂ := fun _ => plift_heq' _ _
  whiskerLeft := C.whiskerLeft
  whiskerRight := C.whiskerRight
  whiskerLeft₃ := fun f _ _ _ _ Γ => ⟨_root_.congrArg (C.whiskerLeft f) Γ.down⟩
  whiskerRight₃ := fun h _ _ Γ => ⟨_root_.congrArg (C.whiskerRight h) Γ.down⟩
  whiskerLeft_id₂ := fun f g => (C.hcomp_id_right (f := f) (C.id₂ g)).symm.trans (C.hcomp_id f g)
  whiskerRight_id₂ := fun f g => (C.hcomp_id_left (h := g) (C.id₂ f)).symm.trans (C.hcomp_id f g)
  whiskerLeft_vcomp := fun f _ _ _ η θ => by
    rw [← C.hcomp_id_right, ← C.hcomp_id_right, ← C.hcomp_id_right, C.interchange,
      C.vcomp_left_id]
  whiskerRight_vcomp := fun i η θ => by
    rw [← C.hcomp_id_left, ← C.hcomp_id_left, ← C.hcomp_id_left, C.interchange,
      C.vcomp_left_id]
  whiskerLeft₃_id₃ := fun _ _ _ _ => Subsingleton.elim _ _
  whiskerRight₃_id₃ := fun _ _ => Subsingleton.elim _ _
  whiskerLeft₃_comp₃ := fun _ _ _ _ _ _ _ _ => Subsingleton.elim _ _
  whiskerRight₃_comp₃ := fun _ _ _ _ _ _ => Subsingleton.elim _ _
  whiskerLeft₃_vcomp₃ := fun _ _ _ _ _ _ _ _ _ _ => plift_heq' _ _
  whiskerRight₃_vcomp₃ := fun _ _ _ _ _ _ _ => plift_heq' _ _
  id₁_whiskerLeft := fun {_ _ f g} η =>
    heq_of_square (C.id_comp f) (C.id_comp g)
      ((C.leftUnitor_eq_id f).trans (by rw [C.id_comp]))
      ((C.leftUnitor_eq_id g).trans (by rw [C.id_comp])) (C.leftUnitor_natural η)
  whiskerRight_id₁ := fun {_ _ f g} η =>
    heq_of_square (C.comp_id f) (C.comp_id g)
      ((C.rightUnitor_eq_id f).trans (by rw [C.comp_id]))
      ((C.rightUnitor_eq_id g).trans (by rw [C.comp_id])) (C.rightUnitor_natural η)
  comp_whiskerLeft := fun f g h i η =>
    heq_of_square (C.comp_assoc f g h) (C.comp_assoc f g i)
      (C.assoc_eq_id f g h) (C.assoc_eq_id f g i) (by
        have h' := C.assoc_natural (C.id₂ f) (C.id₂ g) η
        rwa [C.hcomp_id, C.hcomp_id_right, C.hcomp_id_right, C.hcomp_id_right] at h')
  whiskerRight_comp := fun {_ _ _ _ f g} h i η =>
    heq_of_square (C.comp_assoc f h i) (C.comp_assoc g h i)
      (C.assoc_eq_id f h i) (C.assoc_eq_id g h i) (by
        have h' := C.assoc_natural η (C.id₂ h) (C.id₂ i)
        rwa [C.hcomp_id, C.hcomp_id_left, C.hcomp_id_left, C.hcomp_id_left] at h')
  whisker_assoc := fun f g h i η =>
    heq_of_square (C.comp_assoc f g i) (C.comp_assoc f h i)
      (C.assoc_eq_id f g i) (C.assoc_eq_id f h i) (by
        have h' := C.assoc_natural (C.id₂ f) η (C.id₂ i)
        rwa [C.hcomp_id_left, C.hcomp_id_left, C.hcomp_id_right, C.hcomp_id_right] at h')
  id₁_whiskerLeft₃ := fun _ => plift_heq' _ _
  whiskerRight₃_id₁ := fun _ => plift_heq' _ _
  comp_whiskerLeft₃ := fun _ _ _ _ _ _ _ => plift_heq' _ _
  whiskerRight₃_comp := fun _ _ _ _ _ => plift_heq' _ _
  whisker_assoc₃ := fun _ _ _ _ _ _ _ => plift_heq' _ _
  interchanger := fun {_ _ _ f f' g g'} η θ => ⟨by
    rw [← C.hcomp_id_left, ← C.hcomp_id_right, ← C.hcomp_id_left, ← C.hcomp_id_right,
      C.interchange, C.interchange, C.vcomp_left_id, C.vcomp_left_id, C.vcomp_right_id,
      C.vcomp_right_id]⟩
  interchangerInv := fun {_ _ _ f f' g g'} η θ => ⟨by
    rw [← C.hcomp_id_left, ← C.hcomp_id_right, ← C.hcomp_id_left, ← C.hcomp_id_right,
      C.interchange, C.interchange, C.vcomp_left_id, C.vcomp_left_id, C.vcomp_right_id,
      C.vcomp_right_id]⟩
  interchanger_inv := fun _ _ => Subsingleton.elim _ _
  inv_interchanger := fun _ _ => Subsingleton.elim _ _
  interchanger_natural := fun _ _ => Subsingleton.elim _ _
  interchanger_id_left := fun _ _ _ _ => plift_heq' _ _
  interchanger_id_right := fun _ _ => plift_heq' _ _
  interchanger_vcomp_left := fun _ _ _ => plift_heq' _ _
  interchanger_vcomp_right := fun _ _ _ => plift_heq' _ _
  interchanger_whiskerLeft := fun _ _ _ _ _ _ _ => plift_heq' _ _
  interchanger_middle := fun _ _ _ _ _ => plift_heq' _ _
  interchanger_whiskerRight := fun _ _ _ => plift_heq' _ _

/-- Computational paths as a Gray-category.  All its 3-cells are equalities, because the
2-cells are propositions. -/
noncomputable def pathGray (A : Type u) : GrayEnrichedCategory.{u, u, 0, 0} A :=
  (pathTwoCategory A).toGray

end StrictCase

/-! ### Gray-categories that are not 2-categories -/

section ProperExamples

/-- One object, one 1-cell, words in two letters as 2-cells, and exactly one 3-cell between
any two words. -/
def wordGray : GrayEnrichedCategory.{0, 0, 1, 0} Unit where
  Hom := fun _ _ => Unit
  TwoCell := fun _ _ => List Bool
  ThreeCell := fun _ _ => Unit
  id₁ := fun _ => ()
  comp := fun _ _ => ()
  comp_assoc := fun _ _ _ => rfl
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  id₂ := fun _ => []
  vcomp := fun η θ => List.append η θ
  vcomp_assoc := fun η θ ι => List.append_assoc η θ ι
  id_vcomp := fun η => List.nil_append η
  vcomp_id := fun η => List.append_nil η
  id₃ := fun _ => ()
  comp₃ := fun _ _ => ()
  comp₃_assoc := fun _ _ _ => rfl
  id_comp₃ := fun _ => rfl
  comp₃_id := fun _ => rfl
  vcomp₃ := fun _ _ => ()
  vcomp₃_id := fun _ _ => rfl
  vcomp₃_comp₃ := fun _ _ _ _ => rfl
  vcomp₃_assoc := fun _ _ _ => HEq.rfl
  id_vcomp₃ := fun _ => HEq.rfl
  vcomp₃_id₂ := fun _ => HEq.rfl
  whiskerLeft := fun _ _ _ η => η
  whiskerRight := fun _ η => η
  whiskerLeft₃ := fun _ _ _ _ _ _ => ()
  whiskerRight₃ := fun _ _ _ _ => ()
  whiskerLeft_id₂ := fun _ _ => rfl
  whiskerRight_id₂ := fun _ _ => rfl
  whiskerLeft_vcomp := fun _ _ _ _ _ _ => rfl
  whiskerRight_vcomp := fun _ _ _ => rfl
  whiskerLeft₃_id₃ := fun _ _ _ _ => rfl
  whiskerRight₃_id₃ := fun _ _ => rfl
  whiskerLeft₃_comp₃ := fun _ _ _ _ _ _ _ _ => rfl
  whiskerRight₃_comp₃ := fun _ _ _ _ _ _ => rfl
  whiskerLeft₃_vcomp₃ := fun _ _ _ _ _ _ _ _ _ _ => HEq.rfl
  whiskerRight₃_vcomp₃ := fun _ _ _ _ _ _ _ => HEq.rfl
  id₁_whiskerLeft := fun _ => HEq.rfl
  whiskerRight_id₁ := fun _ => HEq.rfl
  comp_whiskerLeft := fun _ _ _ _ _ => HEq.rfl
  whiskerRight_comp := fun _ _ _ => HEq.rfl
  whisker_assoc := fun _ _ _ _ _ => HEq.rfl
  id₁_whiskerLeft₃ := fun _ => HEq.rfl
  whiskerRight₃_id₁ := fun _ => HEq.rfl
  comp_whiskerLeft₃ := fun _ _ _ _ _ _ _ => HEq.rfl
  whiskerRight₃_comp := fun _ _ _ _ _ => HEq.rfl
  whisker_assoc₃ := fun _ _ _ _ _ _ _ => HEq.rfl
  interchanger := fun _ _ => ()
  interchangerInv := fun _ _ => ()
  interchanger_inv := fun _ _ => rfl
  inv_interchanger := fun _ _ => rfl
  interchanger_natural := fun _ _ => rfl
  interchanger_id_left := fun _ _ _ _ => HEq.rfl
  interchanger_id_right := fun _ _ => HEq.rfl
  interchanger_vcomp_left := fun _ _ _ => HEq.rfl
  interchanger_vcomp_right := fun _ _ _ => HEq.rfl
  interchanger_whiskerLeft := fun _ _ _ _ _ _ _ => HEq.rfl
  interchanger_middle := fun _ _ _ _ _ => HEq.rfl
  interchanger_whiskerRight := fun _ _ _ => HEq.rfl

/-- In `wordGray` the two composites that the interchanger joins can be different 2-cells.
In a `TwoCategory`, and so in an `InterchangeTwoCategory`, they are always equal. -/
theorem wordGray_interchange_fails :
    ∃ η θ : wordGray.TwoCell (a := ()) (b := ()) () (),
      wordGray.vcomp (wordGray.whiskerRight (b := ()) (c := ()) () η)
          (wordGray.whiskerLeft (a := ()) (b := ()) () θ) ≠
        wordGray.vcomp (wordGray.whiskerLeft (a := ()) (b := ()) () θ)
          (wordGray.whiskerRight (b := ()) (c := ()) () η) :=
  ⟨[true], [false], show ([true] ++ [false] : List Bool) ≠ [false] ++ [true] by decide⟩

/-- An integer attached to an equality of integers: the 3-cells of `braidedIntGray`. -/
abbrev TwistedEq (m n : Int) : Type := {_t : Int // m = n}

private theorem twistedEq_heq {m n m' n' : Int} (hm : m = m') (hn : n = n')
    (x : TwistedEq m n) (y : TwistedEq m' n') (h : x.1 = y.1) : HEq x y := by
  subst hm; subst hn
  exact heq_of_eq (Subtype.ext h)

/-- The part of `braidedIntGray` without the interchanger: one object, one 1-cell, the
integers as 2-cells, and an integer as a 3-cell from each 2-cell to itself. -/
def braidedIntPre : GrayPrecategory.{0, 0, 1, 0} Unit where
  Hom := fun _ _ => Unit
  TwoCell := fun _ _ => Int
  ThreeCell := fun m n => TwistedEq m n
  id₁ := fun _ => ()
  comp := fun _ _ => ()
  comp_assoc := fun _ _ _ => rfl
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  id₂ := fun _ => 0
  vcomp := fun m n => Int.add m n
  vcomp_assoc := fun m n k => Int.add_assoc m n k
  id_vcomp := fun n => Int.zero_add n
  vcomp_id := fun n => Int.add_zero n
  id₃ := fun _ => ⟨0, rfl⟩
  comp₃ := fun Γ Δ => ⟨Γ.1 + Δ.1, Γ.2.trans Δ.2⟩
  comp₃_assoc := fun Γ Δ Λ => Subtype.ext (Int.add_assoc Γ.1 Δ.1 Λ.1)
  id_comp₃ := fun Γ => Subtype.ext (Int.zero_add Γ.1)
  comp₃_id := fun Γ => Subtype.ext (Int.add_zero Γ.1)
  vcomp₃ := fun Γ Δ => ⟨Γ.1 + Δ.1, by rw [Γ.2, Δ.2]⟩
  vcomp₃_id := fun _ _ => rfl
  vcomp₃_comp₃ := fun Γ Γ' Δ Δ' => Subtype.ext (by
    show (Γ.1 + Γ'.1) + (Δ.1 + Δ'.1) = (Γ.1 + Δ.1) + (Γ'.1 + Δ'.1)
    omega)
  vcomp₃_assoc := fun Γ Δ Λ =>
    twistedEq_heq (Int.add_assoc _ _ _) (Int.add_assoc _ _ _) _ _ (Int.add_assoc Γ.1 Δ.1 Λ.1)
  id_vcomp₃ := fun Γ =>
    twistedEq_heq (Int.zero_add _) (Int.zero_add _) _ _ (Int.zero_add Γ.1)
  vcomp₃_id₂ := fun Γ =>
    twistedEq_heq (Int.add_zero _) (Int.add_zero _) _ _ (Int.add_zero Γ.1)
  whiskerLeft := fun _ _ _ η => η
  whiskerRight := fun _ η => η
  whiskerLeft₃ := fun _ _ _ _ _ Γ => Γ
  whiskerRight₃ := fun _ _ _ Γ => Γ
  whiskerLeft_id₂ := fun _ _ => rfl
  whiskerRight_id₂ := fun _ _ => rfl
  whiskerLeft_vcomp := fun _ _ _ _ _ _ => rfl
  whiskerRight_vcomp := fun _ _ _ => rfl
  whiskerLeft₃_id₃ := fun _ _ _ _ => rfl
  whiskerRight₃_id₃ := fun _ _ => rfl
  whiskerLeft₃_comp₃ := fun _ _ _ _ _ _ _ _ => rfl
  whiskerRight₃_comp₃ := fun _ _ _ _ _ _ => rfl
  whiskerLeft₃_vcomp₃ := fun _ _ _ _ _ _ _ _ _ _ => HEq.rfl
  whiskerRight₃_vcomp₃ := fun _ _ _ _ _ _ _ => HEq.rfl
  id₁_whiskerLeft := fun _ => HEq.rfl
  whiskerRight_id₁ := fun _ => HEq.rfl
  comp_whiskerLeft := fun _ _ _ _ _ => HEq.rfl
  whiskerRight_comp := fun _ _ _ => HEq.rfl
  whisker_assoc := fun _ _ _ _ _ => HEq.rfl
  id₁_whiskerLeft₃ := fun _ => HEq.rfl
  whiskerRight₃_id₁ := fun _ => HEq.rfl
  comp_whiskerLeft₃ := fun _ _ _ _ _ _ _ => HEq.rfl
  whiskerRight₃_comp := fun _ _ _ _ _ => HEq.rfl
  whisker_assoc₃ := fun _ _ _ _ _ _ _ => HEq.rfl

private theorem braidedIntPre_eqCell {m n : Int} (h : m = n) :
    (braidedIntPre.eqCell (a := ()) (b := ()) (f := ()) (g := ()) (η := m) (θ := n) h :
      TwistedEq m n).1 = 0 := by
  subst h
  rfl

private theorem braided_natural {m m' n n' γ δ : Int} (hm : m = m') (hn : n = n') :
    (γ + δ) + m' * n' = m * n + (δ + γ) := by
  subst hm; subst hn
  omega

private theorem braided_vcomp_left (m m' n : Int) {t : Int} (h : t = 0) :
    (m + m') * n = ((0 + m' * n) + t) + (m * n + 0) := by
  subst h
  rw [Int.add_mul]
  omega

private theorem braided_vcomp_right (m n n' : Int) {t : Int} (h : t = 0) :
    m * (n + n') = ((m * n + 0) + t) + (0 + m * n') := by
  subst h
  rw [Int.mul_add]
  omega

/-- The integers as a braided monoidal category with braiding `m * n`, seen as a
Gray-category with one object and one 1-cell: the interchanger of `m` and `n` is `m * n`. -/
def braidedIntGray : GrayEnrichedCategory.{0, 0, 1, 0} Unit where
  toGrayPrecategory := braidedIntPre
  interchanger := fun {_ _ _ _ _ _ _} (m n : Int) => (⟨m * n, Int.add_comm m n⟩ : TwistedEq _ _)
  interchangerInv := fun {_ _ _ _ _ _ _} (m n : Int) =>
    (⟨-(m * n), Int.add_comm n m⟩ : TwistedEq _ _)
  interchanger_inv := fun {_ _ _ _ _ _ _} (m n : Int) =>
    Subtype.ext (Int.add_right_neg (m * n))
  inv_interchanger := fun {_ _ _ _ _ _ _} (m n : Int) =>
    Subtype.ext (Int.add_left_neg (m * n))
  interchanger_natural := fun {_ _ _ _ _ _ _ m m' n n'} (Γ : TwistedEq m m')
      (Δ : TwistedEq n n') => Subtype.ext (braided_natural Γ.2 Δ.2)
  interchanger_id_left := fun {_ _ _} _ {_ _} (n : Int) =>
    twistedEq_heq (Int.zero_add n) (Int.add_zero n) _ _ (Int.zero_mul n)
  interchanger_id_right := fun {_ _ _ _ _} _ (m : Int) =>
    twistedEq_heq (Int.add_zero m) (Int.zero_add m) _ _ (Int.mul_zero m)
  interchanger_vcomp_left := fun {_ _ _ _ _ _ _ _} (m m' n : Int) =>
    twistedEq_heq (Int.add_assoc m m' n) (Int.add_assoc n m m').symm _ _
      (braided_vcomp_left m m' n (braidedIntPre_eqCell _))
  interchanger_vcomp_right := fun {_ _ _ _ _ _ _ _} (m n n' : Int) =>
    twistedEq_heq (Int.add_assoc m n n').symm (Int.add_assoc n n' m) _ _
      (braided_vcomp_right m n n' (braidedIntPre_eqCell _))
  interchanger_whiskerLeft := fun _ _ _ _ _ _ _ => HEq.rfl
  interchanger_middle := fun _ _ _ _ _ => HEq.rfl
  interchanger_whiskerRight := fun _ _ _ => HEq.rfl

/-- In `braidedIntGray` the interchanger of `1` with itself is a 3-cell from a 2-cell to
itself that is not the identity.  So the equation between the two composites does not
determine the interchanger. -/
theorem braidedIntGray_interchanger_ne_id :
    (braidedIntGray.interchanger (a := ()) (b := ()) (c := ()) (f := ()) (f' := ())
        (g := ()) (g' := ()) (1 : Int) (1 : Int) : TwistedEq 2 2) ≠
      braidedIntGray.id₃ (a := ()) (b := ()) (f := ()) (g := ()) (2 : Int) := by
  intro h
  exact absurd (_root_.congrArg Subtype.val h) (by decide)

end ProperExamples

/-! ## Interchange as a `CellPath` -/

/-- A `TwoCategory` with the interchange law recorded as a `CellPath`.  A `CellPath` between
2-cells is an equality, so this adds nothing to a 2-category, and a Gray-category whose
interchanger is not an equality is not an instance.  The general notion is
`GrayEnrichedCategory`. -/
structure InterchangeTwoCategory.{u_1, u_2} (Obj : Type u) extends
    TwoCategory.{_, u_1, u_2} (Obj := Obj) where
  interchange_path :
    ∀ {a b c : Obj} {f₀ f₁ f₂ : Hom a b} {g₀ g₁ g₂ : Hom b c}
      (η₁ : TwoCell f₀ f₁) (η₂ : TwoCell f₁ f₂)
      (θ₁ : TwoCell g₀ g₁) (θ₂ : TwoCell g₁ g₂),
      CellPath
        (vcomp (hcomp η₁ θ₁) (hcomp η₂ θ₂))
        (hcomp (vcomp η₁ η₂) (vcomp θ₁ θ₂))

namespace InterchangeTwoCategory

variable {Obj : Type u}

/-- Pentagon coherence as a computational-path 3-cell. -/
noncomputable def pentagonPath (G : InterchangeTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : G.Hom a b) (g : G.Hom b c) (h : G.Hom c d) (k : G.Hom d e) :
    CellPath
      (TwoCategory.pentagonLeftRoute G.toTwoCategory f g h k)
      (TwoCategory.pentagonRightRoute G.toTwoCategory f g h k) :=
  TwoCategory.pentagonPath G.toTwoCategory f g h k

/-- Triangle coherence as a computational-path 3-cell. -/
noncomputable def trianglePath (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj} (f : G.Hom a b) (g : G.Hom b c) :
    CellPath
      (TwoCategory.triangleLeftRoute G.toTwoCategory f g)
      (TwoCategory.triangleRightRoute G.toTwoCategory f g) :=
  TwoCategory.trianglePath G.toTwoCategory f g

/-- Interchange coherence as a computational-path 3-cell. -/
noncomputable def interchangePath (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ f₂ : G.Hom a b} {g₀ g₁ g₂ : G.Hom b c}
    (η₁ : G.TwoCell f₀ f₁) (η₂ : G.TwoCell f₁ f₂)
    (θ₁ : G.TwoCell g₀ g₁) (θ₂ : G.TwoCell g₁ g₂) :
    CellPath
      (G.vcomp (G.hcomp η₁ θ₁) (G.hcomp η₂ θ₂))
      (G.hcomp (G.vcomp η₁ η₂) (G.vcomp θ₁ θ₂)) :=
  G.interchange_path η₁ η₂ θ₁ θ₂

/-- The interchange 3-cell in `CellPath` implies the interchange equation. -/
theorem interchange_from_path (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ f₂ : G.Hom a b} {g₀ g₁ g₂ : G.Hom b c}
    (η₁ : G.TwoCell f₀ f₁) (η₂ : G.TwoCell f₁ f₂)
    (θ₁ : G.TwoCell g₀ g₁) (θ₂ : G.TwoCell g₁ g₂) :
    G.vcomp (G.hcomp η₁ θ₁) (G.hcomp η₂ θ₂) =
      G.hcomp (G.vcomp η₁ η₂) (G.vcomp θ₁ θ₂) := by
  simpa using _root_.congrArg PLift.down
    (Path.toEq (G.interchangePath η₁ η₂ θ₁ θ₂))

/-- The interchange equation induces a canonical `CellPath` witness. -/
noncomputable def interchangePath_of_interchange (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ f₂ : G.Hom a b} {g₀ g₁ g₂ : G.Hom b c}
    (η₁ : G.TwoCell f₀ f₁) (η₂ : G.TwoCell f₁ f₂)
    (θ₁ : G.TwoCell g₀ g₁) (θ₂ : G.TwoCell g₁ g₂) :
    CellPath
      (G.vcomp (G.hcomp η₁ θ₁) (G.hcomp η₂ θ₂))
      (G.hcomp (G.vcomp η₁ η₂) (G.vcomp θ₁ θ₂)) :=
  Path.stepChain
    (_root_.congrArg PLift.up (G.interchange η₁ η₂ θ₁ θ₂))

/-- Interchange with identity 2-cells collapses to the horizontal composite. -/
theorem interchange_unit (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ : G.Hom a b} {g₀ g₁ : G.Hom b c}
    (η : G.TwoCell f₀ f₁) (θ : G.TwoCell g₀ g₁) :
    G.vcomp (G.hcomp η (G.id₂ g₀)) (G.hcomp (G.id₂ f₁) θ) =
      G.hcomp η θ := by
  calc
    G.vcomp (G.hcomp η (G.id₂ g₀)) (G.hcomp (G.id₂ f₁) θ)
        = G.hcomp (G.vcomp η (G.id₂ f₁)) (G.vcomp (G.id₂ g₀) θ) := by
            exact G.interchange (η₁ := η) (η₂ := G.id₂ f₁)
              (θ₁ := G.id₂ g₀) (θ₂ := θ)
    _ = G.hcomp η θ := by
          rw [G.vcomp_right_id, G.vcomp_left_id]

/-- The interchange law for three vertically composable pairs. -/
theorem interchange_assoc (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj}
    {f₀ f₁ f₂ f₃ : G.Hom a b} {g₀ g₁ g₂ g₃ : G.Hom b c}
    (η₁ : G.TwoCell f₀ f₁) (η₂ : G.TwoCell f₁ f₂) (η₃ : G.TwoCell f₂ f₃)
    (θ₁ : G.TwoCell g₀ g₁) (θ₂ : G.TwoCell g₁ g₂) (θ₃ : G.TwoCell g₂ g₃) :
    G.vcomp (G.vcomp (G.hcomp η₁ θ₁) (G.hcomp η₂ θ₂)) (G.hcomp η₃ θ₃) =
      G.hcomp (G.vcomp η₁ (G.vcomp η₂ η₃))
        (G.vcomp θ₁ (G.vcomp θ₂ θ₃)) := by
  calc
    G.vcomp (G.vcomp (G.hcomp η₁ θ₁) (G.hcomp η₂ θ₂)) (G.hcomp η₃ θ₃)
        = G.vcomp (G.hcomp η₁ θ₁)
            (G.vcomp (G.hcomp η₂ θ₂) (G.hcomp η₃ θ₃)) := by
              exact G.vcomp_assoc (η := G.hcomp η₁ θ₁)
                (θ := G.hcomp η₂ θ₂) (ι := G.hcomp η₃ θ₃)
    _ = G.vcomp (G.hcomp η₁ θ₁)
          (G.hcomp (G.vcomp η₂ η₃) (G.vcomp θ₂ θ₃)) := by
            rw [G.interchange (η₁ := η₂) (η₂ := η₃) (θ₁ := θ₂) (θ₂ := θ₃)]
    _ = G.hcomp (G.vcomp η₁ (G.vcomp η₂ η₃))
          (G.vcomp θ₁ (G.vcomp θ₂ θ₃)) := by
            rw [G.interchange (η₁ := η₁) (η₂ := G.vcomp η₂ η₃)
              (θ₁ := θ₁) (θ₂ := G.vcomp θ₂ θ₃)]

/-- The three equations used in `interchange_assoc`, as a computational path. -/
noncomputable def interchange_assoc_path (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj}
    {f₀ f₁ f₂ f₃ : G.Hom a b} {g₀ g₁ g₂ g₃ : G.Hom b c}
    (η₁ : G.TwoCell f₀ f₁) (η₂ : G.TwoCell f₁ f₂)
    (η₃ : G.TwoCell f₂ f₃)
    (θ₁ : G.TwoCell g₀ g₁) (θ₂ : G.TwoCell g₁ g₂)
    (θ₃ : G.TwoCell g₂ g₃) :
    CellPath
      (G.vcomp (G.vcomp (G.hcomp η₁ θ₁) (G.hcomp η₂ θ₂))
        (G.hcomp η₃ θ₃))
      (G.hcomp (G.vcomp η₁ (G.vcomp η₂ η₃))
        (G.vcomp θ₁ (G.vcomp θ₂ θ₃))) :=
  let p₁ := Path.stepChain (_root_.congrArg PLift.up
    (G.vcomp_assoc (η := G.hcomp η₁ θ₁)
      (θ := G.hcomp η₂ θ₂) (ι := G.hcomp η₃ θ₃)))
  let p₂ := Path.stepChain (_root_.congrArg PLift.up
    (_root_.congrArg (fun ξ => G.vcomp (G.hcomp η₁ θ₁) ξ)
      (G.interchange η₂ η₃ θ₂ θ₃)))
  let p₃ := Path.stepChain (_root_.congrArg PLift.up
    (G.interchange η₁ (G.vcomp η₂ η₃) θ₁ (G.vcomp θ₂ θ₃)))
  Path.trans p₁ (Path.trans p₂ p₃)

/-- The two bracketings of these three equations are related by the associativity rule. -/
noncomputable def interchange_assoc_rweq
    (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj}
    {f₀ f₁ f₂ f₃ : G.Hom a b} {g₀ g₁ g₂ g₃ : G.Hom b c}
    (η₁ : G.TwoCell f₀ f₁) (η₂ : G.TwoCell f₁ f₂)
    (η₃ : G.TwoCell f₂ f₃)
    (θ₁ : G.TwoCell g₀ g₁) (θ₂ : G.TwoCell g₁ g₂)
    (θ₃ : G.TwoCell g₂ g₃) :
    let p₁ := Path.stepChain (_root_.congrArg PLift.up
      (G.vcomp_assoc (η := G.hcomp η₁ θ₁)
        (θ := G.hcomp η₂ θ₂) (ι := G.hcomp η₃ θ₃)))
    let p₂ := Path.stepChain (_root_.congrArg PLift.up
      (_root_.congrArg (fun ξ => G.vcomp (G.hcomp η₁ θ₁) ξ)
        (G.interchange η₂ η₃ θ₂ θ₃)))
    let p₃ := Path.stepChain (_root_.congrArg PLift.up
      (G.interchange η₁ (G.vcomp η₂ η₃) θ₁ (G.vcomp θ₂ θ₃)))
    RwEq (Path.trans (Path.trans p₁ p₂) p₃)
      (Path.trans p₁ (Path.trans p₂ p₃)) := by
  exact rweq_tt _ _ _

/-- The interchange law for three vertically composable pairs, with the first two pairs
composed first. -/
theorem interchange_assoc_left (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj}
    {f₀ f₁ f₂ f₃ : G.Hom a b} {g₀ g₁ g₂ g₃ : G.Hom b c}
    (η₁ : G.TwoCell f₀ f₁) (η₂ : G.TwoCell f₁ f₂) (η₃ : G.TwoCell f₂ f₃)
    (θ₁ : G.TwoCell g₀ g₁) (θ₂ : G.TwoCell g₁ g₂) (θ₃ : G.TwoCell g₂ g₃) :
    G.vcomp (G.hcomp (G.vcomp η₁ η₂) (G.vcomp θ₁ θ₂)) (G.hcomp η₃ θ₃) =
      G.hcomp (G.vcomp η₁ (G.vcomp η₂ η₃))
        (G.vcomp θ₁ (G.vcomp θ₂ θ₃)) := by
  calc
    G.vcomp (G.hcomp (G.vcomp η₁ η₂) (G.vcomp θ₁ θ₂)) (G.hcomp η₃ θ₃)
        = G.vcomp (G.vcomp (G.hcomp η₁ θ₁) (G.hcomp η₂ θ₂))
            (G.hcomp η₃ θ₃) := by
              rw [(G.interchange (η₁ := η₁) (η₂ := η₂) (θ₁ := θ₁) (θ₂ := θ₂)).symm]
    _ = G.hcomp (G.vcomp η₁ (G.vcomp η₂ η₃))
          (G.vcomp θ₁ (G.vcomp θ₂ θ₃)) :=
        interchange_assoc (G := G) η₁ η₂ η₃ θ₁ θ₂ θ₃

/-- The equation `interchange_assoc_left` as a `CellPath`. -/
theorem interchange_assoc_left_nonempty (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj}
    {f₀ f₁ f₂ f₃ : G.Hom a b} {g₀ g₁ g₂ g₃ : G.Hom b c}
    (η₁ : G.TwoCell f₀ f₁) (η₂ : G.TwoCell f₁ f₂) (η₃ : G.TwoCell f₂ f₃)
    (θ₁ : G.TwoCell g₀ g₁) (θ₂ : G.TwoCell g₁ g₂) (θ₃ : G.TwoCell g₂ g₃) :
    Nonempty (CellPath
      (G.vcomp (G.hcomp (G.vcomp η₁ η₂) (G.vcomp θ₁ θ₂)) (G.hcomp η₃ θ₃))
      (G.hcomp (G.vcomp η₁ (G.vcomp η₂ η₃))
        (G.vcomp θ₁ (G.vcomp θ₂ θ₃)))) :=
  ⟨Path.stepChain
    (_root_.congrArg PLift.up
      (interchange_assoc_left (G := G) η₁ η₂ η₃ θ₁ θ₂ θ₃))⟩

/-- Horizontal composition of 2-cells is functorial: the interchange law read from right to
left. -/
theorem hcomp_vcomp (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ f₂ : G.Hom a b} {g₀ g₁ g₂ : G.Hom b c}
    (η₁ : G.TwoCell f₀ f₁) (η₂ : G.TwoCell f₁ f₂)
    (θ₁ : G.TwoCell g₀ g₁) (θ₂ : G.TwoCell g₁ g₂) :
    G.hcomp (G.vcomp η₁ η₂) (G.vcomp θ₁ θ₂) =
      G.vcomp (G.hcomp η₁ θ₁) (G.hcomp η₂ θ₂) := by
  exact (G.interchange (η₁ := η₁) (η₂ := η₂) (θ₁ := θ₁) (θ₂ := θ₂)).symm

/-- The interchange law as a `CellPath`. -/
theorem interchange_nonempty (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ f₂ : G.Hom a b} {g₀ g₁ g₂ : G.Hom b c}
    (η₁ : G.TwoCell f₀ f₁) (η₂ : G.TwoCell f₁ f₂)
    (θ₁ : G.TwoCell g₀ g₁) (θ₂ : G.TwoCell g₁ g₂) :
    Nonempty (CellPath
      (G.vcomp (G.hcomp η₁ θ₁) (G.hcomp η₂ θ₂))
      (G.hcomp (G.vcomp η₁ η₂) (G.vcomp θ₁ θ₂))) :=
  ⟨G.interchangePath η₁ η₂ θ₁ θ₂⟩

/-- Horizontal composition with an identity on the left respects vertical composition. -/
theorem interchange_id_left (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj} {f : G.Hom a b} {g₀ g₁ g₂ : G.Hom b c}
    (θ₁ : G.TwoCell g₀ g₁) (θ₂ : G.TwoCell g₁ g₂) :
    G.vcomp (G.hcomp (G.id₂ f) θ₁) (G.hcomp (G.id₂ f) θ₂) =
      G.hcomp (G.id₂ f) (G.vcomp θ₁ θ₂) := by
  rw [G.interchange (η₁ := G.id₂ f) (η₂ := G.id₂ f) (θ₁ := θ₁) (θ₂ := θ₂)]
  rw [G.vcomp_left_id]

/-- Horizontal composition with an identity on the right respects vertical composition. -/
theorem interchange_id_right (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ f₂ : G.Hom a b} {g : G.Hom b c}
    (η₁ : G.TwoCell f₀ f₁) (η₂ : G.TwoCell f₁ f₂) :
    G.vcomp (G.hcomp η₁ (G.id₂ g)) (G.hcomp η₂ (G.id₂ g)) =
      G.hcomp (G.vcomp η₁ η₂) (G.id₂ g) := by
  rw [G.interchange (η₁ := η₁) (η₂ := η₂) (θ₁ := G.id₂ g) (θ₂ := G.id₂ g)]
  rw [G.vcomp_left_id]

/-- The interchange law for identity 2-cells. -/
theorem interchange_units (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj} (f : G.Hom a b) (g : G.Hom b c) :
    G.vcomp (G.hcomp (G.id₂ f) (G.id₂ g))
        (G.hcomp (G.id₂ f) (G.id₂ g)) =
      G.hcomp (G.id₂ f) (G.id₂ g) := by
  have h := G.interchange (η₁ := G.id₂ f) (η₂ := G.id₂ f)
    (θ₁ := G.id₂ g) (θ₂ := G.id₂ g)
  rw [h, G.vcomp_left_id, G.vcomp_left_id]

/-- Whiskering `η` on the right and then `θ` on the left gives the horizontal composite. -/
theorem vcomp_whiskerRight_whiskerLeft (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ : G.Hom a b} {g₀ g₁ : G.Hom b c}
    (η : G.TwoCell f₀ f₁) (θ : G.TwoCell g₀ g₁) :
    G.vcomp (G.whiskerRight g₀ η) (G.whiskerLeft f₁ θ) =
      G.hcomp η θ := by
  calc G.vcomp (G.whiskerRight g₀ η) (G.whiskerLeft f₁ θ)
      = G.vcomp (G.hcomp η (G.id₂ g₀)) (G.hcomp (G.id₂ f₁) θ) := by
          rw [G.hcomp_id_left, G.hcomp_id_right]
    _ = G.hcomp η θ := interchange_unit G η θ

/-- Whiskering `θ` on the left and then `η` on the right gives the horizontal composite. -/
theorem vcomp_whiskerLeft_whiskerRight (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj} {f₀ f₁ : G.Hom a b} {g₀ g₁ : G.Hom b c}
    (η : G.TwoCell f₀ f₁) (θ : G.TwoCell g₀ g₁) :
    G.vcomp (G.whiskerLeft f₀ θ) (G.whiskerRight g₁ η) =
      G.hcomp η θ := by
  calc G.vcomp (G.whiskerLeft f₀ θ) (G.whiskerRight g₁ η)
      = G.vcomp (G.hcomp (G.id₂ f₀) θ) (G.hcomp η (G.id₂ g₁)) := by
          rw [G.hcomp_id_right, G.hcomp_id_left]
    _ = G.hcomp (G.vcomp (G.id₂ f₀) η) (G.vcomp θ (G.id₂ g₁)) := by
          rw [G.interchange]
    _ = G.hcomp η θ := by
          rw [G.vcomp_left_id, G.vcomp_right_id]

/-- The pentagon holds as an equation. -/
theorem pentagon_nonempty
    (G : InterchangeTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : G.Hom a b) (g : G.Hom b c) (h : G.Hom c d) (k : G.Hom d e) :
    Nonempty (CellPath
      (TwoCategory.pentagonLeftRoute G.toTwoCategory f g h k)
      (TwoCategory.pentagonRightRoute G.toTwoCategory f g h k)) :=
  ⟨G.pentagonPath f g h k⟩

/-- The triangle holds as an equation. -/
theorem triangle_nonempty
    (G : InterchangeTwoCategory (Obj := Obj))
    {a b c : Obj} (f : G.Hom a b) (g : G.Hom b c) :
    Nonempty (CellPath
      (TwoCategory.triangleLeftRoute G.toTwoCategory f g)
      (TwoCategory.triangleRightRoute G.toTwoCategory f g)) :=
  ⟨G.trianglePath f g⟩

/-- The pentagon, the triangle and the interchange law hold as equations.  No tricategory is
defined or constructed. -/
theorem pentagon_triangle_interchange_nonempty
    (G : InterchangeTwoCategory (Obj := Obj))
    {a b c d e : Obj}
    (f : G.Hom a b) (g : G.Hom b c) (h : G.Hom c d) (k : G.Hom d e)
    {a' b' c' : Obj} (f' : G.Hom a' b') (g' : G.Hom b' c')
    {x y z : Obj} {u₀ u₁ u₂ : G.Hom x y} {v₀ v₁ v₂ : G.Hom y z}
    (η₁ : G.TwoCell u₀ u₁) (η₂ : G.TwoCell u₁ u₂)
    (θ₁ : G.TwoCell v₀ v₁) (θ₂ : G.TwoCell v₁ v₂) :
    Nonempty (CellPath
      (TwoCategory.pentagonLeftRoute G.toTwoCategory f g h k)
      (TwoCategory.pentagonRightRoute G.toTwoCategory f g h k))
    ∧ Nonempty (CellPath
      (TwoCategory.triangleLeftRoute G.toTwoCategory f' g')
      (TwoCategory.triangleRightRoute G.toTwoCategory f' g'))
    ∧ Nonempty (CellPath
      (G.vcomp (G.hcomp η₁ θ₁) (G.hcomp η₂ θ₂))
      (G.hcomp (G.vcomp η₁ η₂) (G.vcomp θ₁ θ₂))) := by
  refine ⟨pentagon_nonempty (G := G) f g h k, ?_⟩
  refine ⟨triangle_nonempty (G := G) f' g', ?_⟩
  exact interchange_nonempty (G := G) η₁ η₂ θ₁ θ₂

end InterchangeTwoCategory

/-- The 2-category of computational paths with its interchange law as a `CellPath`. -/
noncomputable def pathInterchangeTwoCategory (A : Type u) :
    InterchangeTwoCategory (Obj := A) where
  toTwoCategory := pathTwoCategory A
  interchange_path := by
    intro a b c f₀ f₁ f₂ g₀ g₁ g₂ η₁ η₂ θ₁ θ₂
    exact Path.stepChain
      (_root_.congrArg PLift.up
        ((pathTwoCategory A).interchange
          (a := a) (b := b) (c := c)
          (f₀ := f₀) (f₁ := f₁) (f₂ := f₂)
          (g₀ := g₀) (g₁ := g₁) (g₂ := g₂)
          (η₁ := η₁) (η₂ := η₂) (θ₁ := θ₁) (θ₂ := θ₂)))

/-- For `pathInterchangeTwoCategory`, the stored interchange 3-cell recovers interchange
by extraction. -/
theorem pathInterchangeTwoCategory_interchange_from_path (A : Type u)
    {a b c : A} {f₀ f₁ f₂ : Path a b} {g₀ g₁ g₂ : Path b c}
    (η₁ : (pathInterchangeTwoCategory A).TwoCell f₀ f₁)
    (η₂ : (pathInterchangeTwoCategory A).TwoCell f₁ f₂)
    (θ₁ : (pathInterchangeTwoCategory A).TwoCell g₀ g₁)
    (θ₂ : (pathInterchangeTwoCategory A).TwoCell g₁ g₂) :
    (pathInterchangeTwoCategory A).vcomp ((pathInterchangeTwoCategory A).hcomp η₁ θ₁)
        ((pathInterchangeTwoCategory A).hcomp η₂ θ₂) =
      (pathInterchangeTwoCategory A).hcomp ((pathInterchangeTwoCategory A).vcomp η₁ η₂)
        ((pathInterchangeTwoCategory A).vcomp θ₁ θ₂) := by
  exact (pathInterchangeTwoCategory A).interchange_from_path η₁ η₂ θ₁ θ₂

/-- Naturality of the associator for the 2-category of paths. -/
theorem pathInterchangeTwoCategory_assoc_natural (A : Type u)
    {a b c d : A}
    {f₀ f₁ : Path a b} {g₀ g₁ : Path b c} {h₀ h₁ : Path c d}
    (η : (pathInterchangeTwoCategory A).TwoCell f₀ f₁)
    (θ : (pathInterchangeTwoCategory A).TwoCell g₀ g₁)
    (ι : (pathInterchangeTwoCategory A).TwoCell h₀ h₁) :
    (pathInterchangeTwoCategory A).vcomp
      ((pathInterchangeTwoCategory A).hcomp ((pathInterchangeTwoCategory A).hcomp η θ) ι)
      ((pathInterchangeTwoCategory A).assoc f₁ g₁ h₁) =
    (pathInterchangeTwoCategory A).vcomp
      ((pathInterchangeTwoCategory A).assoc f₀ g₀ h₀)
      ((pathInterchangeTwoCategory A).hcomp η
        ((pathInterchangeTwoCategory A).hcomp θ ι)) := by
  rfl

/-- Naturality of the associator as a `CellPath`. -/
noncomputable def pathInterchangeTwoCategory_assoc_natural_path (A : Type u)
    {a b c d : A}
    {f₀ f₁ : Path a b} {g₀ g₁ : Path b c} {h₀ h₁ : Path c d}
    (η : (pathInterchangeTwoCategory A).TwoCell f₀ f₁)
    (θ : (pathInterchangeTwoCategory A).TwoCell g₀ g₁)
    (ι : (pathInterchangeTwoCategory A).TwoCell h₀ h₁) :
    CellPath
      ((pathInterchangeTwoCategory A).vcomp
        ((pathInterchangeTwoCategory A).hcomp ((pathInterchangeTwoCategory A).hcomp η θ) ι)
        ((pathInterchangeTwoCategory A).assoc f₁ g₁ h₁))
      ((pathInterchangeTwoCategory A).vcomp
        ((pathInterchangeTwoCategory A).assoc f₀ g₀ h₀)
        ((pathInterchangeTwoCategory A).hcomp η
          ((pathInterchangeTwoCategory A).hcomp θ ι))) :=
  Path.stepChain
    (_root_.congrArg PLift.up
      (pathInterchangeTwoCategory_assoc_natural (A := A) η θ ι))

/-- Forgetting the interchange path recovers the path 2-category. -/
@[simp] theorem pathInterchangeTwoCategory_to_twoCategory (A : Type u) :
    (pathInterchangeTwoCategory A).toTwoCategory = pathTwoCategory A := by
  rfl

/-! ## Former names

`GrayCategory` was the name of `InterchangeTwoCategory`.  The Gray-categories of this file
are `GrayEnrichedCategory`. -/

@[deprecated InterchangeTwoCategory (since := "2026-12-23"), reducible]
alias GrayCategory := InterchangeTwoCategory
@[deprecated InterchangeTwoCategory.interchangePath (since := "2026-12-23"), reducible]
alias GrayCategory.interchangePath := InterchangeTwoCategory.interchangePath
@[deprecated InterchangeTwoCategory.pentagonPath (since := "2026-12-23"), reducible]
alias GrayCategory.pentagonPath := InterchangeTwoCategory.pentagonPath
@[deprecated InterchangeTwoCategory.trianglePath (since := "2026-12-23"), reducible]
alias GrayCategory.trianglePath := InterchangeTwoCategory.trianglePath
@[deprecated InterchangeTwoCategory.interchange_from_path (since := "2026-12-23")]
alias GrayCategory.gray_interchange_from_path :=
  InterchangeTwoCategory.interchange_from_path
@[deprecated InterchangeTwoCategory.interchangePath_of_interchange (since := "2026-12-23"), reducible]
alias GrayCategory.gray_interchange_path_from_interchange :=
  InterchangeTwoCategory.interchangePath_of_interchange
@[deprecated InterchangeTwoCategory.interchange_unit (since := "2026-12-23")]
alias GrayCategory.gray_interchange_unit := InterchangeTwoCategory.interchange_unit
@[deprecated InterchangeTwoCategory.interchange_assoc (since := "2026-12-23")]
alias GrayCategory.gray_interchange_assoc := InterchangeTwoCategory.interchange_assoc
@[deprecated InterchangeTwoCategory.interchange_assoc_path (since := "2026-12-23"), reducible]
alias GrayCategory.gray_interchange_assoc_path :=
  InterchangeTwoCategory.interchange_assoc_path
@[deprecated InterchangeTwoCategory.interchange_assoc_rweq (since := "2026-12-23"), reducible]
alias GrayCategory.gray_interchange_assoc_rweq :=
  InterchangeTwoCategory.interchange_assoc_rweq
@[deprecated InterchangeTwoCategory.interchange_assoc_left (since := "2026-12-23")]
alias GrayCategory.gray_tensor_assoc := InterchangeTwoCategory.interchange_assoc_left
@[deprecated InterchangeTwoCategory.interchange_assoc_left_nonempty (since := "2026-12-23")]
alias GrayCategory.gray_tensor_product_associative_nonempty :=
  InterchangeTwoCategory.interchange_assoc_left_nonempty
@[deprecated InterchangeTwoCategory.hcomp_vcomp (since := "2026-12-23")]
alias GrayCategory.gray_tensor_functorial := InterchangeTwoCategory.hcomp_vcomp
@[deprecated InterchangeTwoCategory.interchange_nonempty (since := "2026-12-23")]
alias GrayCategory.gray_interchange_nonempty :=
  InterchangeTwoCategory.interchange_nonempty
@[deprecated InterchangeTwoCategory.interchange_id_left (since := "2026-12-23")]
alias GrayCategory.gray_interchange_id_left :=
  InterchangeTwoCategory.interchange_id_left
@[deprecated InterchangeTwoCategory.interchange_id_right (since := "2026-12-23")]
alias GrayCategory.gray_interchange_id_right :=
  InterchangeTwoCategory.interchange_id_right
@[deprecated InterchangeTwoCategory.interchange_units (since := "2026-12-23")]
alias GrayCategory.gray_interchange_units := InterchangeTwoCategory.interchange_units
@[deprecated InterchangeTwoCategory.vcomp_whiskerRight_whiskerLeft (since := "2026-12-23")]
alias GrayCategory.gray_tensor_naturality :=
  InterchangeTwoCategory.vcomp_whiskerRight_whiskerLeft
@[deprecated InterchangeTwoCategory.vcomp_whiskerLeft_whiskerRight (since := "2026-12-23")]
alias GrayCategory.gray_tensor_naturality' :=
  InterchangeTwoCategory.vcomp_whiskerLeft_whiskerRight
@[deprecated InterchangeTwoCategory.pentagon_nonempty (since := "2026-12-23")]
alias GrayCategory.gray_to_tricategory_pentagon_nonempty :=
  InterchangeTwoCategory.pentagon_nonempty
@[deprecated InterchangeTwoCategory.triangle_nonempty (since := "2026-12-23")]
alias GrayCategory.gray_to_tricategory_triangle_nonempty :=
  InterchangeTwoCategory.triangle_nonempty
@[deprecated InterchangeTwoCategory.pentagon_triangle_interchange_nonempty (since := "2026-12-23")]
alias GrayCategory.gray_to_tricategory_full_coherence_data :=
  InterchangeTwoCategory.pentagon_triangle_interchange_nonempty

@[deprecated pathInterchangeTwoCategory (since := "2026-12-23"), reducible]
alias pathGrayCategory := pathInterchangeTwoCategory

@[deprecated pathInterchangeTwoCategory_interchange_from_path (since := "2026-12-23")]
alias pathGrayCategory_interchange_from_path :=
  pathInterchangeTwoCategory_interchange_from_path

@[deprecated pathInterchangeTwoCategory_assoc_natural (since := "2026-12-23")]
alias pathGrayCategory_tensor_assoc := pathInterchangeTwoCategory_assoc_natural

@[deprecated pathInterchangeTwoCategory_assoc_natural_path (since := "2026-12-23"), reducible]
alias pathGrayCategory_tensor_assoc_path := pathInterchangeTwoCategory_assoc_natural_path

@[deprecated pathInterchangeTwoCategory_to_twoCategory (since := "2026-12-23")]
alias pathGrayCategory_to_twoCategory := pathInterchangeTwoCategory_to_twoCategory

end Path
end ComputationalPaths
