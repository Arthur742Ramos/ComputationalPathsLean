/-
# Strict 2-categories and bicategories

This module defines strict 2-categories, bicategories, lax functors, pseudofunctors, lax
transformations, modifications, adjunctions, 2-monads and their algebras, with all their laws,
and proves three classical theorems about them.

## Key Results

| Definition/Theorem                    | Description                                    |
|--------------------------------------|------------------------------------------------|
| `StrictTwoCategory`                  | Strict 2-categories                            |
| `BicategoryData`                     | Bicategories                                   |
| `PentagonAxiom`, `TriangleAxiom`     | The two axioms, as equations between 2-cells   |
| `LaxFunctor`, `PseudoFunctor`        | Lax functors and pseudofunctors                |
| `LaxNatTransformation`, `Modification` | Transformations and modifications            |
| `BicategoryData.evaluation_isBiequivalence` | Every bicategory is biequivalent to a strict 2-category |
| `BicategoryData.Canonical.eval_unique` | Any two parallel canonical 2-cells are equal |
| `mates_bijection`                    | The mates correspondence is a bijection        |
| `TwoMonad`, `PseudoAlgebra`, `LaxAlgebra` | 2-monads and their algebras               |
| `doctrinal_mates_bijection`          | The bijection of cells behind doctrinal adjunction |
| `twoCat_yoneda_locally_ff`           | The Yoneda lemma for 2-cells between 1-cells   |

## What "coherence" means here

`bicategory_coherence` and `free_bicategory_coherence` are theorems about an arbitrary
bicategory.  The second compares 2-cells built from associators and unitors only, between two
given bracketed words.  It doesn't cover a diagram that contains other 2-cells, or one that is
closed only because two different words denote the same 1-cell.  Neither theorem is about
rewriting: that any two computations made of beta and eta steps agree is
`TypedPath.PathEq.coherence`, in `Path/TypeTheory/TypedPath/Coherence.lean`.

## What is only recorded

Several names in the later sections promise more than they hold: strictification of
pseudo-algebras (Power), flexible and cofibrant replacement, doctrinal adjunction beyond the
bijection above, and the Eilenberg–Moore 2-category.  Their docstrings say what they are.  A
`TwoPathCertificate x x` made by `TwoPathCertificate.refl` says nothing about `x`.

## References

* Bénabou, *Introduction to Bicategories*
* Johnson and Yau, *2-Dimensional Categories*
* Kelly–Street, *Review of the elements of 2-categories*
* Mac Lane–Paré, *Coherence for bicategories and indexed categories*
* Power, *A general coherence result*
* Blackwell–Kelly–Power, *Two-dimensional monad theory*
-/

import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths

open List
open ComputationalPaths.Path

universe u v w

/-! ## Structured computational certificates -/

/-- A computational path from `lhs` to `rhs`.  The field `rewrite` relates the path to itself
and adds nothing. -/
structure TwoPathCertificate {α : Type u} (lhs rhs : α) where
  /-- The displayed computational path. -/
  path : Path lhs rhs
  /-- Rewrite evidence for the displayed path. -/
  rewrite : RwEq path path

/-- Reflexive certificate for a displayed expression. -/
noncomputable def TwoPathCertificate.refl {α : Type u} (x : α) :
    TwoPathCertificate x x where
  path := Path.refl x
  rewrite := RwEq.refl _

-- ============================================================
-- §1  2-Categorical Rewrite Steps
-- ============================================================

/-- Names for the operations of a 2-category, tagged with objects.  No reduction relation is
attached to them. -/
inductive TwoCategoryStep (Obj : Type u) : Type u where
  | horizontalComp  : Obj → Obj → Obj → TwoCategoryStep Obj
  | verticalComp    : Obj → Obj → Obj → TwoCategoryStep Obj
  | interchange     : Obj → Obj → Obj → TwoCategoryStep Obj
  | associatorLR    : Obj → Obj → Obj → TwoCategoryStep Obj
  | leftUnitor      : Obj → TwoCategoryStep Obj
  | rightUnitor     : Obj → TwoCategoryStep Obj
  | matesCorr       : Obj → Obj → TwoCategoryStep Obj
  deriving Repr, BEq

-- ============================================================
-- §2  Strict 2-Category
-- ============================================================

/-- A strict 2-category: a category enriched over the category of categories (Kelly and
Street).  1-cells form a category, 2-cells form a category under vertical composition, and
horizontal composition is a functor that is strictly associative and unital.  The last three
laws compare 2-cells whose boundaries agree only by `assoc₁`, `leftId₁` and `rightId₁`, so
they are heterogeneous equalities. -/
structure StrictTwoCategory where
  Obj   : Type u
  Hom   : Obj → Obj → Type v
  TwoHom : {a b : Obj} → Hom a b → Hom a b → Type w
  id₁   : (a : Obj) → Hom a a
  comp₁ : {a b c : Obj} → Hom a b → Hom b c → Hom a c
  id₂   : {a b : Obj} → (f : Hom a b) → TwoHom f f
  vcomp : {a b : Obj} → {f g h : Hom a b} → TwoHom f g → TwoHom g h → TwoHom f h
  hcomp : {a b c : Obj} → {f f' : Hom a b} → {g g' : Hom b c} →
          TwoHom f f' → TwoHom g g' → TwoHom (comp₁ f g) (comp₁ f' g')
  -- Strict associativity and units for 1-cells
  assoc₁ : {a b c d : Obj} → (f : Hom a b) → (g : Hom b c) → (h : Hom c d) →
            comp₁ (comp₁ f g) h = comp₁ f (comp₁ g h)
  leftId₁ : {a b : Obj} → (f : Hom a b) → comp₁ (id₁ a) f = f
  rightId₁ : {a b : Obj} → (f : Hom a b) → comp₁ f (id₁ b) = f
  -- Vertical composition is a category
  vcomp_assoc : ∀ {a b : Obj} {f g h k : Hom a b}
    (α : TwoHom f g) (β : TwoHom g h) (γ : TwoHom h k),
    vcomp (vcomp α β) γ = vcomp α (vcomp β γ)
  id_vcomp : ∀ {a b : Obj} {f g : Hom a b} (α : TwoHom f g), vcomp (id₂ f) α = α
  vcomp_id : ∀ {a b : Obj} {f g : Hom a b} (α : TwoHom f g), vcomp α (id₂ g) = α
  -- Horizontal composition is a functor
  hcomp_id : ∀ {a b c : Obj} (f : Hom a b) (g : Hom b c),
    hcomp (id₂ f) (id₂ g) = id₂ (comp₁ f g)
  interchange : ∀ {a b c : Obj} {f f' f'' : Hom a b} {g g' g'' : Hom b c}
    (α : TwoHom f f') (β : TwoHom f' f'') (γ : TwoHom g g') (δ : TwoHom g' g''),
    vcomp (hcomp α γ) (hcomp β δ) = hcomp (vcomp α β) (vcomp γ δ)
  -- Horizontal composition is strictly associative and unital
  hcomp_assoc : ∀ {a b c d : Obj} {f f' : Hom a b} {g g' : Hom b c} {h h' : Hom c d}
    (α : TwoHom f f') (β : TwoHom g g') (γ : TwoHom h h'),
    HEq (hcomp (hcomp α β) γ) (hcomp α (hcomp β γ))
  id_hcomp : ∀ {a b : Obj} {f g : Hom a b} (α : TwoHom f g),
    HEq (hcomp (id₂ (id₁ a)) α) α
  hcomp_id₁ : ∀ {a b : Obj} {f g : Hom a b} (α : TwoHom f g),
    HEq (hcomp α (id₂ (id₁ b))) α

namespace StrictTwoCategory

variable (C : StrictTwoCategory.{u, v, w})

/-- The identity 2-cell along an equation between 1-cells. -/
def eqCell {a b : C.Obj} {f g : C.Hom a b} (h : f = g) : C.TwoHom f g :=
  h ▸ C.id₂ f

@[simp] theorem eqCell_rfl {a b : C.Obj} (f : C.Hom a b) : C.eqCell (rfl : f = f) = C.id₂ f :=
  rfl

theorem eqCell_trans {a b : C.Obj} {f g h : C.Hom a b} (p : f = g) (q : g = h) :
    C.vcomp (C.eqCell p) (C.eqCell q) = C.eqCell (p.trans q) := by
  subst p; subst q
  exact C.id_vcomp _

theorem eqCell_trans_assoc {a b : C.Obj} {f g h k : C.Hom a b} (p : f = g) (q : g = h)
    (α : C.TwoHom h k) :
    C.vcomp (C.eqCell p) (C.vcomp (C.eqCell q) α) = C.vcomp (C.eqCell (p.trans q)) α := by
  rw [← C.vcomp_assoc, C.eqCell_trans]

theorem hcomp_eqCell {a b c : C.Obj} {f f' : C.Hom a b} {g g' : C.Hom b c}
    (p : f = f') (q : g = g') :
    C.hcomp (C.eqCell p) (C.eqCell q) = C.eqCell (by rw [p, q]) := by
  subst p; subst q
  exact C.hcomp_id _ _

theorem whiskerRight_vcomp {a b c : C.Obj} {f f' f'' : C.Hom a b} (g : C.Hom b c)
    (α : C.TwoHom f f') (β : C.TwoHom f' f'') :
    C.hcomp (C.vcomp α β) (C.id₂ g) =
      C.vcomp (C.hcomp α (C.id₂ g)) (C.hcomp β (C.id₂ g)) := by
  rw [C.interchange, C.id_vcomp]

theorem whiskerLeft_vcomp {a b c : C.Obj} (f : C.Hom a b) {g g' g'' : C.Hom b c}
    (α : C.TwoHom g g') (β : C.TwoHom g' g'') :
    C.hcomp (C.id₂ f) (C.vcomp α β) =
      C.vcomp (C.hcomp (C.id₂ f) α) (C.hcomp (C.id₂ f) β) := by
  rw [C.interchange, C.id_vcomp]

/-- A heterogeneous equality of 2-cells is a commuting square with identity sides. -/
theorem square_of_heq {a b : C.Obj} {f g f' g' : C.Hom a b} (hf : f = f') (hg : g = g')
    {α : C.TwoHom f g} {β : C.TwoHom f' g'} (h : HEq α β) :
    C.vcomp α (C.eqCell hg) = C.vcomp (C.eqCell hf) β := by
  subst hf; subst hg
  rw [eq_of_heq h]
  exact (C.vcomp_id β).trans (C.id_vcomp β).symm

/-- The converse of `square_of_heq`. -/
theorem heq_of_square {a b : C.Obj} {f g f' g' : C.Hom a b} (hf : f = f') (hg : g = g')
    {α : C.TwoHom f g} {β : C.TwoHom f' g'}
    (h : C.vcomp α (C.eqCell hg) = C.vcomp (C.eqCell hf) β) : HEq α β := by
  subst hf; subst hg
  exact heq_of_eq ((C.vcomp_id α).symm.trans (h.trans (C.id_vcomp β)))

/-- The Eckmann–Hilton argument: 2-cells from an identity 1-cell to itself commute. -/
theorem endo_id₁_comm {a : C.Obj} (α β : C.TwoHom (C.id₁ a) (C.id₁ a)) :
    C.vcomp α β = C.vcomp β α := by
  have e : C.comp₁ (C.id₁ a) (C.id₁ a) = C.id₁ a := C.leftId₁ _
  have key : ∀ γ δ : C.TwoHom (C.id₁ a) (C.id₁ a),
      HEq (C.vcomp (C.hcomp γ (C.id₂ (C.id₁ a))) (C.hcomp (C.id₂ (C.id₁ a)) δ))
        (C.vcomp γ δ) ∧
      HEq (C.vcomp (C.hcomp (C.id₂ (C.id₁ a)) δ) (C.hcomp γ (C.id₂ (C.id₁ a))))
        (C.vcomp δ γ) := by
    intro γ δ
    have hγ := C.hcomp_id₁ γ
    have hδ := C.id_hcomp δ
    revert hγ hδ
    generalize C.hcomp γ (C.id₂ (C.id₁ a)) = x
    generalize C.hcomp (C.id₂ (C.id₁ a)) δ = y
    revert x y
    rw [e]
    intro x y hx hy
    rw [eq_of_heq hx, eq_of_heq hy]
    exact ⟨HEq.rfl, HEq.rfl⟩
  have h1 : C.vcomp (C.hcomp α (C.id₂ (C.id₁ a))) (C.hcomp (C.id₂ (C.id₁ a)) β) =
      C.vcomp (C.hcomp (C.id₂ (C.id₁ a)) β) (C.hcomp α (C.id₂ (C.id₁ a))) := by
    rw [C.interchange, C.interchange, C.id_vcomp, C.id_vcomp, C.vcomp_id, C.vcomp_id]
  exact eq_of_heq ((key α β).1.symm.trans ((heq_of_eq h1).trans (key α β).2))

end StrictTwoCategory

/-- The interchange law as a class.  It is a field of `StrictTwoCategory`, so every strict
2-category is an instance. -/
class HasInterchange (C : StrictTwoCategory) where
  interchange : ∀ {a b c : C.Obj} {f f' f'' : C.Hom a b} {g g' g'' : C.Hom b c}
    (α : C.TwoHom f f') (β : C.TwoHom f' f'') (γ : C.TwoHom g g') (δ : C.TwoHom g' g''),
    C.vcomp (C.hcomp α γ) (C.hcomp β δ) =
    C.hcomp (C.vcomp α β) (C.vcomp γ δ)

instance (C : StrictTwoCategory) : HasInterchange C := ⟨C.interchange⟩

/-- Interchange law in a strict 2-category. -/
theorem strict_interchange (C : StrictTwoCategory) [HasInterchange C]
    {a b c : C.Obj} {f f' f'' : C.Hom a b} {g g' g'' : C.Hom b c}
    (α : C.TwoHom f f') (β : C.TwoHom f' f'') (γ : C.TwoHom g g') (δ : C.TwoHom g' g'') :
    C.vcomp (C.hcomp α γ) (C.hcomp β δ) =
    C.hcomp (C.vcomp α β) (C.vcomp γ δ) :=
  HasInterchange.interchange α β γ δ

-- ============================================================
-- §3  Bicategory
-- ============================================================

/-- A bicategory (Bénabou; Johnson and Yau, Definition 2.1.3), with composition written in
diagrammatic order.  Composition of 1-cells is associative and unital up to invertible
natural 2-cells, and the pentagon and the triangle commute as equations between 2-cells. -/
structure BicategoryData where
  Obj   : Type u
  Hom   : Obj → Obj → Type v
  TwoHom : {a b : Obj} → Hom a b → Hom a b → Type w
  id₁   : (a : Obj) → Hom a a
  comp₁ : {a b c : Obj} → Hom a b → Hom b c → Hom a c
  id₂   : {a b : Obj} → (f : Hom a b) → TwoHom f f
  vcomp : {a b : Obj} → {f g h : Hom a b} → TwoHom f g → TwoHom g h → TwoHom f h
  hcomp : {a b c : Obj} → {f f' : Hom a b} → {g g' : Hom b c} →
          TwoHom f f' → TwoHom g g' → TwoHom (comp₁ f g) (comp₁ f' g')
  vcomp_assoc : ∀ {a b : Obj} {f g h k : Hom a b}
    (α : TwoHom f g) (β : TwoHom g h) (γ : TwoHom h k),
    vcomp (vcomp α β) γ = vcomp α (vcomp β γ)
  id_vcomp : ∀ {a b : Obj} {f g : Hom a b} (α : TwoHom f g), vcomp (id₂ f) α = α
  vcomp_id : ∀ {a b : Obj} {f g : Hom a b} (α : TwoHom f g), vcomp α (id₂ g) = α
  hcomp_id : ∀ {a b c : Obj} (f : Hom a b) (g : Hom b c),
    hcomp (id₂ f) (id₂ g) = id₂ (comp₁ f g)
  interchange : ∀ {a b c : Obj} {f f' f'' : Hom a b} {g g' g'' : Hom b c}
    (α : TwoHom f f') (β : TwoHom f' f'') (γ : TwoHom g g') (δ : TwoHom g' g''),
    vcomp (hcomp α γ) (hcomp β δ) = hcomp (vcomp α β) (vcomp γ δ)
  /-- The associator and its inverse. -/
  assocHom : {a b c d : Obj} → (f : Hom a b) → (g : Hom b c) → (h : Hom c d) →
    TwoHom (comp₁ (comp₁ f g) h) (comp₁ f (comp₁ g h))
  assocInv : {a b c d : Obj} → (f : Hom a b) → (g : Hom b c) → (h : Hom c d) →
    TwoHom (comp₁ f (comp₁ g h)) (comp₁ (comp₁ f g) h)
  assoc_hom_inv : ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    vcomp (assocHom f g h) (assocInv f g h) = id₂ _
  assoc_inv_hom : ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    vcomp (assocInv f g h) (assocHom f g h) = id₂ _
  /-- The left unitor and its inverse. -/
  leftHom : {a b : Obj} → (f : Hom a b) → TwoHom (comp₁ (id₁ a) f) f
  leftInv : {a b : Obj} → (f : Hom a b) → TwoHom f (comp₁ (id₁ a) f)
  left_hom_inv : ∀ {a b : Obj} (f : Hom a b), vcomp (leftHom f) (leftInv f) = id₂ _
  left_inv_hom : ∀ {a b : Obj} (f : Hom a b), vcomp (leftInv f) (leftHom f) = id₂ _
  /-- The right unitor and its inverse. -/
  rightHom : {a b : Obj} → (f : Hom a b) → TwoHom (comp₁ f (id₁ b)) f
  rightInv : {a b : Obj} → (f : Hom a b) → TwoHom f (comp₁ f (id₁ b))
  right_hom_inv : ∀ {a b : Obj} (f : Hom a b), vcomp (rightHom f) (rightInv f) = id₂ _
  right_inv_hom : ∀ {a b : Obj} (f : Hom a b), vcomp (rightInv f) (rightHom f) = id₂ _
  assoc_natural : ∀ {a b c d : Obj} {f f' : Hom a b} {g g' : Hom b c} {h h' : Hom c d}
    (α : TwoHom f f') (β : TwoHom g g') (γ : TwoHom h h'),
    vcomp (hcomp (hcomp α β) γ) (assocHom f' g' h') =
      vcomp (assocHom f g h) (hcomp α (hcomp β γ))
  left_natural : ∀ {a b : Obj} {f g : Hom a b} (α : TwoHom f g),
    vcomp (hcomp (id₂ (id₁ a)) α) (leftHom g) = vcomp (leftHom f) α
  right_natural : ∀ {a b : Obj} {f g : Hom a b} (α : TwoHom f g),
    vcomp (hcomp α (id₂ (id₁ b))) (rightHom g) = vcomp (rightHom f) α
  pentagon : ∀ {a b c d e : Obj}
    (f : Hom a b) (g : Hom b c) (h : Hom c d) (k : Hom d e),
    vcomp (hcomp (assocHom f g h) (id₂ k))
        (vcomp (assocHom f (comp₁ g h) k) (hcomp (id₂ f) (assocHom g h k))) =
      vcomp (assocHom (comp₁ f g) h k) (assocHom f g (comp₁ h k))
  triangle : ∀ {a b c : Obj} (f : Hom a b) (g : Hom b c),
    vcomp (assocHom f (id₁ b) g) (hcomp (id₂ f) (leftHom g)) = hcomp (rightHom f) (id₂ g)

/-- An invertible 2-cell of the shape of an associator. -/
structure Associator (B : BicategoryData) {a b c d : B.Obj}
    (f : B.Hom a b) (g : B.Hom b c) (h : B.Hom c d) where
  forward : B.TwoHom (B.comp₁ (B.comp₁ f g) h) (B.comp₁ f (B.comp₁ g h))
  inverse : B.TwoHom (B.comp₁ f (B.comp₁ g h)) (B.comp₁ (B.comp₁ f g) h)
  forward_inverse : B.vcomp forward inverse = B.id₂ _
  inverse_forward : B.vcomp inverse forward = B.id₂ _

/-- An invertible 2-cell of the shape of a left unitor. -/
structure LeftUnitor (B : BicategoryData) {a b : B.Obj} (f : B.Hom a b) where
  forward : B.TwoHom (B.comp₁ (B.id₁ a) f) f
  inverse : B.TwoHom f (B.comp₁ (B.id₁ a) f)
  forward_inverse : B.vcomp forward inverse = B.id₂ _
  inverse_forward : B.vcomp inverse forward = B.id₂ _

/-- An invertible 2-cell of the shape of a right unitor. -/
structure RightUnitor (B : BicategoryData) {a b : B.Obj} (f : B.Hom a b) where
  forward : B.TwoHom (B.comp₁ f (B.id₁ b)) f
  inverse : B.TwoHom f (B.comp₁ f (B.id₁ b))
  forward_inverse : B.vcomp forward inverse = B.id₂ _
  inverse_forward : B.vcomp inverse forward = B.id₂ _

/-- Pentagon axiom for a family of associators: the two composites from `((f g) h) k` to
`f (g (h k))` are equal 2-cells. -/
def PentagonAxiom (B : BicategoryData)
    (assoc : {a b c d : B.Obj} → (f : B.Hom a b) → (g : B.Hom b c) → (h : B.Hom c d) →
             Associator B f g h) : Prop :=
  ∀ {a b c d e : B.Obj} (f : B.Hom a b) (g : B.Hom b c) (h : B.Hom c d) (k : B.Hom d e),
    B.vcomp (B.hcomp (assoc f g h).forward (B.id₂ k))
        (B.vcomp (assoc f (B.comp₁ g h) k).forward
          (B.hcomp (B.id₂ f) (assoc g h k).forward)) =
      B.vcomp (assoc (B.comp₁ f g) h k).forward (assoc f g (B.comp₁ h k)).forward

/-- Triangle axiom for families of associators and unitors: the two composites from
`(f 1) g` to `f g` are equal 2-cells. -/
def TriangleAxiom (B : BicategoryData)
    (assoc : {a b c d : B.Obj} → (f : B.Hom a b) → (g : B.Hom b c) → (h : B.Hom c d) →
             Associator B f g h)
    (lunit : {a b : B.Obj} → (f : B.Hom a b) → LeftUnitor B f)
    (runit : {a b : B.Obj} → (f : B.Hom a b) → RightUnitor B f) : Prop :=
  ∀ {a b c : B.Obj} (f : B.Hom a b) (g : B.Hom b c),
    B.vcomp (assoc f (B.id₁ b) g).forward (B.hcomp (B.id₂ f) (lunit g).forward) =
      B.hcomp (runit f).forward (B.id₂ g)

namespace BicategoryData

/-- Vertical composition of 2-cells. -/
local infixr:80 " ≫ " => BicategoryData.vcomp _
/-- Horizontal composition of 2-cells. -/
local infixr:81 " ◫ " => BicategoryData.hcomp _
/-- Composition of 1-cells. -/
local infixr:82 " ⊚ " => BicategoryData.comp₁ _
/-- Identity 2-cells. -/
local notation "𝟙" => BicategoryData.id₂ _

variable (B : BicategoryData.{u, v, w})

/-- The associator of a bicategory. -/
def associator {a b c d : B.Obj} (f : B.Hom a b) (g : B.Hom b c) (h : B.Hom c d) :
    Associator B f g h :=
  ⟨B.assocHom f g h, B.assocInv f g h, B.assoc_hom_inv f g h, B.assoc_inv_hom f g h⟩

/-- The left unitor of a bicategory. -/
def leftUnitor {a b : B.Obj} (f : B.Hom a b) : LeftUnitor B f :=
  ⟨B.leftHom f, B.leftInv f, B.left_hom_inv f, B.left_inv_hom f⟩

/-- The right unitor of a bicategory. -/
def rightUnitor {a b : B.Obj} (f : B.Hom a b) : RightUnitor B f :=
  ⟨B.rightHom f, B.rightInv f, B.right_hom_inv f, B.right_inv_hom f⟩

theorem pentagonAxiom : PentagonAxiom B B.associator := B.pentagon

theorem triangleAxiom : TriangleAxiom B B.associator B.leftUnitor B.rightUnitor := B.triangle

variable {B}
variable {a b c d e : B.Obj}

theorem assoc_natural_assoc {f f' : B.Hom a b} {g g' : B.Hom b c} {h h' : B.Hom c d}
    {k : B.Hom a d} (α : B.TwoHom f f') (β : B.TwoHom g g') (γ : B.TwoHom h h')
    (δ : B.TwoHom (f' ⊚ (g' ⊚ h')) k) :
    ((α ◫ β) ◫ γ) ≫ (B.assocHom f' g' h' ≫ δ) = B.assocHom f g h ≫ ((α ◫ (β ◫ γ)) ≫ δ) := by
  rw [← B.vcomp_assoc, B.assoc_natural, B.vcomp_assoc]

theorem hom_inv_cancel (f : B.Hom a b) (g : B.Hom b c) (h : B.Hom c d) {k : B.Hom a d}
    (δ : B.TwoHom ((f ⊚ g) ⊚ h) k) : B.assocHom f g h ≫ (B.assocInv f g h ≫ δ) = δ := by
  rw [← B.vcomp_assoc, B.assoc_hom_inv, B.id_vcomp]

theorem inv_hom_cancel (f : B.Hom a b) (g : B.Hom b c) (h : B.Hom c d) {k : B.Hom a d}
    (δ : B.TwoHom (f ⊚ (g ⊚ h)) k) : B.assocInv f g h ≫ (B.assocHom f g h ≫ δ) = δ := by
  rw [← B.vcomp_assoc, B.assoc_inv_hom, B.id_vcomp]

theorem interchange_assoc {f f' f'' : B.Hom a b} {g g' g'' : B.Hom b c} {k : B.Hom a c}
    (α : B.TwoHom f f') (β : B.TwoHom f' f'') (γ : B.TwoHom g g') (δ : B.TwoHom g' g'')
    (ε : B.TwoHom (f'' ⊚ g'') k) :
    (α ◫ γ) ≫ ((β ◫ δ) ≫ ε) = ((α ≫ β) ◫ (γ ≫ δ)) ≫ ε := by
  rw [← B.vcomp_assoc, B.interchange]

/-- Whiskering on the right respects vertical composition. -/
theorem whiskerRight_vcomp {f f' f'' : B.Hom a b} (g : B.Hom b c)
    (α : B.TwoHom f f') (β : B.TwoHom f' f'') :
    (α ≫ β) ◫ B.id₂ g = (α ◫ B.id₂ g) ≫ (β ◫ B.id₂ g) := by
  rw [B.interchange, B.id_vcomp]

/-- Whiskering on the left respects vertical composition. -/
theorem whiskerLeft_vcomp (f : B.Hom a b) {g g' g'' : B.Hom b c}
    (α : B.TwoHom g g') (β : B.TwoHom g' g'') :
    B.id₂ f ◫ (α ≫ β) = (B.id₂ f ◫ α) ≫ (B.id₂ f ◫ β) := by
  rw [B.interchange, B.id_vcomp]

theorem pentagon_assoc {k' : B.Hom a e} (f : B.Hom a b) (g : B.Hom b c) (h : B.Hom c d)
    (k : B.Hom d e) (δ : B.TwoHom (f ⊚ (g ⊚ (h ⊚ k))) k') :
    (B.assocHom f g h ◫ B.id₂ k) ≫ (B.assocHom f (g ⊚ h) k ≫
        ((B.id₂ f ◫ B.assocHom g h k) ≫ δ)) =
      B.assocHom (f ⊚ g) h k ≫ (B.assocHom f g (h ⊚ k) ≫ δ) := by
  rw [← B.vcomp_assoc, ← B.vcomp_assoc, ← B.vcomp_assoc, B.vcomp_assoc (B.hcomp _ _), B.pentagon,
    B.vcomp_assoc]

/-- An invertible 2-cell can be cancelled on the left. -/
theorem cancel_left {f g h : B.Hom a b} {α : B.TwoHom f g} {α' : B.TwoHom g f}
    (hα : α' ≫ α = B.id₂ g) {β γ : B.TwoHom g h} (h' : α ≫ β = α ≫ γ) : β = γ := by
  rw [← B.id_vcomp β, ← B.id_vcomp γ, ← hα, B.vcomp_assoc, B.vcomp_assoc, h']

/-- An invertible 2-cell can be cancelled on the right. -/
theorem cancel_right {f g h : B.Hom a b} {α : B.TwoHom g h} {α' : B.TwoHom h g}
    (hα : α ≫ α' = B.id₂ g) {β γ : B.TwoHom f g} (h' : β ≫ α = γ ≫ α) : β = γ := by
  rw [← B.vcomp_id β, ← B.vcomp_id γ, ← hα, ← B.vcomp_assoc, ← B.vcomp_assoc, h']

/-- Whiskering with an identity 1-cell on the left is faithful. -/
theorem whisker_id_left_cancel {f g : B.Hom a b} {α β : B.TwoHom f g}
    (h : B.id₂ (B.id₁ a) ◫ α = B.id₂ (B.id₁ a) ◫ β) : α = β := by
  apply cancel_left (B.left_inv_hom f)
  rw [← B.left_natural, ← B.left_natural, h]

/-- Whiskering with an identity 1-cell on the right is faithful. -/
theorem whisker_id_right_cancel {f g : B.Hom a b} {α β : B.TwoHom f g}
    (h : α ◫ B.id₂ (B.id₁ b) = β ◫ B.id₂ (B.id₁ b)) : α = β := by
  apply cancel_left (B.right_inv_hom f)
  rw [← B.right_natural, ← B.right_natural, h]

theorem whiskerRight_inv {f f' : B.Hom a b} {α : B.TwoHom f f'} {α' : B.TwoHom f' f}
    (h : α ≫ α' = B.id₂ f) (g : B.Hom b c) :
    (α ◫ B.id₂ g) ≫ (α' ◫ B.id₂ g) = B.id₂ (f ⊚ g) := by
  rw [← whiskerRight_vcomp, h, B.hcomp_id]

theorem whiskerLeft_inv {g g' : B.Hom b c} {α : B.TwoHom g g'} {α' : B.TwoHom g' g}
    (h : α ≫ α' = B.id₂ g) (f : B.Hom a b) :
    (B.id₂ f ◫ α) ≫ (B.id₂ f ◫ α') = B.id₂ (f ⊚ g) := by
  rw [← whiskerLeft_vcomp, h, B.hcomp_id]

/-- Kelly's first redundant axiom: the associator followed by the left unitor of a composite
is the whiskered left unitor. -/
theorem assoc_left (g : B.Hom a b) (h : B.Hom b c) :
    B.assocHom (B.id₁ a) g h ≫ B.leftHom (g ⊚ h) = B.leftHom g ◫ B.id₂ h := by
  apply whisker_id_left_cancel
  apply cancel_left (B.assoc_inv_hom (B.id₁ a) (B.id₁ a ⊚ g) h)
  apply cancel_left (whiskerRight_inv (B.assoc_inv_hom (B.id₁ a) (B.id₁ a) g) h)
  rw [whiskerLeft_vcomp, pentagon_assoc, B.triangle, ← B.hcomp_id g h, ← B.assoc_natural,
    ← B.assoc_natural, ← B.vcomp_assoc (B.hcomp _ _), ← whiskerRight_vcomp, B.triangle]

/-- Kelly's second redundant axiom: the associator followed by the whiskered right unitor is
the right unitor of a composite. -/
theorem assoc_right (f : B.Hom a b) (g : B.Hom b c) :
    B.assocHom f g (B.id₁ c) ≫ (B.id₂ f ◫ B.rightHom g) = B.rightHom (f ⊚ g) := by
  apply whisker_id_right_cancel
  apply cancel_right (B.assoc_hom_inv f g (B.id₁ c))
  have h := pentagon_assoc f g (B.id₁ c) (B.id₁ c)
    (B.id₂ f ◫ (B.id₂ g ◫ B.leftHom (B.id₁ c)))
  rw [← whiskerLeft_vcomp, B.triangle, ← B.assoc_natural, ← B.assoc_natural,
    ← B.vcomp_assoc (B.assocHom _ _ _), B.hcomp_id, B.triangle, ← B.vcomp_assoc,
    ← whiskerRight_vcomp] at h
  exact h

/-- Kelly's third redundant axiom: the two unitors of an identity 1-cell agree. -/
theorem left_eq_right (a : B.Obj) : B.leftHom (B.id₁ a) = B.rightHom (B.id₁ a) := by
  apply whisker_id_right_cancel
  have h : B.leftHom (B.id₁ a ⊚ B.id₁ a) = B.id₂ (B.id₁ a) ◫ B.leftHom (B.id₁ a) := by
    apply cancel_right (B.left_hom_inv (B.id₁ a))
    exact (B.left_natural (B.leftHom (B.id₁ a))).symm
  rw [← assoc_left, h, B.triangle]

/-- The right unitor and the inverse associator. -/
theorem inv_right (f : B.Hom a b) (g : B.Hom b c) :
    B.assocInv f g (B.id₁ c) ≫ B.rightHom (f ⊚ g) = B.id₂ f ◫ B.rightHom g := by
  rw [← assoc_right, inv_hom_cancel]

/-- The left unitor and the inverse associator. -/
theorem inv_left (g : B.Hom a b) (h : B.Hom b c) :
    B.assocInv (B.id₁ a) g h ≫ (B.leftHom g ◫ B.id₂ h) = B.leftHom (g ⊚ h) := by
  rw [← assoc_left, inv_hom_cancel]

/-- Naturality of the inverse associator. -/
theorem assocInv_natural {f f' : B.Hom a b} {g g' : B.Hom b c} {h h' : B.Hom c d}
    (α : B.TwoHom f f') (β : B.TwoHom g g') (γ : B.TwoHom h h') :
    (α ◫ (β ◫ γ)) ≫ B.assocInv f' g' h' = B.assocInv f g h ≫ ((α ◫ β) ◫ γ) := by
  apply cancel_right (B.assoc_hom_inv f' g' h')
  rw [B.vcomp_assoc, B.assoc_inv_hom, B.vcomp_id, B.vcomp_assoc, B.assoc_natural, inv_hom_cancel]

/-- The pentagon for the inverse associators. -/
theorem pentagon_inv (f : B.Hom a b) (g : B.Hom b c) (h : B.Hom c d) (k : B.Hom d e) :
    (B.id₂ f ◫ B.assocInv g h k) ≫ (B.assocInv f (g ⊚ h) k ≫ (B.assocInv f g h ◫ B.id₂ k)) =
      B.assocInv f g (h ⊚ k) ≫ B.assocInv (f ⊚ g) h k := by
  apply cancel_left (B.assoc_inv_hom f g (h ⊚ k))
  apply cancel_left (B.assoc_inv_hom (f ⊚ g) h k)
  rw [← pentagon_assoc, hom_inv_cancel, B.assoc_hom_inv, ← B.vcomp_assoc (B.hcomp _ _) (B.hcomp _ _),
    whiskerLeft_inv (B.assoc_hom_inv g h k), B.id_vcomp, hom_inv_cancel,
    whiskerRight_inv (B.assoc_hom_inv f g h)]

/-- The triangle for the inverse associator. -/
theorem triangle_inv (f : B.Hom a b) (g : B.Hom b c) :
    B.assocInv f (B.id₁ b) g ≫ (B.rightHom f ◫ B.id₂ g) = B.id₂ f ◫ B.leftHom g := by
  rw [← B.triangle, inv_hom_cancel]

variable (B)

/-- The bicategory with the 1-cells reversed. -/
def op : BicategoryData.{u, v, w} where
  Obj := B.Obj
  Hom := fun a b => B.Hom b a
  TwoHom := fun f g => B.TwoHom f g
  id₁ := B.id₁
  comp₁ := fun f g => B.comp₁ g f
  id₂ := fun f => B.id₂ f
  vcomp := fun α β => B.vcomp α β
  hcomp := fun α β => B.hcomp β α
  vcomp_assoc := fun α β γ => B.vcomp_assoc α β γ
  id_vcomp := fun α => B.id_vcomp α
  vcomp_id := fun α => B.vcomp_id α
  hcomp_id := fun f g => B.hcomp_id g f
  interchange := fun α β γ δ => B.interchange γ δ α β
  assocHom := fun f g h => B.assocInv h g f
  assocInv := fun f g h => B.assocHom h g f
  assoc_hom_inv := fun f g h => B.assoc_inv_hom h g f
  assoc_inv_hom := fun f g h => B.assoc_hom_inv h g f
  leftHom := fun f => B.rightHom f
  leftInv := fun f => B.rightInv f
  left_hom_inv := fun f => B.right_hom_inv f
  left_inv_hom := fun f => B.right_inv_hom f
  rightHom := fun f => B.leftHom f
  rightInv := fun f => B.leftInv f
  right_hom_inv := fun f => B.left_hom_inv f
  right_inv_hom := fun f => B.left_inv_hom f
  assoc_natural := fun α β γ => (assocInv_natural γ β α)
  left_natural := fun α => B.right_natural α
  right_natural := fun α => B.left_natural α
  pentagon := fun f g h k => pentagon_inv k h g f
  triangle := fun f g => triangle_inv g f

end BicategoryData

/-- A strict 2-category is a bicategory whose associator and unitors are identities. -/
@[reducible] def StrictTwoCategory.toBicategory (C : StrictTwoCategory.{u, v, w}) :
    BicategoryData.{u, v, w} where
  Obj := C.Obj
  Hom := C.Hom
  TwoHom := C.TwoHom
  id₁ := C.id₁
  comp₁ := C.comp₁
  id₂ := C.id₂
  vcomp := C.vcomp
  hcomp := C.hcomp
  vcomp_assoc := C.vcomp_assoc
  id_vcomp := C.id_vcomp
  vcomp_id := C.vcomp_id
  hcomp_id := C.hcomp_id
  interchange := C.interchange
  assocHom := fun f g h => C.eqCell (C.assoc₁ f g h)
  assocInv := fun f g h => C.eqCell (C.assoc₁ f g h).symm
  assoc_hom_inv := fun _ _ _ => C.eqCell_trans _ _
  assoc_inv_hom := fun _ _ _ => C.eqCell_trans _ _
  leftHom := fun f => C.eqCell (C.leftId₁ f)
  leftInv := fun f => C.eqCell (C.leftId₁ f).symm
  left_hom_inv := fun _ => C.eqCell_trans _ _
  left_inv_hom := fun _ => C.eqCell_trans _ _
  rightHom := fun f => C.eqCell (C.rightId₁ f)
  rightInv := fun f => C.eqCell (C.rightId₁ f).symm
  right_hom_inv := fun _ => C.eqCell_trans _ _
  right_inv_hom := fun _ => C.eqCell_trans _ _
  assoc_natural := fun α β γ => C.square_of_heq _ _ (C.hcomp_assoc α β γ)
  left_natural := fun α => C.square_of_heq _ _ (C.id_hcomp α)
  right_natural := fun α => C.square_of_heq _ _ (C.hcomp_id₁ α)
  pentagon := fun f g h k => by
    rw [← C.eqCell_rfl, ← C.eqCell_rfl, C.hcomp_eqCell, C.hcomp_eqCell, C.eqCell_trans,
      C.eqCell_trans, C.eqCell_trans]
  triangle := fun f g => by
    rw [← C.eqCell_rfl, ← C.eqCell_rfl, C.hcomp_eqCell, C.hcomp_eqCell, C.eqCell_trans]

-- ============================================================
-- §4  Lax Functors and Pseudofunctors
-- ============================================================

/-- A lax functor between bicategories (Johnson and Yau, Definition 4.1.2): a functor on each
category of 2-cells, with natural comparison cells for composition and identities that are
compatible with the associators and the unitors. -/
structure LaxFunctor (B₁ B₂ : BicategoryData) where
  mapObj : B₁.Obj → B₂.Obj
  mapHom : {a b : B₁.Obj} → B₁.Hom a b → B₂.Hom (mapObj a) (mapObj b)
  mapTwo : {a b : B₁.Obj} → {f g : B₁.Hom a b} → B₁.TwoHom f g →
           B₂.TwoHom (mapHom f) (mapHom g)
  -- Lax structure cells (composition and identity)
  compCell : {a b c : B₁.Obj} → (f : B₁.Hom a b) → (g : B₁.Hom b c) →
             B₂.TwoHom (B₂.comp₁ (mapHom f) (mapHom g)) (mapHom (B₁.comp₁ f g))
  idCell : (a : B₁.Obj) → B₂.TwoHom (B₂.id₁ (mapObj a)) (mapHom (B₁.id₁ a))
  mapTwo_id : ∀ {a b : B₁.Obj} (f : B₁.Hom a b), mapTwo (B₁.id₂ f) = B₂.id₂ (mapHom f)
  mapTwo_vcomp : ∀ {a b : B₁.Obj} {f g h : B₁.Hom a b}
    (α : B₁.TwoHom f g) (β : B₁.TwoHom g h),
    mapTwo (B₁.vcomp α β) = B₂.vcomp (mapTwo α) (mapTwo β)
  /-- The comparison cells for composition are natural. -/
  compCell_natural : ∀ {a b c : B₁.Obj} {f f' : B₁.Hom a b} {g g' : B₁.Hom b c}
    (α : B₁.TwoHom f f') (β : B₁.TwoHom g g'),
    B₂.vcomp (B₂.hcomp (mapTwo α) (mapTwo β)) (compCell f' g') =
      B₂.vcomp (compCell f g) (mapTwo (B₁.hcomp α β))
  /-- Lax associativity. -/
  compCell_assoc : ∀ {a b c d : B₁.Obj}
    (f : B₁.Hom a b) (g : B₁.Hom b c) (h : B₁.Hom c d),
    B₂.vcomp (B₂.hcomp (compCell f g) (B₂.id₂ (mapHom h)))
        (B₂.vcomp (compCell (B₁.comp₁ f g) h) (mapTwo (B₁.assocHom f g h))) =
      B₂.vcomp (B₂.assocHom (mapHom f) (mapHom g) (mapHom h))
        (B₂.vcomp (B₂.hcomp (B₂.id₂ (mapHom f)) (compCell g h)) (compCell f (B₁.comp₁ g h)))
  /-- Lax left unity. -/
  idCell_left : ∀ {a b : B₁.Obj} (f : B₁.Hom a b),
    B₂.vcomp (B₂.hcomp (idCell a) (B₂.id₂ (mapHom f)))
        (B₂.vcomp (compCell (B₁.id₁ a) f) (mapTwo (B₁.leftHom f))) =
      B₂.leftHom (mapHom f)
  /-- Lax right unity. -/
  idCell_right : ∀ {a b : B₁.Obj} (f : B₁.Hom a b),
    B₂.vcomp (B₂.hcomp (B₂.id₂ (mapHom f)) (idCell b))
        (B₂.vcomp (compCell f (B₁.id₁ b)) (mapTwo (B₁.rightHom f))) =
      B₂.rightHom (mapHom f)

/-- A pseudofunctor: lax functor where compCell and idCell are invertible. -/
structure PseudoFunctor (B₁ B₂ : BicategoryData) extends LaxFunctor B₁ B₂ where
  compCellInv : {a b c : B₁.Obj} → (f : B₁.Hom a b) → (g : B₁.Hom b c) →
                B₂.TwoHom (toLaxFunctor.mapHom (B₁.comp₁ f g))
                           (B₂.comp₁ (toLaxFunctor.mapHom f) (toLaxFunctor.mapHom g))
  idCellInv : (a : B₁.Obj) →
              B₂.TwoHom (toLaxFunctor.mapHom (B₁.id₁ a)) (B₂.id₁ (toLaxFunctor.mapObj a))
  compCell_inv : ∀ {a b c : B₁.Obj} (f : B₁.Hom a b) (g : B₁.Hom b c),
    B₂.vcomp (compCell f g) (compCellInv f g) = B₂.id₂ _
  inv_compCell : ∀ {a b c : B₁.Obj} (f : B₁.Hom a b) (g : B₁.Hom b c),
    B₂.vcomp (compCellInv f g) (compCell f g) = B₂.id₂ _
  idCell_inv : ∀ a : B₁.Obj, B₂.vcomp (idCell a) (idCellInv a) = B₂.id₂ _
  inv_idCell : ∀ a : B₁.Obj, B₂.vcomp (idCellInv a) (idCell a) = B₂.id₂ _

/-- Two parallel 1-cells of a bicategory are isomorphic. -/
def BicategoryData.IsoHom (B : BicategoryData) {a b : B.Obj} (f g : B.Hom a b) : Prop :=
  ∃ (α : B.TwoHom f g) (β : B.TwoHom g f), B.vcomp α β = B.id₂ f ∧ B.vcomp β α = B.id₂ g

/-- Two objects of a bicategory are equivalent. -/
def BicategoryData.EquivObj (B : BicategoryData) (a b : B.Obj) : Prop :=
  ∃ (f : B.Hom a b) (g : B.Hom b a),
    B.IsoHom (B.comp₁ f g) (B.id₁ a) ∧ B.IsoHom (B.comp₁ g f) (B.id₁ b)

/-- A pseudofunctor is a biequivalence if every object of the target is equivalent to an
image, every 1-cell between images is isomorphic to an image, and it is a bijection on
2-cells between parallel 1-cells.  This is the characterisation of biequivalences in
Johnson and Yau, Theorem 7.4.1. -/
structure PseudoFunctor.IsBiequivalence {B₁ B₂ : BicategoryData}
    (F : PseudoFunctor B₁ B₂) : Prop where
  essentially_surjective : ∀ y : B₂.Obj, ∃ x : B₁.Obj, B₂.EquivObj (F.mapObj x) y
  locally_essentially_surjective : ∀ {x x' : B₁.Obj} (g : B₂.Hom (F.mapObj x) (F.mapObj x')),
    ∃ f : B₁.Hom x x', B₂.IsoHom (F.mapHom f) g
  locally_faithful : ∀ {x x' : B₁.Obj} {f g : B₁.Hom x x'} (α β : B₁.TwoHom f g),
    F.mapTwo α = F.mapTwo β → α = β
  locally_full : ∀ {x x' : B₁.Obj} {f g : B₁.Hom x x'}
    (γ : B₂.TwoHom (F.mapHom f) (F.mapHom g)), ∃ α : B₁.TwoHom f g, F.mapTwo α = γ

/-- A transformation between lax functors with the cell
`F f ; σ_b ⇒ σ_a ; G f`, natural in 2-cells and compatible with composition and identities.
Johnson and Yau call this direction oplax (Definition 4.3.1) and give the name "lax" to the
opposite one. -/
structure LaxNatTransformation (B₁ B₂ : BicategoryData)
    (F G : LaxFunctor B₁ B₂) where
  component : (a : B₁.Obj) → B₂.Hom (F.mapObj a) (G.mapObj a)
  naturality : {a b : B₁.Obj} → (f : B₁.Hom a b) →
               B₂.TwoHom (B₂.comp₁ (F.mapHom f) (component b))
                          (B₂.comp₁ (component a) (G.mapHom f))
  /-- The cells are natural in 2-cells of the source. -/
  naturality_two : ∀ {a b : B₁.Obj} {f g : B₁.Hom a b} (α : B₁.TwoHom f g),
    B₂.vcomp (B₂.hcomp (F.mapTwo α) (B₂.id₂ (component b))) (naturality g) =
      B₂.vcomp (naturality f) (B₂.hcomp (B₂.id₂ (component a)) (G.mapTwo α))
  /-- Compatibility with identities. -/
  naturality_id : ∀ a : B₁.Obj,
    B₂.vcomp (B₂.hcomp (F.idCell a) (B₂.id₂ (component a))) (naturality (B₁.id₁ a)) =
      B₂.vcomp (B₂.leftHom (component a))
        (B₂.vcomp (B₂.rightInv (component a))
          (B₂.hcomp (B₂.id₂ (component a)) (G.idCell a)))
  /-- Compatibility with composition. -/
  naturality_comp : ∀ {a b c : B₁.Obj} (f : B₁.Hom a b) (g : B₁.Hom b c),
    B₂.vcomp (B₂.hcomp (F.compCell f g) (B₂.id₂ (component c))) (naturality (B₁.comp₁ f g)) =
      B₂.vcomp (B₂.assocHom (F.mapHom f) (F.mapHom g) (component c))
        (B₂.vcomp (B₂.hcomp (B₂.id₂ (F.mapHom f)) (naturality g))
          (B₂.vcomp (B₂.assocInv (F.mapHom f) (component b) (G.mapHom g))
            (B₂.vcomp (B₂.hcomp (naturality f) (B₂.id₂ (G.mapHom g)))
              (B₂.vcomp (B₂.assocHom (component a) (G.mapHom f) (G.mapHom g))
                (B₂.hcomp (B₂.id₂ (component a)) (G.compCell f g))))))

/-- A modification between lax natural transformations: a 2-cell between the components at
each object, compatible with the naturality cells. -/
structure Modification (B₁ B₂ : BicategoryData)
    {F G : LaxFunctor B₁ B₂} (α β : LaxNatTransformation B₁ B₂ F G) where
  component : (a : B₁.Obj) → B₂.TwoHom (α.component a) (β.component a)
  naturality : ∀ {a b : B₁.Obj} (f : B₁.Hom a b),
    B₂.vcomp (B₂.hcomp (B₂.id₂ (F.mapHom f)) (component b)) (β.naturality f) =
      B₂.vcomp (α.naturality f) (B₂.hcomp (component a) (B₂.id₂ (G.mapHom f)))

/-- The identity modification. -/
def Modification.id {B₁ B₂ : BicategoryData} {F G : LaxFunctor B₁ B₂}
    (α : LaxNatTransformation B₁ B₂ F G) : Modification B₁ B₂ α α where
  component := fun a => B₂.id₂ (α.component a)
  naturality := fun f => by
    rw [B₂.hcomp_id, B₂.hcomp_id, B₂.id_vcomp, B₂.vcomp_id]

/-- Vertical composition of modifications. -/
def Modification.vcomp {B₁ B₂ : BicategoryData} {F G : LaxFunctor B₁ B₂}
    {α β γ : LaxNatTransformation B₁ B₂ F G}
    (m : Modification B₁ B₂ α β) (n : Modification B₁ B₂ β γ) : Modification B₁ B₂ α γ where
  component := fun a => B₂.vcomp (m.component a) (n.component a)
  naturality := fun f => by
    rw [BicategoryData.whiskerLeft_vcomp, BicategoryData.whiskerRight_vcomp, B₂.vcomp_assoc,
      n.naturality, ← B₂.vcomp_assoc, m.naturality, B₂.vcomp_assoc]

/-- Vertical composition of modifications is associative. -/
theorem Modification.vcomp_assoc {B₁ B₂ : BicategoryData} {F G : LaxFunctor B₁ B₂}
    {α β γ δ : LaxNatTransformation B₁ B₂ F G} (m : Modification B₁ B₂ α β)
    (n : Modification B₁ B₂ β γ) (k : Modification B₁ B₂ γ δ) :
    (m.vcomp n).vcomp k = m.vcomp (n.vcomp k) := by
  unfold Modification.vcomp
  congr 1
  funext a
  exact B₂.vcomp_assoc _ _ _

/-- The data of an icon: 2-cells between two lax functors that agree on objects.  The
naturality of the cells and their compatibility with composition and identities are not
recorded. -/
structure Icon (B₁ B₂ : BicategoryData) (F G : LaxFunctor B₁ B₂)
    (objEq : F.mapObj = G.mapObj) where
  component : {a b : B₁.Obj} → (f : B₁.Hom a b) →
              B₂.TwoHom (F.mapHom f) (objEq ▸ G.mapHom f)

/-- The identity lax functor. -/
def idPseudoFunctor (B : BicategoryData) : LaxFunctor B B where
  mapObj := id
  mapHom := id
  mapTwo := id
  compCell := fun f g => B.id₂ (B.comp₁ f g)
  idCell := fun a => B.id₂ (B.id₁ a)
  mapTwo_id := fun _ => rfl
  mapTwo_vcomp := fun _ _ => rfl
  compCell_natural := fun α β => (B.vcomp_id _).trans (B.id_vcomp _).symm
  compCell_assoc := fun f g h => by
    show B.vcomp (B.hcomp (B.id₂ (B.comp₁ f g)) (B.id₂ h))
        (B.vcomp (B.id₂ (B.comp₁ (B.comp₁ f g) h)) (B.assocHom f g h)) =
      B.vcomp (B.assocHom f g h)
        (B.vcomp (B.hcomp (B.id₂ f) (B.id₂ (B.comp₁ g h))) (B.id₂ (B.comp₁ f (B.comp₁ g h))))
    rw [B.hcomp_id, B.hcomp_id, B.id_vcomp, B.id_vcomp, B.id_vcomp, B.vcomp_id]
  idCell_left := fun {a _} f => by
    show B.vcomp (B.hcomp (B.id₂ (B.id₁ a)) (B.id₂ f))
        (B.vcomp (B.id₂ (B.comp₁ (B.id₁ a) f)) (B.leftHom f)) = B.leftHom f
    rw [B.hcomp_id, B.id_vcomp, B.id_vcomp]
  idCell_right := fun {_ b} f => by
    show B.vcomp (B.hcomp (B.id₂ f) (B.id₂ (B.id₁ b)))
        (B.vcomp (B.id₂ (B.comp₁ f (B.id₁ b))) (B.rightHom f)) = B.rightHom f
    rw [B.hcomp_id, B.id_vcomp, B.id_vcomp]

/-- Composition of lax functors. -/
def compLaxFunctor {B₁ B₂ B₃ : BicategoryData}
    (F : LaxFunctor B₁ B₂) (G : LaxFunctor B₂ B₃) : LaxFunctor B₁ B₃ where
  mapObj := G.mapObj ∘ F.mapObj
  mapHom := G.mapHom ∘ F.mapHom
  mapTwo := G.mapTwo ∘ F.mapTwo
  compCell := fun f g =>
    B₃.vcomp (G.compCell (F.mapHom f) (F.mapHom g)) (G.mapTwo (F.compCell f g))
  idCell := fun a =>
    B₃.vcomp (G.idCell (F.mapObj a)) (G.mapTwo (F.idCell a))
  mapTwo_id := fun f => by
    show G.mapTwo (F.mapTwo (B₁.id₂ f)) = B₃.id₂ (G.mapHom (F.mapHom f))
    rw [F.mapTwo_id, G.mapTwo_id]
  mapTwo_vcomp := fun α β => by
    show G.mapTwo (F.mapTwo (B₁.vcomp α β)) =
      B₃.vcomp (G.mapTwo (F.mapTwo α)) (G.mapTwo (F.mapTwo β))
    rw [F.mapTwo_vcomp, G.mapTwo_vcomp]
  compCell_natural := fun {_ _ _ f f' g g'} α β => by
    show B₃.vcomp (B₃.hcomp (G.mapTwo (F.mapTwo α)) (G.mapTwo (F.mapTwo β)))
        (B₃.vcomp (G.compCell (F.mapHom f') (F.mapHom g')) (G.mapTwo (F.compCell f' g'))) =
      B₃.vcomp (B₃.vcomp (G.compCell (F.mapHom f) (F.mapHom g)) (G.mapTwo (F.compCell f g)))
        (G.mapTwo (F.mapTwo (B₁.hcomp α β)))
    rw [← B₃.vcomp_assoc, G.compCell_natural, B₃.vcomp_assoc, ← G.mapTwo_vcomp,
      F.compCell_natural, G.mapTwo_vcomp, B₃.vcomp_assoc]
  compCell_assoc := fun f g h => by
    show B₃.vcomp (B₃.hcomp (B₃.vcomp (G.compCell (F.mapHom f) (F.mapHom g))
          (G.mapTwo (F.compCell f g))) (B₃.id₂ (G.mapHom (F.mapHom h))))
        (B₃.vcomp (B₃.vcomp (G.compCell (F.mapHom (B₁.comp₁ f g)) (F.mapHom h))
          (G.mapTwo (F.compCell (B₁.comp₁ f g) h))) (G.mapTwo (F.mapTwo (B₁.assocHom f g h)))) =
      B₃.vcomp (B₃.assocHom (G.mapHom (F.mapHom f)) (G.mapHom (F.mapHom g))
          (G.mapHom (F.mapHom h)))
        (B₃.vcomp (B₃.hcomp (B₃.id₂ (G.mapHom (F.mapHom f)))
            (B₃.vcomp (G.compCell (F.mapHom g) (F.mapHom h)) (G.mapTwo (F.compCell g h))))
          (B₃.vcomp (G.compCell (F.mapHom f) (F.mapHom (B₁.comp₁ g h)))
            (G.mapTwo (F.compCell f (B₁.comp₁ g h)))))
    have h1 := G.compCell_natural (F.compCell f g) (B₂.id₂ (F.mapHom h))
    have h2 := G.compCell_natural (B₂.id₂ (F.mapHom f)) (F.compCell g h)
    rw [G.mapTwo_id] at h1 h2
    rw [BicategoryData.whiskerRight_vcomp, BicategoryData.whiskerLeft_vcomp]
    simp only [B₃.vcomp_assoc]
    rw [← B₃.vcomp_assoc (B₃.hcomp (G.mapTwo (F.compCell f g)) _), h1,
      ← B₃.vcomp_assoc (B₃.hcomp _ (G.mapTwo (F.compCell g h))), h2]
    simp only [B₃.vcomp_assoc, ← G.mapTwo_vcomp]
    rw [F.compCell_assoc, G.mapTwo_vcomp, ← B₃.vcomp_assoc (G.compCell _ _),
      ← B₃.vcomp_assoc (B₃.hcomp _ _), G.compCell_assoc]
    simp only [B₃.vcomp_assoc]
  idCell_left := fun {a _} f => by
    show B₃.vcomp (B₃.hcomp (B₃.vcomp (G.idCell (F.mapObj a)) (G.mapTwo (F.idCell a)))
          (B₃.id₂ (G.mapHom (F.mapHom f))))
        (B₃.vcomp (B₃.vcomp (G.compCell (F.mapHom (B₁.id₁ a)) (F.mapHom f))
          (G.mapTwo (F.compCell (B₁.id₁ a) f))) (G.mapTwo (F.mapTwo (B₁.leftHom f)))) =
      B₃.leftHom (G.mapHom (F.mapHom f))
    have h1 := G.compCell_natural (F.idCell a) (B₂.id₂ (F.mapHom f))
    rw [G.mapTwo_id] at h1
    rw [BicategoryData.whiskerRight_vcomp]
    simp only [B₃.vcomp_assoc]
    rw [← B₃.vcomp_assoc (B₃.hcomp (G.mapTwo (F.idCell a)) _), h1]
    simp only [B₃.vcomp_assoc, ← G.mapTwo_vcomp]
    rw [F.idCell_left, G.idCell_left]
  idCell_right := fun {_ b} f => by
    show B₃.vcomp (B₃.hcomp (B₃.id₂ (G.mapHom (F.mapHom f)))
          (B₃.vcomp (G.idCell (F.mapObj b)) (G.mapTwo (F.idCell b))))
        (B₃.vcomp (B₃.vcomp (G.compCell (F.mapHom f) (F.mapHom (B₁.id₁ b)))
          (G.mapTwo (F.compCell f (B₁.id₁ b)))) (G.mapTwo (F.mapTwo (B₁.rightHom f)))) =
      B₃.rightHom (G.mapHom (F.mapHom f))
    have h1 := G.compCell_natural (B₂.id₂ (F.mapHom f)) (F.idCell b)
    rw [G.mapTwo_id] at h1
    rw [BicategoryData.whiskerLeft_vcomp]
    simp only [B₃.vcomp_assoc]
    rw [← B₃.vcomp_assoc (B₃.hcomp _ (G.mapTwo (F.idCell b))), h1]
    simp only [B₃.vcomp_assoc, ← G.mapTwo_vcomp]
    rw [F.idCell_right, G.idCell_right]

-- ============================================================
-- §5  Strictification and coherence
-- ============================================================

namespace BicategoryData

/-- Strings of composable 1-cells. -/
inductive Str (B : BicategoryData.{u, v, w}) : B.Obj → B.Obj → Type (max u v) where
  | nil (a : B.Obj) : Str B a a
  | cons {a b c : B.Obj} (f : B.Hom a b) (s : Str B b c) : Str B a c

namespace Str

local infixr:80 " ≫ " => BicategoryData.vcomp _
local infixr:81 " ◫ " => BicategoryData.hcomp _
local infixr:82 " ⊚ " => BicategoryData.comp₁ _

variable {B : BicategoryData.{u, v, w}}

/-- The composite of a string, bracketed to the right. -/
@[reducible] def eval : {a b : B.Obj} → Str B a b → B.Hom a b
  | _, _, nil a => B.id₁ a
  | _, _, cons f s => B.comp₁ f (eval s)

/-- Concatenation of strings. -/
@[reducible] def append : {a b c : B.Obj} → Str B a b → Str B b c → Str B a c
  | _, _, _, nil _, t => t
  | _, _, _, cons f s, t => cons f (append s t)

theorem append_assoc {a b c d : B.Obj} (s : Str B a b) (t : Str B b c) (r : Str B c d) :
    append (append s t) r = append s (append t r) := by
  induction s with
  | nil _ => rfl
  | cons f s ih => exact _root_.congrArg (cons f) (ih t)

theorem append_nil {a b : B.Obj} (s : Str B a b) : append s (nil b) = s := by
  induction s with
  | nil _ => rfl
  | cons f s ih => exact _root_.congrArg (cons f) ih

/-- The comparison between the composite of two evaluated strings and the evaluated
concatenation. -/
def mu : {a b c : B.Obj} → (s : Str B a b) → (t : Str B b c) →
    B.TwoHom (eval s ⊚ eval t) (eval (append s t))
  | _, _, _, nil _, t => B.leftHom (eval t)
  | _, _, _, cons f s, t => B.assocHom f (eval s) (eval t) ≫ (B.id₂ f ◫ mu s t)

/-- The inverse of `mu`. -/
def muInv : {a b c : B.Obj} → (s : Str B a b) → (t : Str B b c) →
    B.TwoHom (eval (append s t)) (eval s ⊚ eval t)
  | _, _, _, nil _, t => B.leftInv (eval t)
  | _, _, _, cons f s, t => (B.id₂ f ◫ muInv s t) ≫ B.assocInv f (eval s) (eval t)

theorem mu_muInv {a b c : B.Obj} (s : Str B a b) (t : Str B b c) :
    mu s t ≫ muInv s t = B.id₂ _ := by
  induction s with
  | nil _ => exact B.left_hom_inv _
  | cons f s ih =>
    show (B.assocHom f (eval s) (eval t) ≫ (B.id₂ f ◫ mu s t)) ≫
      ((B.id₂ f ◫ muInv s t) ≫ B.assocInv f (eval s) (eval t)) = _
    rw [B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp _ _), whiskerLeft_inv (ih t), B.id_vcomp,
      B.assoc_hom_inv]

theorem muInv_mu {a b c : B.Obj} (s : Str B a b) (t : Str B b c) :
    muInv s t ≫ mu s t = B.id₂ _ := by
  induction s with
  | nil _ => exact B.left_inv_hom _
  | cons f s ih =>
    show ((B.id₂ f ◫ muInv s t) ≫ B.assocInv f (eval s) (eval t)) ≫
      (B.assocHom f (eval s) (eval t) ≫ (B.id₂ f ◫ mu s t)) = _
    rw [B.vcomp_assoc, inv_hom_cancel, whiskerLeft_inv (ih t)]

/-- The identity 2-cell along an equation of strings. -/
def cast {a b : B.Obj} {s t : Str B a b} (h : s = t) : B.TwoHom (eval s) (eval t) :=
  h ▸ B.id₂ (eval s)

theorem cast_cons {a b c : B.Obj} (f : B.Hom a b) {s t : Str B b c} (h : s = t) :
    cast (_root_.congrArg (cons f) h) = B.id₂ f ◫ cast h := by
  subst h
  exact (B.hcomp_id _ _).symm

theorem cast_trans {a b : B.Obj} {s t r : Str B a b} (h : s = t) (k : t = r) :
    cast h ≫ cast k = cast (h.trans k) := by
  subst h; subst k
  exact B.id_vcomp _

/-- The comparison cells are associative. -/
theorem mu_assoc {a b c d : B.Obj} (s : Str B a b) (t : Str B b c) (r : Str B c d) :
    (mu s t ◫ B.id₂ (eval r)) ≫ (mu (append s t) r ≫ cast (append_assoc s t r)) =
      B.assocHom (eval s) (eval t) (eval r) ≫
        ((B.id₂ (eval s) ◫ mu t r) ≫ mu s (append t r)) := by
  induction s with
  | nil _ =>
    show (B.leftHom (eval t) ◫ B.id₂ (eval r)) ≫ (mu t r ≫ B.id₂ _) =
      B.assocHom (B.id₁ _) (eval t) (eval r) ≫
        ((B.id₂ (B.id₁ _) ◫ mu t r) ≫ B.leftHom (eval (append t r)))
    rw [B.vcomp_id, B.left_natural, ← B.vcomp_assoc, assoc_left]
  | cons f s ih =>
    show ((B.assocHom f (eval s) (eval t) ≫ (B.id₂ f ◫ mu s t)) ◫ B.id₂ (eval r)) ≫
        ((B.assocHom f (eval (append s t)) (eval r) ≫ (B.id₂ f ◫ mu (append s t) r)) ≫
          cast (_root_.congrArg (cons f) (append_assoc s t r))) =
      B.assocHom (f ⊚ eval s) (eval t) (eval r) ≫
        ((B.id₂ (f ⊚ eval s) ◫ mu t r) ≫
          (B.assocHom f (eval s) (eval (append t r)) ≫ (B.id₂ f ◫ mu s (append t r))))
    rw [cast_cons f (append_assoc s t r), whiskerRight_vcomp, B.vcomp_assoc, B.vcomp_assoc, ← whiskerLeft_vcomp,
      assoc_natural_assoc, ← whiskerLeft_vcomp, ih t, whiskerLeft_vcomp, pentagon_assoc,
      ← B.hcomp_id f (eval s), assoc_natural_assoc, whiskerLeft_vcomp]

/-- The comparison cell with the empty string is the right unitor. -/
theorem mu_nil {a b : B.Obj} (s : Str B a b) :
    mu s (nil b) ≫ cast (append_nil s) = B.rightHom (eval s) := by
  induction s with
  | nil _ =>
    show B.leftHom (B.id₁ _) ≫ B.id₂ _ = B.rightHom (B.id₁ _)
    rw [B.vcomp_id]
    exact left_eq_right _
  | cons f s ih =>
    show (B.assocHom f (eval s) (B.id₁ _) ≫ (B.id₂ f ◫ mu s (nil _))) ≫
      cast (_root_.congrArg (cons f) (append_nil s)) = B.rightHom (f ⊚ eval s)
    rw [cast_cons f (append_nil s), B.vcomp_assoc, ← whiskerLeft_vcomp, ih, assoc_right]

/-- Horizontal composition of 2-cells between strings. -/
def hcomp {a b c : B.Obj} {s s' : Str B a b} {t t' : Str B b c}
    (α : B.TwoHom (eval s) (eval s')) (β : B.TwoHom (eval t) (eval t')) :
    B.TwoHom (eval (append s t)) (eval (append s' t')) :=
  muInv s t ≫ ((α ◫ β) ≫ mu s' t')

theorem mu_hcomp {a b c : B.Obj} {s s' : Str B a b} {t t' : Str B b c}
    (α : B.TwoHom (eval s) (eval s')) (β : B.TwoHom (eval t) (eval t')) :
    mu s t ≫ hcomp α β = (α ◫ β) ≫ mu s' t' := by
  unfold hcomp
  rw [← B.vcomp_assoc, mu_muInv, B.id_vcomp]

theorem heq_of_cast {a b : B.Obj} {s t s' t' : Str B a b} (hs : s = s') (ht : t = t')
    {α : B.TwoHom (eval s) (eval t)} {β : B.TwoHom (eval s') (eval t')}
    (h : α ≫ cast ht = cast hs ≫ β) : HEq α β := by
  subst hs; subst ht
  exact heq_of_eq ((B.vcomp_id α).symm.trans (h.trans (B.id_vcomp β)))

end Str

/-- The strictification of a bicategory: 1-cells are strings of composable 1-cells, and
2-cells are the 2-cells between their composites. -/
@[reducible] def strictify (B : BicategoryData.{u, v, w}) : StrictTwoCategory.{u, max u v, w} where
  Obj := B.Obj
  Hom := Str B
  TwoHom := fun s t => B.TwoHom s.eval t.eval
  id₁ := Str.nil
  comp₁ := Str.append
  id₂ := fun s => B.id₂ s.eval
  vcomp := fun α β => B.vcomp α β
  hcomp := fun {_ _ _ s s' t t'} α β => Str.hcomp (s := s) (s' := s') (t := t) (t' := t') α β
  assoc₁ := Str.append_assoc
  leftId₁ := fun _ => rfl
  rightId₁ := Str.append_nil
  vcomp_assoc := fun α β γ => B.vcomp_assoc α β γ
  id_vcomp := fun α => B.id_vcomp α
  vcomp_id := fun α => B.vcomp_id α
  hcomp_id := fun s t => by
    show B.vcomp (Str.muInv s t) (B.vcomp (B.hcomp (B.id₂ s.eval) (B.id₂ t.eval)) (Str.mu s t)) =
      B.id₂ _
    rw [B.hcomp_id, B.id_vcomp, Str.muInv_mu]
  interchange := fun {_ _ _ s s' s'' t t' t''} α β γ δ => by
    apply cancel_left (Str.muInv_mu s t)
    show B.vcomp (Str.mu s t) (B.vcomp (Str.hcomp α γ) (Str.hcomp β δ)) =
      B.vcomp (Str.mu s t) (Str.hcomp (B.vcomp α β) (B.vcomp γ δ))
    rw [← B.vcomp_assoc, Str.mu_hcomp, B.vcomp_assoc, Str.mu_hcomp, Str.mu_hcomp,
      interchange_assoc]
  hcomp_assoc := fun {_ _ _ _ s s' t t' r r'} α β γ => by
    apply Str.heq_of_cast (Str.append_assoc s t r) (Str.append_assoc s' t' r')
    apply cancel_left (Str.muInv_mu (s.append t) r)
    apply cancel_left (whiskerRight_inv (Str.muInv_mu s t) r.eval)
    show B.vcomp (B.hcomp (Str.mu s t) (B.id₂ r.eval)) (B.vcomp (Str.mu (s.append t) r)
        (B.vcomp (Str.hcomp (Str.hcomp α β) γ) (Str.cast (Str.append_assoc s' t' r')))) =
      B.vcomp (B.hcomp (Str.mu s t) (B.id₂ r.eval)) (B.vcomp (Str.mu (s.append t) r)
        (B.vcomp (Str.cast (Str.append_assoc s t r)) (Str.hcomp α (Str.hcomp β γ))))
    rw [← B.vcomp_assoc (Str.mu (s.append t) r), Str.mu_hcomp, B.vcomp_assoc,
      interchange_assoc, B.id_vcomp, Str.mu_hcomp]
    have h1 := B.interchange (B.hcomp α β) (Str.mu s' t') γ (B.id₂ r'.eval)
    rw [B.vcomp_id] at h1
    rw [← h1, B.vcomp_assoc, Str.mu_assoc, assoc_natural_assoc]
    have h2 := Str.mu_assoc s t r
    rw [← B.vcomp_assoc (Str.mu (s.append t) r), ← B.vcomp_assoc (B.hcomp (Str.mu s t) _), h2,
      B.vcomp_assoc, B.vcomp_assoc, Str.mu_hcomp, interchange_assoc, interchange_assoc,
      B.vcomp_id, B.id_vcomp, Str.mu_hcomp]
  id_hcomp := fun {_ _ s t} α => by
    refine heq_of_eq ?_
    apply cancel_left (Str.muInv_mu (Str.nil _) s)
    exact (Str.mu_hcomp (s := Str.nil _) (s' := Str.nil _) (B.id₂ (B.id₁ _)) α).trans
      (B.left_natural α)
  hcomp_id₁ := fun {_ b s t} α => by
    apply Str.heq_of_cast (Str.append_nil s) (Str.append_nil t)
    apply cancel_left (Str.muInv_mu s (Str.nil b))
    show B.vcomp (Str.mu s (Str.nil b)) (B.vcomp (Str.hcomp (t := Str.nil b) (t' := Str.nil b) α (B.id₂ (B.id₁ b)))
        (Str.cast (Str.append_nil t))) =
      B.vcomp (Str.mu s (Str.nil b)) (B.vcomp (Str.cast (Str.append_nil s)) α)
    rw [← B.vcomp_assoc, ← B.vcomp_assoc, Str.mu_nil]
    have h := Str.mu_hcomp (t := Str.nil b) (t' := Str.nil b) α (B.id₂ (B.id₁ b))
    refine (_root_.congrArg (B.vcomp · (Str.cast (Str.append_nil t))) h).trans ?_
    rw [B.vcomp_assoc, Str.mu_nil]
    exact B.right_natural α

theorem strictify_eqCell (B : BicategoryData.{u, v, w}) {a b : B.Obj} {s t : Str B a b}
    (h : s = t) : B.strictify.eqCell h = Str.cast h := by
  subst h
  rfl

/-- Evaluation of strings, a pseudofunctor from the strictification back to `B`.  It is the
identity on objects and on 2-cells. -/
def evaluation (B : BicategoryData.{u, v, w}) : PseudoFunctor B.strictify.toBicategory B where
  mapObj := fun a => a
  mapHom := Str.eval
  mapTwo := fun α => α
  compCell := Str.mu
  idCell := fun a => B.id₂ (B.id₁ a)
  mapTwo_id := fun _ => rfl
  mapTwo_vcomp := fun _ _ => rfl
  compCell_natural := fun α β => (Str.mu_hcomp α β).symm
  compCell_assoc := fun s t r => by
    refine Eq.trans ?_ (Str.mu_assoc s t r)
    show _ = B.vcomp _ (B.vcomp _ (Str.cast (Str.append_assoc s t r)))
    rw [← strictify_eqCell]
  idCell_left := fun {a _} s => by
    show B.vcomp (B.hcomp (B.id₂ (B.id₁ a)) (B.id₂ s.eval))
      (B.vcomp (B.leftHom s.eval) (B.id₂ s.eval)) = B.leftHom s.eval
    rw [B.hcomp_id, B.id_vcomp, B.vcomp_id]
  idCell_right := fun {_ b} s => by
    show B.vcomp (B.hcomp (B.id₂ s.eval) (B.id₂ (B.id₁ b)))
      (B.vcomp (@Str.mu B _ _ _ s (@Str.nil B b)) (B.strictify.eqCell (Str.append_nil s))) =
        B.rightHom s.eval
    rw [strictify_eqCell, Str.mu_nil, B.hcomp_id, B.id_vcomp]
  compCellInv := Str.muInv
  idCellInv := fun a => B.id₂ (B.id₁ a)
  compCell_inv := Str.mu_muInv
  inv_compCell := Str.muInv_mu
  idCell_inv := fun _ => B.id_vcomp _
  inv_idCell := fun _ => B.id_vcomp _

/-- Every 1-cell is isomorphic to itself. -/
theorem IsoHom.refl {B : BicategoryData} {a b : B.Obj} (f : B.Hom a b) : B.IsoHom f f :=
  ⟨B.id₂ f, B.id₂ f, B.id_vcomp _, B.id_vcomp _⟩

/-- Every object is equivalent to itself. -/
theorem EquivObj.refl {B : BicategoryData} (a : B.Obj) : B.EquivObj a a :=
  ⟨B.id₁ a, B.id₁ a, ⟨B.leftHom _, B.leftInv _, B.left_hom_inv _, B.left_inv_hom _⟩,
    ⟨B.leftHom _, B.leftInv _, B.left_hom_inv _, B.left_inv_hom _⟩⟩

/-- Evaluation is a biequivalence, so every bicategory is biequivalent to a strict
2-category (Mac Lane and Paré). -/
theorem evaluation_isBiequivalence (B : BicategoryData.{u, v, w}) :
    B.evaluation.IsBiequivalence where
  essentially_surjective := fun y => ⟨y, EquivObj.refl y⟩
  locally_essentially_surjective := fun g =>
    ⟨Str.cons g (Str.nil _), B.rightHom g, B.rightInv g, B.right_hom_inv g, B.right_inv_hom g⟩
  locally_faithful := fun _ _ h => h
  locally_full := fun γ => ⟨γ, rfl⟩

/-! ### Diagrams of canonical 2-cells -/

/-- Bracketed composites of 1-cells and identities: the 1-cells of the free bicategory on
the graph of 1-cells of `B`. -/
inductive Word (B : BicategoryData.{u, v, w}) : B.Obj → B.Obj → Type (max u v) where
  | atom {a b : B.Obj} (f : B.Hom a b) : Word B a b
  | one (a : B.Obj) : Word B a a
  | comp {a b c : B.Obj} (p : Word B a b) (q : Word B b c) : Word B a c

/-- The canonical 2-cells: everything built from associators, unitors, their inverses and
identities by the two compositions. -/
inductive Canonical (B : BicategoryData.{u, v, w}) :
    {a b : B.Obj} → Word B a b → Word B a b → Type (max u v) where
  | id {a b : B.Obj} (p : Word B a b) : Canonical B p p
  | vcomp {a b : B.Obj} {p q r : Word B a b} :
      Canonical B p q → Canonical B q r → Canonical B p r
  | hcomp {a b c : B.Obj} {p p' : Word B a b} {q q' : Word B b c} :
      Canonical B p p' → Canonical B q q' → Canonical B (.comp p q) (.comp p' q')
  | assocHom {a b c d : B.Obj} (p : Word B a b) (q : Word B b c) (r : Word B c d) :
      Canonical B (.comp (.comp p q) r) (.comp p (.comp q r))
  | assocInv {a b c d : B.Obj} (p : Word B a b) (q : Word B b c) (r : Word B c d) :
      Canonical B (.comp p (.comp q r)) (.comp (.comp p q) r)
  | leftHom {a b : B.Obj} (p : Word B a b) : Canonical B (.comp (.one a) p) p
  | leftInv {a b : B.Obj} (p : Word B a b) : Canonical B p (.comp (.one a) p)
  | rightHom {a b : B.Obj} (p : Word B a b) : Canonical B (.comp p (.one b)) p
  | rightInv {a b : B.Obj} (p : Word B a b) : Canonical B p (.comp p (.one b))

namespace Word

variable {B : BicategoryData.{u, v, w}}

/-- The 1-cell that a word denotes. -/
@[reducible] def eval : {a b : B.Obj} → Word B a b → B.Hom a b
  | _, _, atom f => f
  | _, _, one a => B.id₁ a
  | _, _, comp p q => B.comp₁ (eval p) (eval q)

/-- The string of atoms of a word. -/
@[reducible] def norm : {a b : B.Obj} → Word B a b → Str B a b
  | _, _, atom f => .cons f (.nil _)
  | _, _, one a => .nil a
  | _, _, comp p q => (norm p).append (norm q)

/-- The comparison between a word and its string. -/
def toNorm : {a b : B.Obj} → (p : Word B a b) → B.TwoHom p.eval p.norm.eval
  | _, _, atom f => B.rightInv f
  | _, _, one a => B.id₂ (B.id₁ a)
  | _, _, comp p q => B.vcomp (B.hcomp (toNorm p) (toNorm q)) (Str.mu p.norm q.norm)

/-- The inverse comparison. -/
def ofNorm : {a b : B.Obj} → (p : Word B a b) → B.TwoHom p.norm.eval p.eval
  | _, _, atom f => B.rightHom f
  | _, _, one a => B.id₂ (B.id₁ a)
  | _, _, comp p q => B.vcomp (Str.muInv p.norm q.norm) (B.hcomp (ofNorm p) (ofNorm q))

theorem toNorm_ofNorm {a b : B.Obj} (p : Word B a b) :
    B.vcomp p.toNorm p.ofNorm = B.id₂ p.eval := by
  induction p with
  | atom f => exact B.right_inv_hom f
  | one a => exact B.id_vcomp _
  | comp p q ihp ihq =>
    show B.vcomp (B.vcomp (B.hcomp p.toNorm q.toNorm) (Str.mu p.norm q.norm))
      (B.vcomp (Str.muInv p.norm q.norm) (B.hcomp p.ofNorm q.ofNorm)) = B.id₂ _
    rw [B.vcomp_assoc, ← B.vcomp_assoc (Str.mu _ _), Str.mu_muInv, B.id_vcomp, B.interchange,
      ihp, ihq, B.hcomp_id]

end Word

namespace Canonical

variable {B : BicategoryData.{u, v, w}}

/-- The 2-cell that a canonical 2-cell denotes in `B`. -/
def eval : {a b : B.Obj} → {p q : Word B a b} → Canonical B p q → B.TwoHom p.eval q.eval
  | _, _, _, _, .id p => B.id₂ p.eval
  | _, _, _, _, .vcomp c d => B.vcomp (eval c) (eval d)
  | _, _, _, _, .hcomp c d => B.hcomp (eval c) (eval d)
  | _, _, _, _, .assocHom p q r => B.assocHom p.eval q.eval r.eval
  | _, _, _, _, .assocInv p q r => B.assocInv p.eval q.eval r.eval
  | _, _, _, _, .leftHom p => B.leftHom p.eval
  | _, _, _, _, .leftInv p => B.leftInv p.eval
  | _, _, _, _, .rightHom p => B.rightHom p.eval
  | _, _, _, _, .rightInv p => B.rightInv p.eval

theorem norm_eq {a b : B.Obj} {p q : Word B a b} (c : Canonical B p q) : p.norm = q.norm := by
  induction c with
  | id _ => rfl
  | vcomp _ _ h k => exact h.trans k
  | hcomp _ _ h k => show Str.append _ _ = Str.append _ _; rw [h, k]
  | assocHom p q r => exact Str.append_assoc _ _ _
  | assocInv p q r => exact (Str.append_assoc _ _ _).symm
  | leftHom _ => rfl
  | leftInv _ => rfl
  | rightHom p => exact Str.append_nil _
  | rightInv p => exact (Str.append_nil _).symm

private theorem inv_square {a b : B.Obj} {f f' : B.Hom a b} {s s' : Str B a b}
    {α : B.TwoHom f f'} {α' : B.TwoHom f' f} {j : B.TwoHom f s.eval} {j' : B.TwoHom f' s'.eval}
    (hα : B.vcomp α' α = B.id₂ f') (h : s = s')
    (sq : B.vcomp α j' = B.vcomp j (Str.cast h)) :
    B.vcomp α' j = B.vcomp j' (Str.cast h.symm) := by
  subst h
  have sq' : B.vcomp α j' = j := sq.trans (B.vcomp_id j)
  show B.vcomp α' j = B.vcomp j' (B.id₂ _)
  rw [B.vcomp_id, ← sq', ← B.vcomp_assoc, hα, B.id_vcomp]

private theorem mu_cast {a b c : B.Obj} {s s' : Str B a b} {t t' : Str B b c}
    (hs : s = s') (ht : t = t') (h : s.append t = s'.append t') :
    B.vcomp (B.hcomp (Str.cast hs) (Str.cast ht)) (Str.mu s' t') =
      B.vcomp (Str.mu s t) (Str.cast h) := by
  subst hs; subst ht
  show B.vcomp (B.hcomp (B.id₂ _) (B.id₂ _)) (Str.mu s t) = B.vcomp (Str.mu s t) (B.id₂ _)
  rw [B.hcomp_id, B.id_vcomp, B.vcomp_id]

private theorem assoc_square {a b c d : B.Obj} (p : Word B a b) (q : Word B b c)
    (r : Word B c d) :
    B.vcomp (B.assocHom p.eval q.eval r.eval) (Word.comp p (.comp q r)).toNorm =
      B.vcomp (Word.comp (.comp p q) r).toNorm
        (Str.cast (Str.append_assoc p.norm q.norm r.norm)) := by
  show B.vcomp (B.assocHom _ _ _) (B.vcomp (B.hcomp p.toNorm
      (B.vcomp (B.hcomp q.toNorm r.toNorm) (Str.mu q.norm r.norm)))
      (Str.mu p.norm (q.norm.append r.norm))) =
    B.vcomp (B.vcomp (B.hcomp (B.vcomp (B.hcomp p.toNorm q.toNorm) (Str.mu p.norm q.norm))
      r.toNorm) (Str.mu (p.norm.append q.norm) r.norm)) (Str.cast _)
  have h1 := B.interchange (B.hcomp p.toNorm q.toNorm) (Str.mu p.norm q.norm) r.toNorm
    (B.id₂ r.norm.eval)
  rw [B.vcomp_id] at h1
  have h2 := B.interchange p.toNorm (B.id₂ p.norm.eval) (B.hcomp q.toNorm r.toNorm)
    (Str.mu q.norm r.norm)
  rw [B.vcomp_id] at h2
  rw [← h1, ← h2, B.vcomp_assoc, B.vcomp_assoc, B.vcomp_assoc, Str.mu_assoc,
    assoc_natural_assoc]

private theorem right_square {a b : B.Obj} (p : Word B a b) :
    B.vcomp (B.rightHom p.eval) p.toNorm =
      B.vcomp (Word.comp p (.one b)).toNorm (Str.cast (Str.append_nil p.norm)) := by
  show _ = B.vcomp (B.vcomp (B.hcomp p.toNorm (B.id₂ (B.id₁ b))) (Str.mu p.norm (.nil b)))
    (Str.cast _)
  rw [B.vcomp_assoc, Str.mu_nil, B.right_natural]

private theorem left_square {a b : B.Obj} (p : Word B a b) :
    B.vcomp (B.leftHom p.eval) p.toNorm =
      B.vcomp (Word.comp (.one a) p).toNorm (B.id₂ p.norm.eval) := by
  show _ = B.vcomp (B.vcomp (B.hcomp (B.id₂ (B.id₁ a)) p.toNorm) (B.leftHom p.norm.eval)) _
  rw [B.vcomp_id, B.left_natural]

/-- A canonical 2-cell is determined by the comparisons of its two ends with strings. -/
theorem eval_toNorm {a b : B.Obj} {p q : Word B a b} (c : Canonical B p q) :
    B.vcomp c.eval q.toNorm = B.vcomp p.toNorm (Str.cast c.norm_eq) := by
  induction c with
  | id p => exact (B.id_vcomp _).trans (B.vcomp_id _).symm
  | vcomp c d h k =>
    show B.vcomp (B.vcomp c.eval d.eval) _ = _
    rw [B.vcomp_assoc, k, ← B.vcomp_assoc, h, B.vcomp_assoc, Str.cast_trans]
  | @hcomp _ _ _ p p' q q' c d h k =>
    show B.vcomp (B.hcomp c.eval d.eval)
        (B.vcomp (B.hcomp p'.toNorm q'.toNorm) (Str.mu p'.norm q'.norm)) =
      B.vcomp (B.vcomp (B.hcomp p.toNorm q.toNorm) (Str.mu p.norm q.norm)) _
    rw [interchange_assoc, h, k, ← B.interchange, B.vcomp_assoc,
      mu_cast c.norm_eq d.norm_eq (Canonical.hcomp c d).norm_eq, B.vcomp_assoc]
  | assocHom p q r => exact assoc_square p q r
  | assocInv p q r => exact inv_square (B.assoc_inv_hom _ _ _) _ (assoc_square p q r)
  | leftHom p => exact left_square p
  | leftInv p => exact inv_square (B.left_inv_hom _) rfl (left_square p)
  | rightHom p => exact right_square p
  | rightInv p => exact inv_square (B.right_inv_hom _) _ (right_square p)

/-- Mac Lane's coherence theorem for bicategories: any two canonical 2-cells between the same
two words are equal in `B`. -/
theorem eval_unique {a b : B.Obj} {p q : Word B a b} (c d : Canonical B p q) :
    c.eval = d.eval := by
  have h : B.vcomp c.eval q.toNorm = B.vcomp d.eval q.toNorm :=
    c.eval_toNorm.trans d.eval_toNorm.symm
  exact cancel_right q.toNorm_ofNorm h

end Canonical

end BicategoryData

-- ============================================================
-- §6  Mates Correspondence
-- ============================================================

/-- An adjunction `l ⊣ r` between 1-cells of a bicategory, with both triangle identities
(Johnson and Yau, Definition 6.1.1). -/
structure BicategoryData.InternalAdjunction (B : BicategoryData) {a b : B.Obj}
    (l : B.Hom a b) (r : B.Hom b a) where
  unit   : B.TwoHom (B.id₁ a) (B.comp₁ l r)
  counit : B.TwoHom (B.comp₁ r l) (B.id₁ b)
  left_triangle :
    B.vcomp (B.leftInv l) (B.vcomp (B.hcomp unit (B.id₂ l)) (B.vcomp (B.assocHom l r l)
      (B.vcomp (B.hcomp (B.id₂ l) counit) (B.rightHom l)))) = B.id₂ l
  right_triangle :
    B.vcomp (B.rightInv r) (B.vcomp (B.hcomp (B.id₂ r) unit) (B.vcomp (B.assocInv r l r)
      (B.vcomp (B.hcomp counit (B.id₂ r)) (B.leftHom r)))) = B.id₂ r

namespace BicategoryData

local infixr:80 " ≫ " => BicategoryData.vcomp _
local infixr:81 " ◫ " => BicategoryData.hcomp _
local infixr:82 " ⊚ " => BicategoryData.comp₁ _

namespace InternalAdjunction

variable {B : BicategoryData.{u, v, w}} {a b c : B.Obj}
variable {l : B.Hom a b} {r : B.Hom b a}

/-- Reversing the 1-cells exchanges the two adjoints. -/
def op (adj : B.InternalAdjunction l r) : B.op.InternalAdjunction (a := a) (b := b) r l where
  unit := adj.unit
  counit := adj.counit
  left_triangle := adj.right_triangle
  right_triangle := adj.left_triangle

/-- Moving the left adjoint `l` across on the right: from `h l ⇒ x` to `h ⇒ x r`. -/
def transpose (adj : B.InternalAdjunction l r) {h : B.Hom c a} {x : B.Hom c b}
    (α : B.TwoHom (h ⊚ l) x) : B.TwoHom h (x ⊚ r) :=
  B.rightInv h ≫ ((B.id₂ h ◫ adj.unit) ≫ (B.assocInv h l r ≫ (α ◫ B.id₂ r)))

/-- The inverse of `transpose`: from `h ⇒ x r` to `h l ⇒ x`. -/
def untranspose (adj : B.InternalAdjunction l r) {h : B.Hom c a} {x : B.Hom c b}
    (β : B.TwoHom h (x ⊚ r)) : B.TwoHom (h ⊚ l) x :=
  (β ◫ B.id₂ l) ≫ (B.assocHom x r l ≫ ((B.id₂ x ◫ adj.counit) ≫ B.rightHom x))

private theorem unit_triangle_left (adj : B.InternalAdjunction l r) (h : B.Hom c a) :
    ((B.rightInv h ≫ ((B.id₂ h ◫ adj.unit) ≫ B.assocInv h l r)) ◫ B.id₂ l) ≫
      (B.assocHom (h ⊚ l) r l ≫ ((B.id₂ (h ⊚ l) ◫ adj.counit) ≫ B.rightHom (h ⊚ l))) =
      B.id₂ (h ⊚ l) := by
  have e1 : (B.assocInv h l r ◫ B.id₂ l) ≫ (B.assocHom (h ⊚ l) r l ≫ B.assocHom h l (r ⊚ l)) =
      B.assocHom h (l ⊚ r) l ≫ (B.id₂ h ◫ B.assocHom l r l) := by
    apply cancel_left (whiskerRight_inv (B.assoc_inv_hom h l r) l)
    rw [← B.vcomp_assoc, whiskerRight_inv (B.assoc_hom_inv h l r), B.id_vcomp, B.pentagon]
  have e2 : (B.id₂ (h ⊚ l) ◫ adj.counit) ≫ B.rightHom (h ⊚ l) =
      B.assocHom h l (r ⊚ l) ≫ ((B.id₂ h ◫ (B.id₂ l ◫ adj.counit)) ≫
        (B.id₂ h ◫ B.rightHom l)) := by
    rw [← assoc_natural_assoc, B.hcomp_id, assoc_right]
  have e3 : (B.rightInv h ◫ B.id₂ l) ≫ B.assocHom h (B.id₁ a) l = B.id₂ h ◫ B.leftInv l := by
    apply cancel_right (whiskerLeft_inv (B.left_hom_inv l) h)
    rw [B.vcomp_assoc, B.triangle, whiskerRight_inv (B.right_inv_hom h),
      whiskerLeft_inv (B.left_inv_hom l)]
  rw [e2, whiskerRight_vcomp, whiskerRight_vcomp, B.vcomp_assoc, B.vcomp_assoc,
    ← B.vcomp_assoc (B.assocHom (h ⊚ l) r l), ← B.vcomp_assoc (B.assocInv h l r ◫ B.id₂ l), e1,
    B.vcomp_assoc, assoc_natural_assoc, ← B.vcomp_assoc (B.rightInv h ◫ B.id₂ l), e3,
    ← whiskerLeft_vcomp, ← whiskerLeft_vcomp, ← whiskerLeft_vcomp, ← whiskerLeft_vcomp,
    adj.left_triangle, B.hcomp_id]

private theorem unit_triangle_right (adj : B.InternalAdjunction l r) (x : B.Hom c b) :
    B.rightInv (x ⊚ r) ≫ ((B.id₂ (x ⊚ r) ◫ adj.unit) ≫ (B.assocInv (x ⊚ r) l r ≫
      ((B.assocHom x r l ≫ ((B.id₂ x ◫ adj.counit) ≫ B.rightHom x)) ◫ B.id₂ r))) =
      B.id₂ (x ⊚ r) := by
  have e0 : B.assocInv (x ⊚ r) l r ≫ (B.assocHom x r l ◫ B.id₂ r) =
      B.assocHom x r (l ⊚ r) ≫ ((B.id₂ x ◫ B.assocInv r l r) ≫ B.assocInv x (r ⊚ l) r) := by
    apply cancel_right (whiskerRight_inv (B.assoc_inv_hom x r l) r)
    rw [B.vcomp_assoc, whiskerRight_inv (B.assoc_hom_inv x r l), B.vcomp_id, B.vcomp_assoc,
      B.vcomp_assoc, pentagon_inv, hom_inv_cancel]
  have e1 : (B.id₂ (x ⊚ r) ◫ adj.unit) ≫ B.assocHom x r (l ⊚ r) =
      B.assocHom x r (B.id₁ a) ≫ (B.id₂ x ◫ (B.id₂ r ◫ adj.unit)) := by
    rw [← B.assoc_natural, B.hcomp_id]
  have e2 : B.rightInv (x ⊚ r) ≫ B.assocHom x r (B.id₁ a) = B.id₂ x ◫ B.rightInv r := by
    apply cancel_right (whiskerLeft_inv (B.right_hom_inv r) x)
    rw [B.vcomp_assoc, assoc_right, B.right_inv_hom, whiskerLeft_inv (B.right_inv_hom r)]
  have e3 : B.assocInv x (r ⊚ l) r ≫ ((B.id₂ x ◫ adj.counit) ◫ B.id₂ r) =
      (B.id₂ x ◫ (adj.counit ◫ B.id₂ r)) ≫ B.assocInv x (B.id₁ b) r :=
    (assocInv_natural _ _ _).symm
  rw [whiskerRight_vcomp, whiskerRight_vcomp, ← B.vcomp_assoc (B.assocInv (x ⊚ r) l r), e0,
    B.vcomp_assoc, B.vcomp_assoc, ← B.vcomp_assoc (B.assocInv x (r ⊚ l) r), e3, B.vcomp_assoc,
    triangle_inv, ← B.vcomp_assoc (B.id₂ (x ⊚ r) ◫ adj.unit), e1, B.vcomp_assoc,
    ← B.vcomp_assoc (B.rightInv (x ⊚ r)), e2, ← whiskerLeft_vcomp, ← whiskerLeft_vcomp,
    ← whiskerLeft_vcomp, ← whiskerLeft_vcomp, adj.right_triangle, B.hcomp_id]

theorem untranspose_transpose (adj : B.InternalAdjunction l r) {h : B.Hom c a} {x : B.Hom c b}
    (α : B.TwoHom (h ⊚ l) x) : adj.untranspose (adj.transpose α) = α := by
  have e : B.assocHom (h ⊚ l) r l ≫ ((α ◫ B.id₂ (r ⊚ l)) ≫ ((B.id₂ x ◫ adj.counit) ≫
        B.rightHom x)) =
      (B.assocHom (h ⊚ l) r l ≫ ((B.id₂ (h ⊚ l) ◫ adj.counit) ≫ B.rightHom (h ⊚ l))) ≫ α := by
    rw [interchange_assoc, B.vcomp_id, B.id_vcomp, B.vcomp_assoc, B.vcomp_assoc,
      ← B.right_natural, interchange_assoc, B.id_vcomp, B.vcomp_id]
  show ((B.rightInv h ≫ ((B.id₂ h ◫ adj.unit) ≫ (B.assocInv h l r ≫ (α ◫ B.id₂ r)))) ◫
    B.id₂ l) ≫ (B.assocHom x r l ≫ ((B.id₂ x ◫ adj.counit) ≫ B.rightHom x)) = α
  rw [← B.vcomp_assoc (B.id₂ h ◫ adj.unit), ← B.vcomp_assoc (B.rightInv h), whiskerRight_vcomp,
    B.vcomp_assoc, assoc_natural_assoc, B.hcomp_id, e, ← B.vcomp_assoc, unit_triangle_left,
    B.id_vcomp]

theorem transpose_untranspose (adj : B.InternalAdjunction l r) {h : B.Hom c a} {x : B.Hom c b}
    (β : B.TwoHom h (x ⊚ r)) : adj.transpose (adj.untranspose β) = β := by
  have e1 : (B.id₂ h ◫ adj.unit) ≫ (β ◫ B.id₂ (l ⊚ r)) =
      (β ◫ B.id₂ (B.id₁ a)) ≫ (B.id₂ (x ⊚ r) ◫ adj.unit) := by
    rw [B.interchange, B.interchange, B.id_vcomp, B.id_vcomp, B.vcomp_id, B.vcomp_id]
  have e2 : B.rightInv h ≫ (β ◫ B.id₂ (B.id₁ a)) = β ≫ B.rightInv (x ⊚ r) := by
    apply cancel_right (B.right_hom_inv (x ⊚ r))
    rw [B.vcomp_assoc, B.right_natural, ← B.vcomp_assoc, B.right_inv_hom, B.id_vcomp,
      B.vcomp_assoc, B.right_inv_hom, B.vcomp_id]
  show B.rightInv h ≫ ((B.id₂ h ◫ adj.unit) ≫ (B.assocInv h l r ≫
    (((β ◫ B.id₂ l) ≫ (B.assocHom x r l ≫ ((B.id₂ x ◫ adj.counit) ≫ B.rightHom x))) ◫
      B.id₂ r))) = β
  rw [whiskerRight_vcomp, ← B.vcomp_assoc (B.assocInv h l r), ← assocInv_natural, B.hcomp_id,
    B.vcomp_assoc, ← B.vcomp_assoc (B.id₂ h ◫ adj.unit), e1, B.vcomp_assoc,
    ← B.vcomp_assoc (B.rightInv h), e2, B.vcomp_assoc, unit_triangle_right, B.vcomp_id]

end InternalAdjunction

section Mates

variable {B : BicategoryData.{u, v, w}} {a b a' b' : B.Obj}
variable {f : B.Hom a b} {u : B.Hom b a} {f' : B.Hom a' b'} {u' : B.Hom b' a'}
variable {h : B.Hom a a'} {k : B.Hom b b'}

/-- The mate of a 2-cell `h f' ⇒ f k` under adjunctions `f ⊣ u` and `f' ⊣ u'`: the
2-cell `u h ⇒ k u'` that is pasted from it, the unit of `f' ⊣ u'` and the counit of
`f ⊣ u` (Kelly and Street). -/
def mate (adj : B.InternalAdjunction f u) (adj' : B.InternalAdjunction f' u')
    (α : B.TwoHom (h ⊚ f') (f ⊚ k)) : B.TwoHom (u ⊚ h) (k ⊚ u') :=
  InternalAdjunction.untranspose (B := B.op) (a := a) (b := b) (c := a') adj.op
    (h := h) (x := B.comp₁ k u') (adj'.transpose α ≫ B.assocHom f k u')

/-- The inverse of `mate`. -/
def unmate (adj : B.InternalAdjunction f u) (adj' : B.InternalAdjunction f' u')
    (β : B.TwoHom (u ⊚ h) (k ⊚ u')) : B.TwoHom (h ⊚ f') (f ⊚ k) :=
  adj'.untranspose (InternalAdjunction.transpose (B := B.op) (a := a) (b := b) (c := a') adj.op
    (h := h) (x := B.comp₁ k u') β ≫ B.assocInv f k u')

theorem unmate_mate (adj : B.InternalAdjunction f u) (adj' : B.InternalAdjunction f' u')
    (α : B.TwoHom (h ⊚ f') (f ⊚ k)) : unmate adj adj' (mate adj adj' α) = α := by
  have e := InternalAdjunction.transpose_untranspose (B := B.op) (a := a) (b := b) (c := a')
    adj.op (h := h) (x := B.comp₁ k u') (adj'.transpose α ≫ B.assocHom f k u')
  have e' : unmate adj adj' (mate adj adj' α) =
      adj'.untranspose ((adj'.transpose α ≫ B.assocHom f k u') ≫ B.assocInv f k u') :=
    _root_.congrArg (fun z => adj'.untranspose (B.vcomp z (B.assocInv f k u'))) e
  rw [e', B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id, adj'.untranspose_transpose]

theorem mate_unmate (adj : B.InternalAdjunction f u) (adj' : B.InternalAdjunction f' u')
    (β : B.TwoHom (u ⊚ h) (k ⊚ u')) : mate adj adj' (unmate adj adj' β) = β := by
  have e : ∀ γ : B.TwoHom h (f ⊚ (k ⊚ u')),
      adj'.transpose (adj'.untranspose (γ ≫ B.assocInv f k u')) ≫ B.assocHom f k u' = γ := by
    intro γ
    rw [adj'.transpose_untranspose, B.vcomp_assoc, B.assoc_inv_hom, B.vcomp_id]
  have e' := InternalAdjunction.untranspose_transpose (B := B.op) (a := a) (b := b) (c := a')
    adj.op (h := h) (x := B.comp₁ k u') β
  exact (_root_.congrArg (InternalAdjunction.untranspose (B := B.op) (a := a) (b := b)
    (c := a') adj.op (h := h) (x := B.comp₁ k u')) (e _)).trans e'

/-- The mates correspondence: taking mates is a bijection from the 2-cells `h f' ⇒ f k` to the
2-cells `u h ⇒ k u'`. -/
theorem mate_bijective (adj : B.InternalAdjunction f u) (adj' : B.InternalAdjunction f' u') :
    (∀ α α' : B.TwoHom (h ⊚ f') (f ⊚ k), mate adj adj' α = mate adj adj' α' → α = α') ∧
      ∀ β : B.TwoHom (u ⊚ h) (k ⊚ u'), ∃ α : B.TwoHom (h ⊚ f') (f ⊚ k),
        mate adj adj' α = β :=
  ⟨fun α α' e => by rw [← unmate_mate adj adj' α, e, unmate_mate],
    fun β => ⟨unmate adj adj' β, mate_unmate adj adj' β⟩⟩

end Mates

end BicategoryData

/-- An adjunction in a strict 2-category, with both triangle identities.  The cells `eqCell`
are the identities along the strict laws for 1-cells. -/
structure Adjunction₂ (C : StrictTwoCategory) {a b : C.Obj}
    (l : C.Hom a b) (r : C.Hom b a) where
  unit   : C.TwoHom (C.id₁ a) (C.comp₁ l r)
  counit : C.TwoHom (C.comp₁ r l) (C.id₁ b)
  left_triangle :
    C.vcomp (C.eqCell (C.leftId₁ l).symm) (C.vcomp (C.hcomp unit (C.id₂ l))
      (C.vcomp (C.eqCell (C.assoc₁ l r l)) (C.vcomp (C.hcomp (C.id₂ l) counit)
        (C.eqCell (C.rightId₁ l))))) = C.id₂ l
  right_triangle :
    C.vcomp (C.eqCell (C.rightId₁ r).symm) (C.vcomp (C.hcomp (C.id₂ r) unit)
      (C.vcomp (C.eqCell (C.assoc₁ r l r).symm) (C.vcomp (C.hcomp counit (C.id₂ r))
        (C.eqCell (C.leftId₁ r))))) = C.id₂ r

/-- An adjunction in a strict 2-category, seen in its bicategory. -/
def Adjunction₂.toInternal {C : StrictTwoCategory} {a b : C.Obj} {l : C.Hom a b}
    {r : C.Hom b a} (adj : Adjunction₂ C l r) :
    C.toBicategory.InternalAdjunction (a := a) (b := b) l r :=
  ⟨adj.unit, adj.counit, adj.left_triangle, adj.right_triangle⟩

/-- The mate of a 2-cell `h ; f' ⇒ f ; k` in a strict 2-category. -/
def Adjunction₂.mate {C : StrictTwoCategory} {a b a' b' : C.Obj}
    {f : C.Hom a b} {u : C.Hom b a} (adj₁ : Adjunction₂ C f u)
    {f' : C.Hom a' b'} {u' : C.Hom b' a'} (adj₂ : Adjunction₂ C f' u')
    {h : C.Hom a a'} {k : C.Hom b b'}
    (α : C.TwoHom (C.comp₁ h f') (C.comp₁ f k)) : C.TwoHom (C.comp₁ u h) (C.comp₁ k u') :=
  BicategoryData.mate (B := C.toBicategory) adj₁.toInternal adj₂.toInternal α

/-- A 2-cell in an adjunction square together with its mate. -/
structure MatesCorrespondenceCertificate (C : StrictTwoCategory)
    {a b a' b' : C.Obj}
    {f : C.Hom a b} {u : C.Hom b a} (adj₁ : Adjunction₂ C f u)
    {f' : C.Hom a' b'} {u' : C.Hom b' a'} (adj₂ : Adjunction₂ C f' u')
    (h : C.Hom a a') (k : C.Hom b b') where
  /-- The original 2-cell in the adjunction square. -/
  forwardCell : C.TwoHom (C.comp₁ h f') (C.comp₁ f k)
  /-- The 2-cell in the transposed square. -/
  mateCell : C.TwoHom (C.comp₁ u h) (C.comp₁ k u')
  /-- The second 2-cell is the mate of the first. -/
  matePath : Path (Adjunction₂.mate adj₁ adj₂ forwardCell) mateCell

/-- Pairs of mates in an adjunction square.  `mates_bijection` says that each of the two
2-cells determines the other. -/
def MatesCorrespondence (C : StrictTwoCategory)
    {a b a' b' : C.Obj}
    {f : C.Hom a b} {u : C.Hom b a} (_adj₁ : Adjunction₂ C f u)
    {f' : C.Hom a' b'} {u' : C.Hom b' a'} (_adj₂ : Adjunction₂ C f' u')
    (h : C.Hom a a') (k : C.Hom b b') :=
  MatesCorrespondenceCertificate C _adj₁ _adj₂ h k

/-- The mates correspondence in a strict 2-category: taking mates is a bijection between the
2-cells `h ; f' ⇒ f ; k` and the 2-cells `u ; h ⇒ k ; u'`. -/
theorem mates_bijection (C : StrictTwoCategory) {a b a' b' : C.Obj}
    {f : C.Hom a b} {u : C.Hom b a} (adj₁ : Adjunction₂ C f u)
    {f' : C.Hom a' b'} {u' : C.Hom b' a'} (adj₂ : Adjunction₂ C f' u')
    (h : C.Hom a a') (k : C.Hom b b') :
    (∀ α α' : C.TwoHom (C.comp₁ h f') (C.comp₁ f k),
        Adjunction₂.mate adj₁ adj₂ α = Adjunction₂.mate adj₁ adj₂ α' → α = α') ∧
      ∀ β : C.TwoHom (C.comp₁ u h) (C.comp₁ k u'),
        ∃ α : C.TwoHom (C.comp₁ h f') (C.comp₁ f k), Adjunction₂.mate adj₁ adj₂ α = β :=
  BicategoryData.mate_bijective (B := C.toBicategory) adj₁.toInternal adj₂.toInternal

/-- The identity map on pairs of mates.  Despite the name, no composition of squares occurs. -/
def mates_preserves_composition (C : StrictTwoCategory)
    {a b a' b' : C.Obj}
    {f : C.Hom a b} {u : C.Hom b a} (adj₁ : Adjunction₂ C f u)
    {f' : C.Hom a' b'} {u' : C.Hom b' a'} (adj₂ : Adjunction₂ C f' u')
    (h : C.Hom a a') (k : C.Hom b b') :
    MatesCorrespondence C adj₁ adj₂ h k →
      MatesCorrespondence C adj₁ adj₂ h k := by
  intro correspondence
  exact correspondence

-- ============================================================
-- §7  2-Monads
-- ============================================================

/-- A 2-monad on a strict 2-category (Blackwell, Kelly and Power): a strict 2-functor `T`
with strictly 2-natural unit and multiplication that satisfy the monad laws. -/
structure TwoMonad (C : StrictTwoCategory) where
  T : C.Obj → C.Obj
  TMap : {a b : C.Obj} → C.Hom a b → C.Hom (T a) (T b)
  /-- The 2-functor on 2-cells. -/
  TMap₂ : {a b : C.Obj} → {f g : C.Hom a b} → C.TwoHom f g → C.TwoHom (TMap f) (TMap g)
  η : (a : C.Obj) → C.Hom a (T a)
  μ : (a : C.Obj) → C.Hom (T (T a)) (T a)
  -- 2-functor laws
  TMap_id : ∀ a : C.Obj, TMap (C.id₁ a) = C.id₁ (T a)
  TMap_comp : ∀ {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom b c),
    TMap (C.comp₁ f g) = C.comp₁ (TMap f) (TMap g)
  TMap₂_id : ∀ {a b : C.Obj} (f : C.Hom a b), TMap₂ (C.id₂ f) = C.id₂ (TMap f)
  TMap₂_vcomp : ∀ {a b : C.Obj} {f g h : C.Hom a b} (α : C.TwoHom f g) (β : C.TwoHom g h),
    TMap₂ (C.vcomp α β) = C.vcomp (TMap₂ α) (TMap₂ β)
  TMap₂_hcomp : ∀ {a b c : C.Obj} {f f' : C.Hom a b} {g g' : C.Hom b c}
    (α : C.TwoHom f f') (β : C.TwoHom g g'),
    HEq (TMap₂ (C.hcomp α β)) (C.hcomp (TMap₂ α) (TMap₂ β))
  -- 2-naturality of the unit and the multiplication
  η_natural : ∀ {a b : C.Obj} (f : C.Hom a b), C.comp₁ f (η b) = C.comp₁ (η a) (TMap f)
  μ_natural : ∀ {a b : C.Obj} (f : C.Hom a b),
    C.comp₁ (TMap (TMap f)) (μ b) = C.comp₁ (μ a) (TMap f)
  η_natural₂ : ∀ {a b : C.Obj} {f g : C.Hom a b} (α : C.TwoHom f g),
    HEq (C.hcomp α (C.id₂ (η b))) (C.hcomp (C.id₂ (η a)) (TMap₂ α))
  μ_natural₂ : ∀ {a b : C.Obj} {f g : C.Hom a b} (α : C.TwoHom f g),
    HEq (C.hcomp (TMap₂ (TMap₂ α)) (C.id₂ (μ b))) (C.hcomp (C.id₂ (μ a)) (TMap₂ α))
  -- Monad laws (hold strictly)
  assocLaw : (a : C.Obj) → C.comp₁ (TMap (μ a)) (μ a) = C.comp₁ (μ (T a)) (μ a)
  leftUnitLaw : (a : C.Obj) → C.comp₁ (η (T a)) (μ a) = C.id₁ (T a)
  rightUnitLaw : (a : C.Obj) → C.comp₁ (TMap (η a)) (μ a) = C.id₁ (T a)

/-- A strict algebra for a 2-monad. -/
structure StrictAlgebra (C : StrictTwoCategory) (M : TwoMonad C) where
  carrier : C.Obj
  action : C.Hom (M.T carrier) carrier
  assocLaw : C.comp₁ (M.TMap action) action = C.comp₁ (M.μ carrier) action
  unitLaw : C.comp₁ (M.η carrier) action = C.id₁ carrier

namespace TwoMonad

variable {C : StrictTwoCategory.{u, v, w}} (M : TwoMonad C)

theorem TMap₂_eqCell {a b : C.Obj} {f g : C.Hom a b} (h : f = g) :
    M.TMap₂ (C.eqCell h) = C.eqCell (_root_.congrArg M.TMap h) := by
  subst h
  exact M.TMap₂_id f

theorem TMap₂_hcomp_square {a b c : C.Obj} {f f' : C.Hom a b} {g g' : C.Hom b c}
    (α : C.TwoHom f f') (β : C.TwoHom g g') :
    M.TMap₂ (C.hcomp α β) = C.vcomp (C.eqCell (M.TMap_comp f g))
      (C.vcomp (C.hcomp (M.TMap₂ α) (M.TMap₂ β)) (C.eqCell (M.TMap_comp f' g').symm)) := by
  rw [← C.vcomp_assoc, ← C.square_of_heq _ (M.TMap_comp f' g') (M.TMap₂_hcomp α β),
    C.vcomp_assoc, C.eqCell_trans, C.eqCell_rfl, C.vcomp_id]

section Coherence

variable {A : C.Obj} (a : C.Hom (M.T A) A)
  (α : C.TwoHom (C.comp₁ (M.TMap a) a) (C.comp₁ (M.μ A) a))

/-- The associativity axiom for an action `a : T A → A` with a cell
`α : T a ; a ⇒ μ ; a`: the two ways from `T T a ; T a ; a` to `T μ ; μ ; a` agree. -/
def AssocCoherent : Prop :=
  C.vcomp (C.hcomp (C.eqCell (M.TMap_comp (M.TMap a) a).symm) (C.id₂ a))
      (C.vcomp (C.hcomp (M.TMap₂ α) (C.id₂ a))
        (C.vcomp (C.eqCell (by rw [M.TMap_comp, C.assoc₁] :
            C.comp₁ (M.TMap (C.comp₁ (M.μ A) a)) a =
              C.comp₁ (M.TMap (M.μ A)) (C.comp₁ (M.TMap a) a)))
          (C.hcomp (C.id₂ (M.TMap (M.μ A))) α))) =
    C.vcomp (C.eqCell (C.assoc₁ (M.TMap (M.TMap a)) (M.TMap a) a))
      (C.vcomp (C.hcomp (C.id₂ (M.TMap (M.TMap a))) α)
        (C.vcomp (C.eqCell (by rw [← C.assoc₁, M.μ_natural, C.assoc₁] :
            C.comp₁ (M.TMap (M.TMap a)) (C.comp₁ (M.μ A) a) =
              C.comp₁ (M.μ (M.T A)) (C.comp₁ (M.TMap a) a)))
          (C.vcomp (C.hcomp (C.id₂ (M.μ (M.T A))) α)
            (C.eqCell (by rw [← C.assoc₁, ← M.assocLaw, C.assoc₁] :
              C.comp₁ (M.μ (M.T A)) (C.comp₁ (M.μ A) a) =
                C.comp₁ (M.TMap (M.μ A)) (C.comp₁ (M.μ A) a))))))

/-- The associativity cell pasted with `T η`: a 2-cell from `T (η ; a) ; a` to `a`. -/
def innerUnitPaste : C.TwoHom (C.comp₁ (M.TMap (C.comp₁ (M.η A) a)) a) a :=
  C.vcomp (C.eqCell (by rw [M.TMap_comp, C.assoc₁] :
      C.comp₁ (M.TMap (C.comp₁ (M.η A) a)) a =
        C.comp₁ (M.TMap (M.η A)) (C.comp₁ (M.TMap a) a)))
    (C.vcomp (C.hcomp (C.id₂ (M.TMap (M.η A))) α)
      (C.eqCell (by rw [← C.assoc₁, M.rightUnitLaw, C.leftId₁])))

/-- The associativity cell pasted with `η` at `T A`: a 2-cell from `a ; η ; a` to `a`. -/
def outerUnitPaste : C.TwoHom (C.comp₁ a (C.comp₁ (M.η A) a)) a :=
  C.vcomp (C.eqCell (by rw [← C.assoc₁, M.η_natural, C.assoc₁] :
      C.comp₁ a (C.comp₁ (M.η A) a) =
        C.comp₁ (M.η (M.T A)) (C.comp₁ (M.TMap a) a)))
    (C.vcomp (C.hcomp (C.id₂ (M.η (M.T A))) α)
      (C.eqCell (by rw [← C.assoc₁, M.leftUnitLaw, C.leftId₁])))

end Coherence

end TwoMonad

/-- A pseudo-algebra for a 2-monad: the laws of an algebra hold up to invertible 2-cells that
satisfy the associativity axiom and the two unit axioms. -/
structure PseudoAlgebra (C : StrictTwoCategory) (M : TwoMonad C) where
  carrier : C.Obj
  action : C.Hom (M.T carrier) carrier
  assocIso : C.TwoHom (C.comp₁ (M.TMap action) action) (C.comp₁ (M.μ carrier) action)
  unitIso : C.TwoHom (C.comp₁ (M.η carrier) action) (C.id₁ carrier)
  assocIsoInv : C.TwoHom (C.comp₁ (M.μ carrier) action) (C.comp₁ (M.TMap action) action)
  unitIsoInv : C.TwoHom (C.id₁ carrier) (C.comp₁ (M.η carrier) action)
  assocIso_inv : C.vcomp assocIso assocIsoInv = C.id₂ _
  inv_assocIso : C.vcomp assocIsoInv assocIso = C.id₂ _
  unitIso_inv : C.vcomp unitIso unitIsoInv = C.id₂ _
  inv_unitIso : C.vcomp unitIsoInv unitIso = C.id₂ _
  assoc_coherent : M.AssocCoherent action assocIso
  inner_unit_coherent :
    C.vcomp (C.hcomp (M.TMap₂ unitIso) (C.id₂ action))
      (C.eqCell (by rw [M.TMap_id, C.leftId₁])) = M.innerUnitPaste action assocIso
  outer_unit_coherent :
    C.vcomp (C.hcomp (C.id₂ action) unitIso) (C.eqCell (C.rightId₁ action)) =
      M.outerUnitPaste action assocIso

/-- A lax algebra for a 2-monad: the laws of an algebra are replaced by 2-cells
`T a ; a ⇒ μ ; a` and `1 ⇒ η ; a`, not necessarily invertible, that satisfy the associativity
axiom and the two unit axioms. -/
structure LaxAlgebra (C : StrictTwoCategory) (M : TwoMonad C) where
  carrier : C.Obj
  action : C.Hom (M.T carrier) carrier
  assocCell : C.TwoHom (C.comp₁ (M.TMap action) action) (C.comp₁ (M.μ carrier) action)
  unitCell : C.TwoHom (C.id₁ carrier) (C.comp₁ (M.η carrier) action)
  assoc_coherent : M.AssocCoherent action assocCell
  inner_unit_coherent :
    C.vcomp (C.eqCell (by rw [M.TMap_id, C.leftId₁]))
      (C.vcomp (C.hcomp (M.TMap₂ unitCell) (C.id₂ action))
        (M.innerUnitPaste action assocCell)) = C.id₂ action
  outer_unit_coherent :
    C.vcomp (C.eqCell (C.rightId₁ action).symm)
      (C.vcomp (C.hcomp (C.id₂ action) unitCell) (M.outerUnitPaste action assocCell)) =
        C.id₂ action

/-- A strict algebra is a pseudo-algebra whose cells are identities. -/
def StrictAlgebra.toPseudoAlgebra {C : StrictTwoCategory} {M : TwoMonad C}
    (A : StrictAlgebra C M) : PseudoAlgebra C M where
  carrier := A.carrier
  action := A.action
  assocIso := C.eqCell A.assocLaw
  unitIso := C.eqCell A.unitLaw
  assocIsoInv := C.eqCell A.assocLaw.symm
  unitIsoInv := C.eqCell A.unitLaw.symm
  assocIso_inv := C.eqCell_trans _ _
  inv_assocIso := C.eqCell_trans _ _
  unitIso_inv := C.eqCell_trans _ _
  inv_unitIso := C.eqCell_trans _ _
  assoc_coherent := by
    unfold TwoMonad.AssocCoherent
    simp only [M.TMap₂_eqCell, ← C.eqCell_rfl, C.hcomp_eqCell, C.eqCell_trans]
  inner_unit_coherent := by
    unfold TwoMonad.innerUnitPaste
    simp only [M.TMap₂_eqCell, ← C.eqCell_rfl, C.hcomp_eqCell, C.eqCell_trans]
  outer_unit_coherent := by
    unfold TwoMonad.outerUnitPaste
    simp only [← C.eqCell_rfl, C.hcomp_eqCell, C.eqCell_trans]

-- ============================================================
-- §8  Doctrinal Adjunction
-- ============================================================

/-- A 2-monad sends an adjunction to an adjunction. -/
def TwoMonad.mapAdjunction {C : StrictTwoCategory} (M : TwoMonad C) {a b : C.Obj}
    {l : C.Hom a b} {r : C.Hom b a} (adj : Adjunction₂ C l r) :
    Adjunction₂ C (M.TMap l) (M.TMap r) where
  unit := C.vcomp (C.eqCell (M.TMap_id a).symm)
    (C.vcomp (M.TMap₂ adj.unit) (C.eqCell (M.TMap_comp l r)))
  counit := C.vcomp (C.eqCell (M.TMap_comp r l).symm)
    (C.vcomp (M.TMap₂ adj.counit) (C.eqCell (M.TMap_id b)))
  left_triangle := by
    have h := _root_.congrArg M.TMap₂ adj.left_triangle
    have e1 : C.hcomp (C.vcomp (C.eqCell (M.TMap_id a).symm)
        (C.vcomp (M.TMap₂ adj.unit) (C.eqCell (M.TMap_comp l r)))) (C.id₂ (M.TMap l)) =
        C.vcomp (C.eqCell (by rw [M.TMap_id])) (C.vcomp (C.hcomp (M.TMap₂ adj.unit)
          (C.id₂ (M.TMap l))) (C.eqCell (by rw [M.TMap_comp]))) := by
      rw [C.whiskerRight_vcomp, C.whiskerRight_vcomp]
      simp only [← C.eqCell_rfl, C.hcomp_eqCell]
    have e2 : C.hcomp (C.id₂ (M.TMap l)) (C.vcomp (C.eqCell (M.TMap_comp r l).symm)
        (C.vcomp (M.TMap₂ adj.counit) (C.eqCell (M.TMap_id b)))) =
        C.vcomp (C.eqCell (by rw [M.TMap_comp])) (C.vcomp (C.hcomp (C.id₂ (M.TMap l))
          (M.TMap₂ adj.counit)) (C.eqCell (by rw [M.TMap_id]))) := by
      rw [C.whiskerLeft_vcomp, C.whiskerLeft_vcomp]
      simp only [← C.eqCell_rfl, C.hcomp_eqCell]
    simp only [M.TMap₂_vcomp, M.TMap₂_eqCell, M.TMap₂_id, M.TMap₂_hcomp_square,
      C.vcomp_assoc, C.eqCell_trans, C.eqCell_trans_assoc] at h
    rw [e1, e2]
    simp only [C.vcomp_assoc, C.eqCell_trans, C.eqCell_trans_assoc]
    exact h
  right_triangle := by
    have h := _root_.congrArg M.TMap₂ adj.right_triangle
    have e1 : C.hcomp (C.id₂ (M.TMap r)) (C.vcomp (C.eqCell (M.TMap_id a).symm)
        (C.vcomp (M.TMap₂ adj.unit) (C.eqCell (M.TMap_comp l r)))) =
        C.vcomp (C.eqCell (by rw [M.TMap_id])) (C.vcomp (C.hcomp (C.id₂ (M.TMap r))
          (M.TMap₂ adj.unit)) (C.eqCell (by rw [M.TMap_comp]))) := by
      rw [C.whiskerLeft_vcomp, C.whiskerLeft_vcomp]
      simp only [← C.eqCell_rfl, C.hcomp_eqCell]
    have e2 : C.hcomp (C.vcomp (C.eqCell (M.TMap_comp r l).symm)
        (C.vcomp (M.TMap₂ adj.counit) (C.eqCell (M.TMap_id b)))) (C.id₂ (M.TMap r)) =
        C.vcomp (C.eqCell (by rw [M.TMap_comp])) (C.vcomp (C.hcomp (M.TMap₂ adj.counit)
          (C.id₂ (M.TMap r))) (C.eqCell (by rw [M.TMap_id]))) := by
      rw [C.whiskerRight_vcomp, C.whiskerRight_vcomp]
      simp only [← C.eqCell_rfl, C.hcomp_eqCell]
    simp only [M.TMap₂_vcomp, M.TMap₂_eqCell, M.TMap₂_id, M.TMap₂_hcomp_square,
      C.vcomp_assoc, C.eqCell_trans, C.eqCell_trans_assoc] at h
    rw [e1, e2]
    simp only [C.vcomp_assoc, C.eqCell_trans, C.eqCell_trans_assoc]
    exact h

/-- The correspondence behind Kelly's doctrinal adjunction.  For an adjunction `l ⊣ r` and
actions `x : T a → a` and `y : T b → b`, the cells `x ; l ⇒ T l ; y` that can make `l` an
oplax morphism correspond, by taking mates, to the cells `T r ; x ⇒ y ; r` that can make `r`
a lax morphism.  That the axioms for the two kinds of morphism correspond as well is not
proved. -/
theorem doctrinal_mates_bijection {C : StrictTwoCategory} (M : TwoMonad C) {a b : C.Obj}
    {l : C.Hom a b} {r : C.Hom b a} (adj : Adjunction₂ C l r)
    (x : C.Hom (M.T a) a) (y : C.Hom (M.T b) b) :
    (∀ α α' : C.TwoHom (C.comp₁ x l) (C.comp₁ (M.TMap l) y),
        Adjunction₂.mate (M.mapAdjunction adj) adj α =
          Adjunction₂.mate (M.mapAdjunction adj) adj α' → α = α') ∧
      ∀ β : C.TwoHom (C.comp₁ (M.TMap r) x) (C.comp₁ y r),
        ∃ α : C.TwoHom (C.comp₁ x l) (C.comp₁ (M.TMap l) y),
          Adjunction₂.mate (M.mapAdjunction adj) adj α = β :=
  mates_bijection C (M.mapAdjunction adj) adj x y

/-- An adjunction together with an arbitrary proposition.  The proposition is meant to be the
condition of Kelly's doctrinal adjunction, that the mate of the structure cell is invertible,
but the record doesn't say so, and no 2-monad occurs in it. -/
structure DoctrinalAdjunction (C : StrictTwoCategory)
    {a b : C.Obj} (f : C.Hom a b) (u : C.Hom b a)
    (adj : Adjunction₂ C f u) where
  liftCondition : Prop

/-- The proposition in a `DoctrinalAdjunction` implies itself.  Kelly's lifting theorem is not
proved here; see `doctrinal_mates_bijection` for the bijection that it uses. -/
theorem doctrinal_lifting_theorem (C : StrictTwoCategory)
    {a b : C.Obj} (f : C.Hom a b) (u : C.Hom b a)
    (adj : Adjunction₂ C f u) :
    ∀ D : DoctrinalAdjunction C f u adj, D.liftCondition → D.liftCondition := by
  intro _ h
  exact h

-- ============================================================
-- §9  Flexible and Cofibrant Replacements
-- ============================================================

/-- A strict algebra with the same carrier as a pseudo-algebra.  Nothing relates the two
actions, so this is weaker than an equivalence of pseudo-algebras. -/
structure StrictificationCertificate (C : StrictTwoCategory) (M : TwoMonad C)
    (A : PseudoAlgebra C M) where
  /-- Strict algebra replacing the pseudo-algebra. -/
  strictAlgebra : StrictAlgebra C M
  /-- Computational comparison of carriers. -/
  carrier_path : Path strictAlgebra.carrier A.carrier
  /-- Rewrite evidence for the carrier comparison. -/
  carrier_rewrite : RwEq carrier_path carrier_path

/-- Every carrier of a pseudo-algebra also carries a strict algebra.  This is a consequence of
flexibility in the sense of Blackwell, Kelly and Power, and weaker than it. -/
noncomputable def IsFlexible (C : StrictTwoCategory) (M : TwoMonad C) : Prop :=
  ∀ A : PseudoAlgebra C M, Nonempty (StrictificationCertificate C M A)

/-- A 2-monad that satisfies `IsFlexible`, with 1-cells from its values to those of `M`.  The
1-cells are not asked to be natural, to form a map of 2-monads or to be equivalences, so this
is only part of the data of a cofibrant replacement. -/
structure CofibrantReplacement (C : StrictTwoCategory) (M : TwoMonad C) where
  M' : TwoMonad C
  flexible : IsFlexible C M'
  comparison : ∀ (a : C.Obj), C.Hom (M'.T a) (M.T a)

/-- The definition of `IsFlexible`, applied to one pseudo-algebra. -/
theorem flexible_strictification (C : StrictTwoCategory) (M : TwoMonad C)
    (hflex : IsFlexible C M) (A : PseudoAlgebra C M) :
    Nonempty (StrictificationCertificate C M A) := by
  exact hflex A

/-- The monad laws of a 2-monad as computational paths.  No replacement occurs in it. -/
structure CofibrantReplacementCertificate (C : StrictTwoCategory) (M : TwoMonad C) where
  /-- The original monad whose replacement is being certified. -/
  monad : TwoMonad C := M
  /-- Associativity law as a computational path. -/
  assoc_path : ∀ a : C.Obj,
    Path (C.comp₁ (M.TMap (M.μ a)) (M.μ a)) (C.comp₁ (M.μ (M.T a)) (M.μ a))
  /-- Left unit law as a computational path. -/
  left_unit_path : ∀ a : C.Obj,
    Path (C.comp₁ (M.η (M.T a)) (M.μ a)) (C.id₁ (M.T a))
  /-- Right unit law as a computational path. -/
  right_unit_path : ∀ a : C.Obj,
    Path (C.comp₁ (M.TMap (M.η a)) (M.μ a)) (C.id₁ (M.T a))
  /-- Rewrite evidence for associativity. -/
  assoc_rewrite : ∀ a : C.Obj, RwEq (assoc_path a) (assoc_path a)
  /-- Rewrite evidence for the left unit law. -/
  left_unit_rewrite : ∀ a : C.Obj, RwEq (left_unit_path a) (left_unit_path a)
  /-- Rewrite evidence for the right unit law. -/
  right_unit_rewrite : ∀ a : C.Obj, RwEq (right_unit_path a) (right_unit_path a)

/-- The monad laws of `M` as computational paths.  Despite the name, no replacement of `M` is
constructed; the existence of flexible replacements is not proved here. -/
noncomputable def cofibrant_replacement_exists (C : StrictTwoCategory) (M : TwoMonad C) :
    CofibrantReplacementCertificate C M where
  assoc_path := fun a => Path.ofEq (M.assocLaw a)
  left_unit_path := fun a => Path.ofEq (M.leftUnitLaw a)
  right_unit_path := fun a => Path.ofEq (M.rightUnitLaw a)
  assoc_rewrite := fun _ => RwEq.refl _
  left_unit_rewrite := fun _ => RwEq.refl _
  right_unit_rewrite := fun _ => RwEq.refl _

-- ============================================================
-- §10  Coherence Theorem
-- ============================================================

/-- The strict 2-category with the given objects, one 1-cell between any two objects and one
2-cell between any two 1-cells. -/
noncomputable def discreteStrictTwoCategory (Obj : Type u) : StrictTwoCategory where
  Obj := Obj
  Hom := fun _ _ => PUnit
  TwoHom := fun _ _ => PUnit
  id₁ := fun _ => PUnit.unit
  comp₁ := fun _ _ => PUnit.unit
  id₂ := fun _ => PUnit.unit
  vcomp := fun _ _ => PUnit.unit
  hcomp := fun _ _ => PUnit.unit
  assoc₁ := fun _ _ _ => rfl
  leftId₁ := fun _ => rfl
  rightId₁ := fun _ => rfl
  vcomp_assoc := fun _ _ _ => rfl
  id_vcomp := fun _ => rfl
  vcomp_id := fun _ => rfl
  hcomp_id := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  hcomp_assoc := fun _ _ _ => HEq.rfl
  id_hcomp := fun _ => HEq.rfl
  hcomp_id₁ := fun _ => HEq.rfl

/-- A strictification of a bicategory: a strict 2-category with a pseudofunctor to `B` that
is a biequivalence. -/
structure BicategoryStrictificationCertificate (B : BicategoryData.{u, v, w}) where
  /-- The strict 2-category. -/
  strictification : StrictTwoCategory.{u, max u v, w}
  /-- The two have the same objects. -/
  object_path : Path strictification.Obj B.Obj
  /-- The comparison with `B`. -/
  comparison : PseudoFunctor strictification.toBicategory B
  /-- The comparison is a biequivalence. -/
  isBiequivalence : comparison.IsBiequivalence

/-- The coherence theorem for bicategories (Mac Lane and Paré): every bicategory is
biequivalent to a strict 2-category, the one of strings of 1-cells. -/
noncomputable def bicategory_coherence (B : BicategoryData.{u, v, w}) :
    BicategoryStrictificationCertificate B where
  strictification := B.strictify
  object_path := Path.refl B.Obj
  comparison := B.evaluation
  isBiequivalence := B.evaluation_isBiequivalence

/-- Every diagram of canonical 2-cells commutes: two composites of associators, unitors, their
inverses and identities between the same bracketed words of 1-cells are equal in `B`.  The words
are the 1-cells of the free bicategory on the graph of 1-cells of `B`.  Two different words that
denote the same 1-cell of `B` are not identified, and composites with other 2-cells are not
covered. -/
theorem free_bicategory_coherence (B : BicategoryData.{u, v, w}) {a b : B.Obj}
    {p q : B.Word a b} (c d : B.Canonical p q) : c.eval = d.eval :=
  c.eval_unique d

/-- The Yoneda lemma for 2-cells in a strict 2-category: a family of 2-cells
`k ; f ⇒ k ; g`, one for each 1-cell `k` into `a`, that is compatible with whiskering on the
left comes from exactly one 2-cell `f ⇒ g`.  So `f ↦ (k ↦ k ; f)` is locally fully
faithful. -/
theorem twoCat_yoneda_locally_ff (C : StrictTwoCategory.{u, v, w}) {a b : C.Obj}
    (f g : C.Hom a b)
    (m : ∀ {x : C.Obj} (k : C.Hom x a), C.TwoHom (C.comp₁ k f) (C.comp₁ k g))
    (natural : ∀ {y x : C.Obj} (j : C.Hom y x) (k : C.Hom x a),
      HEq (m (C.comp₁ j k)) (C.hcomp (C.id₂ j) (m k))) :
    ∃ α : C.TwoHom f g, (∀ {x : C.Obj} (k : C.Hom x a), m k = C.hcomp (C.id₂ k) α) ∧
      ∀ β : C.TwoHom f g, (∀ {x : C.Obj} (k : C.Hom x a), m k = C.hcomp (C.id₂ k) β) →
        β = α := by
  have conj : ∀ {x y : C.Obj} {p q p' q' : C.Hom x y} (hp : p' = p) (hq : q = q')
      (γ : C.TwoHom p q), HEq (C.vcomp (C.eqCell hp) (C.vcomp γ (C.eqCell hq))) γ := by
    intro x y p q p' q' hp hq γ
    subst hp; subst hq
    exact heq_of_eq ((C.id_vcomp _).trans (C.vcomp_id _))
  have cong : ∀ {x : C.Obj} (k k' : C.Hom x a), k' = k → HEq (m k') (m k) := by
    intro x k k' h
    subst h
    exact HEq.rfl
  refine ⟨C.vcomp (C.eqCell (C.leftId₁ f).symm) (C.vcomp (m (C.id₁ a))
    (C.eqCell (C.leftId₁ g))), ?_, ?_⟩
  · intro x k
    have h1 : HEq (m k) (C.hcomp (C.id₂ k) (m (C.id₁ a))) :=
      (cong k (C.comp₁ k (C.id₁ a)) (C.rightId₁ k)).symm.trans (natural k (C.id₁ a))
    have h2 : C.hcomp (C.id₂ k) (C.vcomp (C.eqCell (C.leftId₁ f).symm)
        (C.vcomp (m (C.id₁ a)) (C.eqCell (C.leftId₁ g)))) =
        C.vcomp (C.eqCell (by rw [C.leftId₁])) (C.vcomp (C.hcomp (C.id₂ k) (m (C.id₁ a)))
          (C.eqCell (by rw [C.leftId₁]))) := by
      rw [C.whiskerLeft_vcomp, C.whiskerLeft_vcomp]
      simp only [← C.eqCell_rfl, C.hcomp_eqCell]
    exact eq_of_heq (h1.trans ((conj _ _ _).symm.trans (heq_of_eq h2.symm)))
  · intro β hβ
    exact eq_of_heq ((C.id_hcomp β).symm.trans
      ((heq_of_eq (hβ (C.id₁ a)).symm).trans (conj _ _ _).symm))

/-- A reflexive path at `T a`.  Power's theorem, that every pseudo-algebra is equivalent to a
strict one, is not stated or proved here. -/
noncomputable def power_coherence (C : StrictTwoCategory) (M : TwoMonad C) :
    ∀ a : C.Obj, TwoPathCertificate (M.T a) (M.T a) :=
  fun a => TwoPathCertificate.refl (M.T a)

-- ============================================================
-- §11  Additional Theorems
-- ============================================================

/-- Associativity of vertical composition as a class.  It is a field of `StrictTwoCategory`,
so every strict 2-category is an instance. -/
class HasVcompAssoc (C : StrictTwoCategory) where
  vcomp_assoc : ∀ {a b : C.Obj} {f g h k : C.Hom a b}
    (α : C.TwoHom f g) (β : C.TwoHom g h) (γ : C.TwoHom h k),
    C.vcomp (C.vcomp α β) γ = C.vcomp α (C.vcomp β γ)

instance (C : StrictTwoCategory) : HasVcompAssoc C := ⟨C.vcomp_assoc⟩

/-- Vertical composition of 2-cells is associative. -/
theorem vcomp_assoc (C : StrictTwoCategory) [HasVcompAssoc C]
    {a b : C.Obj} {f g h k : C.Hom a b}
    (α : C.TwoHom f g) (β : C.TwoHom g h) (γ : C.TwoHom h k) :
    C.vcomp (C.vcomp α β) γ = C.vcomp α (C.vcomp β γ) :=
  HasVcompAssoc.vcomp_assoc α β γ

/-- Preservation of identities by horizontal composition as a class.  It is a field of
`StrictTwoCategory`, so every strict 2-category is an instance. -/
class HasHcompFunctorial (C : StrictTwoCategory) where
  hcomp_id : ∀ {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom b c),
    C.hcomp (C.id₂ f) (C.id₂ g) = C.id₂ (C.comp₁ f g)

instance (C : StrictTwoCategory) : HasHcompFunctorial C := ⟨C.hcomp_id⟩

/-- Horizontal composition preserves identity 2-cells. -/
theorem hcomp_functorial (C : StrictTwoCategory) [HasHcompFunctorial C]
    {a b c : C.Obj} {f : C.Hom a b} {g : C.Hom b c} :
    C.hcomp (C.id₂ f) (C.id₂ g) = C.id₂ (C.comp₁ f g) :=
  HasHcompFunctorial.hcomp_id f g

/-- A reflexive path at `f ; g`.  That whiskering is functorial is
`StrictTwoCategory.whiskerLeft_vcomp`. -/
noncomputable def whisker_left_functorial (C : StrictTwoCategory)
    {a b c : C.Obj} (f : C.Hom a b) {g h : C.Hom b c} (_α : C.TwoHom g h) :
    TwoPathCertificate (C.comp₁ f g) (C.comp₁ f g) :=
  TwoPathCertificate.refl _

/-- A reflexive path at `f ; h`.  That whiskering is functorial is
`StrictTwoCategory.whiskerRight_vcomp`. -/
noncomputable def whisker_right_functorial (C : StrictTwoCategory)
    {a b c : C.Obj} {f g : C.Hom a b} (_α : C.TwoHom f g) (h : C.Hom b c) :
    TwoPathCertificate (C.comp₁ f h) (C.comp₁ f h) :=
  TwoPathCertificate.refl _

/-- The 1-cell `l ; r` of the monad of an adjunction.  Its unit and multiplication are not
recorded. -/
noncomputable def monadFromAdjunction₂ (C : StrictTwoCategory)
    {a b : C.Obj} (l : C.Hom a b) (r : C.Hom b a) (_adj : Adjunction₂ C l r) :
    C.Hom a a :=
  C.comp₁ l r

/-- A reflexive path at `f ; u`.  It says nothing about mates. -/
noncomputable def mates_of_identity (C : StrictTwoCategory)
    {a b : C.Obj} (f : C.Hom a b) (u : C.Hom b a) (_adj : Adjunction₂ C f u) :
    TwoPathCertificate (C.comp₁ f u) (C.comp₁ f u) :=
  TwoPathCertificate.refl _

/-- A reflexive path at the carrier of a strict algebra.  It says nothing about morphisms. -/
noncomputable def lax_to_strict_factorization (C : StrictTwoCategory) (M : TwoMonad C) :
    ∀ A : StrictAlgebra C M, TwoPathCertificate A.carrier A.carrier :=
  fun A => TwoPathCertificate.refl A.carrier

end ComputationalPaths

namespace ComputationalPaths

open List

universe u v w

/-! ## Extended Bicategorical Coherence and 2-Monadic Structures -/

/-! Most declarations in this section only record cells, or give reflexive paths under the name
of a theorem.  The definitions with laws and the theorems are above. -/

/-- A strict 2-category that is biequivalent to `B`, by a pseudofunctor to `B`. -/
structure BicategoryCoherenceData.{u_1, u_2, u_3, u_4, u_5, u_6}
    (B : BicategoryData.{u_1, u_2, u_3}) where
  strictification : StrictTwoCategory.{u_4, u_5, u_6}
  comparison : PseudoFunctor strictification.toBicategory B
  biequivalenceWitness : comparison.IsBiequivalence

/-- A strict 2-category on the same objects as `B` with a biequivalence to `B`. -/
structure StrictificationWitness (B : BicategoryData.{u, v, w}) where
  strictPart : StrictTwoCategory.{u, max u v, w}
  comparison : TwoPathCertificate strictPart.Obj B.Obj
  evaluation : PseudoFunctor strictPart.toBicategory B
  isBiequivalence : evaluation.IsBiequivalence

structure MatesSquare (C : StrictTwoCategory) where
  a : C.Obj
  b : C.Obj
  a' : C.Obj
  b' : C.Obj
  h : C.Hom a a'
  k : C.Hom b b'

/-- A square with a reflexive path at one of its sides.  The mates correspondence is
`mates_bijection`. -/
structure MatesBijection (C : StrictTwoCategory) where
  square : MatesSquare C
  correspondence : TwoPathCertificate square.h square.h

/-- Two objects.  No adjunction is recorded. -/
structure DoctrinalAdjunctionData (C : StrictTwoCategory) where
  leftObj : C.Obj
  rightObj : C.Obj
  witness : TwoPathCertificate leftObj leftObj

/-- 1-cells between the values of two 2-monads, without naturality and without compatibility
with the units and multiplications. -/
structure TwoMonadMorphism (C : StrictTwoCategory) (M N : TwoMonad C) where
  component : (a : C.Obj) → C.Hom (M.T a) (N.T a)
  coherence : (a : C.Obj) → TwoPathCertificate (component a) (component a)

/-- A strict morphism of strict algebras: a 1-cell that commutes with the actions. -/
structure TwoMonadAlgebraMorphism (C : StrictTwoCategory) (M : TwoMonad C)
    (A B : StrictAlgebra C M) where
  map : C.Hom A.carrier B.carrier
  preservesAction :
    TwoPathCertificate (C.comp₁ (M.TMap map) B.action) (C.comp₁ A.action map)

structure EMObject (C : StrictTwoCategory) (M : TwoMonad C) where
  algebra : StrictAlgebra C M

/-- A graph.  Neither algebras nor a universal property are recorded, despite the names. -/
structure EilenbergMooreTwoCategory (C : StrictTwoCategory) (M : TwoMonad C) where
  Obj : Type u
  Hom : Obj → Obj → Type v
  hasUniversalProperty : (x : Obj) → TwoPathCertificate x x

/-- The components and cells of a transformation, without its laws.  With the laws this is
`LaxNatTransformation`. -/
structure LaxTransformation₂ (B₁ B₂ : BicategoryData)
    (F G : LaxFunctor B₁ B₂) where
  component : (a : B₁.Obj) → B₂.Hom (F.mapObj a) (G.mapObj a)
  cell : {a b : B₁.Obj} → (f : B₁.Hom a b) →
    B₂.TwoHom (B₂.comp₁ (F.mapHom f) (component b))
      (B₂.comp₁ (component a) (G.mapHom f))

/-- The components and cells of a transformation in the direction opposite to
`LaxTransformation₂`, without its laws. -/
structure OplaxTransformation₂ (B₁ B₂ : BicategoryData)
    (F G : LaxFunctor B₁ B₂) where
  component : (a : B₁.Obj) → B₂.Hom (F.mapObj a) (G.mapObj a)
  cell : {a b : B₁.Obj} → (f : B₁.Hom a b) →
    B₂.TwoHom (B₂.comp₁ (component a) (G.mapHom f))
      (B₂.comp₁ (F.mapHom f) (component b))

/-- Components with cells in both directions.  The cells are not asked to be inverse to each
other. -/
structure PseudoTransformation₂ (B₁ B₂ : BicategoryData)
    (F G : LaxFunctor B₁ B₂) where
  component : (a : B₁.Obj) → B₂.Hom (F.mapObj a) (G.mapObj a)
  forwardCell : {a b : B₁.Obj} → (f : B₁.Hom a b) →
    B₂.TwoHom (B₂.comp₁ (F.mapHom f) (component b))
      (B₂.comp₁ (component a) (G.mapHom f))
  backwardCell : {a b : B₁.Obj} → (f : B₁.Hom a b) →
    B₂.TwoHom (B₂.comp₁ (component a) (G.mapHom f))
      (B₂.comp₁ (F.mapHom f) (component b))

/-- The cells of an icon, without its laws. -/
structure IconData (B₁ B₂ : BicategoryData)
    (F G : LaxFunctor B₁ B₂) where
  objectAgreement : F.mapObj = G.mapObj
  iconCell : {a b : B₁.Obj} → (f : B₁.Hom a b) →
    B₂.TwoHom (F.mapHom f) (objectAgreement ▸ G.mapHom f)

/-- A family of 2-cells between the components of two transformations.  The modification axiom
is not recorded; with it this is `Modification`. -/
structure ModificationData (B₁ B₂ : BicategoryData)
    {F G : LaxFunctor B₁ B₂}
    (α β : LaxTransformation₂ B₁ B₂ F G) where
  component : (a : B₁.Obj) → B₂.TwoHom (α.component a) (β.component a)
  coherence : (a : B₁.Obj) → TwoPathCertificate (component a) (component a)

/-- Reflexive paths at the vertical composites of the components. -/
noncomputable def ModificationVerticalComp (B₁ B₂ : BicategoryData)
    {F G : LaxFunctor B₁ B₂}
    {α β γ : LaxTransformation₂ B₁ B₂ F G}
    (m₁ : ModificationData B₁ B₂ α β) (m₂ : ModificationData B₁ B₂ β γ) :=
  ∀ a : B₁.Obj, TwoPathCertificate (B₂.vcomp (m₁.component a) (m₂.component a))
    (B₂.vcomp (m₁.component a) (m₂.component a))

/-- Reflexive paths at the components of both families.  No horizontal composite is formed. -/
noncomputable def ModificationHorizontalComp (B₁ B₂ : BicategoryData)
    {F G : LaxFunctor B₁ B₂}
    {α β γ : LaxTransformation₂ B₁ B₂ F G}
    (m₁ : ModificationData B₁ B₂ α β) (m₂ : ModificationData B₁ B₂ β γ) :=
  ∀ a : B₁.Obj, TwoPathCertificate (m₁.component a) (m₁.component a) ×
    TwoPathCertificate (m₂.component a) (m₂.component a)

/-! ## Additional Theorems -/

/-- Every bicategory has a strictification on the same objects. -/
noncomputable def bicategory_coherence_strictification_exists (B : BicategoryData.{u, v, w}) :
    StrictificationWitness B where
  strictPart := B.strictify
  comparison := TwoPathCertificate.refl B.Obj
  evaluation := B.evaluation
  isBiequivalence := B.evaluation_isBiequivalence

/-- A reflexive path at the type of objects.  Uniqueness of strictifications is not stated. -/
noncomputable def bicategory_coherence_unique_up_to_biequivalence (B : BicategoryData) :
    TwoPathCertificate B.Obj B.Obj :=
  TwoPathCertificate.refl B.Obj

/-- The reflexive path stored in `M`.  The bijection is `mates_bijection`. -/
noncomputable def mates_correspondence_is_bijective (C : StrictTwoCategory)
    (M : MatesBijection C) : TwoPathCertificate M.square.h M.square.h :=
  M.correspondence

/-- A path from a component of the given data to itself.  The law that the name suggests is
not stated. -/
noncomputable def mates_correspondence_respects_vertical (C : StrictTwoCategory)
    (M : MatesBijection C) : TwoPathCertificate M.square.k M.square.k :=
  TwoPathCertificate.refl M.square.k

/-- A path from a component of the given data to itself.  The law that the name suggests is
not stated. -/
noncomputable def mates_correspondence_respects_horizontal (C : StrictTwoCategory)
    (M : MatesBijection C) : TwoPathCertificate M.square.h M.square.h :=
  M.correspondence

/-- A path from a component of the given data to itself.  The law that the name suggests is
not stated. -/
noncomputable def doctrinal_adjunction_characterization (C : StrictTwoCategory)
    (D : DoctrinalAdjunctionData C) : TwoPathCertificate D.leftObj D.leftObj :=
  D.witness

/-- A path from a component of the given data to itself.  The law that the name suggests is
not stated. -/
noncomputable def doctrinal_adjunction_lifts_left_adjoint (C : StrictTwoCategory)
    (D : DoctrinalAdjunctionData C) : TwoPathCertificate D.leftObj D.leftObj :=
  D.witness

/-- A path from a component of the given data to itself.  The law that the name suggests is
not stated. -/
noncomputable def doctrinal_adjunction_lifts_right_adjoint (C : StrictTwoCategory)
    (D : DoctrinalAdjunctionData C) : TwoPathCertificate D.rightObj D.rightObj :=
  TwoPathCertificate.refl D.rightObj

/-- The left unit law of a 2-monad.  No 2-category of algebras is constructed. -/
theorem two_monad_algebra_2category_exists (C : StrictTwoCategory) (M : TwoMonad C) :
    ∀ a : C.Obj, C.comp₁ (M.η (M.T a)) (M.μ a) = C.id₁ (M.T a) :=
  M.leftUnitLaw

/-- The graph of objects and 1-cells of `C`.  It is not an Eilenberg–Moore object. -/
noncomputable def eilenberg_moore_for_twomonad_exists (C : StrictTwoCategory) (M : TwoMonad C) :
    EilenbergMooreTwoCategory C M where
  Obj := C.Obj
  Hom := C.Hom
  hasUniversalProperty := fun x => TwoPathCertificate.refl x

/-- A path from a component of the given data to itself.  The law that the name suggests is
not stated. -/
noncomputable def eilenberg_moore_universal_property (C : StrictTwoCategory) (M : TwoMonad C)
    (E : EilenbergMooreTwoCategory C M) :
    ∀ x : E.Obj, TwoPathCertificate x x :=
  E.hasUniversalProperty

/-- A path from a component of the given data to itself.  The law that the name suggests is
not stated. -/
noncomputable def lax_transformation_whiskering_law (B₁ B₂ : BicategoryData)
    {F G : LaxFunctor B₁ B₂} (η : LaxTransformation₂ B₁ B₂ F G) :
    ∀ a : B₁.Obj, TwoPathCertificate (η.component a) (η.component a) :=
  fun a => TwoPathCertificate.refl (η.component a)

/-- A path from a component of the given data to itself.  The law that the name suggests is
not stated. -/
noncomputable def oplax_transformation_whiskering_law (B₁ B₂ : BicategoryData)
    {F G : LaxFunctor B₁ B₂} (η : OplaxTransformation₂ B₁ B₂ F G) :
    ∀ a : B₁.Obj, TwoPathCertificate (η.component a) (η.component a) :=
  fun a => TwoPathCertificate.refl (η.component a)

/-- A path from a component of the given data to itself.  The law that the name suggests is
not stated. -/
noncomputable def pseudo_transformation_gives_lax_and_oplax (B₁ B₂ : BicategoryData)
    {F G : LaxFunctor B₁ B₂} (η : PseudoTransformation₂ B₁ B₂ F G) :
    ∀ a : B₁.Obj, TwoPathCertificate (η.component a) (η.component a) :=
  fun a => TwoPathCertificate.refl (η.component a)

/-- A path from a component of the given data to itself.  The law that the name suggests is
not stated. -/
noncomputable def icons_form_category (B₁ B₂ : BicategoryData)
    {F G : LaxFunctor B₁ B₂} (I : IconData B₁ B₂ F G) :
    ∀ {a b : B₁.Obj} (f : B₁.Hom a b), TwoPathCertificate (I.iconCell f) (I.iconCell f) :=
  fun f => TwoPathCertificate.refl (I.iconCell f)

/-- A path from a component of the given data to itself.  The law that the name suggests is
not stated. -/
noncomputable def icon_vertical_composition_associative (B₁ B₂ : BicategoryData)
    {F G : LaxFunctor B₁ B₂} (I : IconData B₁ B₂ F G) :
    ∀ {a b : B₁.Obj} (f : B₁.Hom a b), TwoPathCertificate (I.iconCell f) (I.iconCell f) :=
  fun f => TwoPathCertificate.refl (I.iconCell f)

/-- A path from a component of the given data to itself.  The law that the name suggests is
not stated. -/
noncomputable def icon_identity_law (B₁ B₂ : BicategoryData)
    {F G : LaxFunctor B₁ B₂} (I : IconData B₁ B₂ F G) :
    ∀ {a b : B₁.Obj} (f : B₁.Hom a b), TwoPathCertificate (I.iconCell f) (I.iconCell f) :=
  fun f => TwoPathCertificate.refl (I.iconCell f)

/-- A path from a component of the given data to itself.  The law that the name suggests is
not stated. -/
noncomputable def modification_vertical_associative (B₁ B₂ : BicategoryData)
    {F G : LaxFunctor B₁ B₂}
    {α β γ δ : LaxTransformation₂ B₁ B₂ F G}
    (m₁ : ModificationData B₁ B₂ α β)
    (m₂ : ModificationData B₁ B₂ β γ)
    (m₃ : ModificationData B₁ B₂ γ δ) :
    ∀ a : B₁.Obj, TwoPathCertificate (m₁.component a) (m₁.component a) ×
      TwoPathCertificate (m₂.component a) (m₂.component a) ×
      TwoPathCertificate (m₃.component a) (m₃.component a) :=
  fun a =>
    (TwoPathCertificate.refl (m₁.component a),
      TwoPathCertificate.refl (m₂.component a),
      TwoPathCertificate.refl (m₃.component a))

/-- A path from a component of the given data to itself.  The law that the name suggests is
not stated. -/
noncomputable def modification_horizontal_associative (B₁ B₂ : BicategoryData)
    {F G : LaxFunctor B₁ B₂}
    {α β γ δ : LaxTransformation₂ B₁ B₂ F G}
    (m₁ : ModificationData B₁ B₂ α β)
    (m₂ : ModificationData B₁ B₂ β γ)
    (m₃ : ModificationData B₁ B₂ γ δ) :
    ∀ a : B₁.Obj, TwoPathCertificate (m₁.component a) (m₁.component a) ×
      TwoPathCertificate (m₂.component a) (m₂.component a) ×
      TwoPathCertificate (m₃.component a) (m₃.component a) :=
  fun a =>
    (TwoPathCertificate.refl (m₁.component a),
      TwoPathCertificate.refl (m₂.component a),
      TwoPathCertificate.refl (m₃.component a))

/-- Reflexive paths at the components of `m₁`, of `m₂` and of their vertical composites.  No
interchange law is stated; vertical composition of modifications is `Modification.vcomp`, with
the law `Modification.vcomp_assoc`. -/
noncomputable def modification_interchange_law (B₁ B₂ : BicategoryData)
    {F G : LaxFunctor B₁ B₂}
    {α β γ : LaxTransformation₂ B₁ B₂ F G}
    (m₁ : ModificationData B₁ B₂ α β)
    (m₂ : ModificationData B₁ B₂ β γ) :
    ModificationVerticalComp B₁ B₂ m₁ m₂ × ModificationHorizontalComp B₁ B₂ m₁ m₂ :=
  (fun a => TwoPathCertificate.refl (B₂.vcomp (m₁.component a) (m₂.component a)),
   fun a => (TwoPathCertificate.refl (m₁.component a),
     TwoPathCertificate.refl (m₂.component a)))

/-- A path from a component of the given data to itself.  The law that the name suggests is
not stated. -/
noncomputable def twomonad_morphism_preserves_unit (C : StrictTwoCategory)
    {M N : TwoMonad C} (φ : TwoMonadMorphism C M N) :
    ∀ a : C.Obj, TwoPathCertificate (φ.component a) (φ.component a) :=
  φ.coherence

/-- A path from a component of the given data to itself.  The law that the name suggests is
not stated. -/
noncomputable def twomonad_morphism_preserves_multiplication (C : StrictTwoCategory)
    {M N : TwoMonad C} (φ : TwoMonadMorphism C M N) :
    ∀ a : C.Obj, TwoPathCertificate (φ.component a) (φ.component a) :=
  φ.coherence

/-- The function `T` on objects exists.  No comparison 2-functor is constructed. -/
theorem em_comparison_2functor_exists (C : StrictTwoCategory) (M : TwoMonad C) :
    Exists (fun F : C.Obj → C.Obj => F = M.T) :=
  ⟨M.T, rfl⟩

/-! ## Computational-path 2-categorical integration -/

noncomputable def twoCellAsPath {C : StrictTwoCategory} {a b : C.Obj}
    (f g : C.Hom a b) : Type v :=
  Path f g

noncomputable def twoCellVerticalPath {C : StrictTwoCategory} {a b : C.Obj}
    {f g h : C.Hom a b}
    (α : twoCellAsPath f g) (β : twoCellAsPath g h) :
    twoCellAsPath f h :=
  Path.trans α β

noncomputable def twoCellMatesTransposition {C : StrictTwoCategory} {a b : C.Obj}
    {f g : C.Hom a b} (α : twoCellAsPath f g) :
    twoCellAsPath g f :=
  Path.symm α

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem twoCellMatesTransposition_involutive {C : StrictTwoCategory}
    {a b : C.Obj} {f g : C.Hom a b} (α : twoCellAsPath f g) :
    twoCellMatesTransposition (twoCellMatesTransposition α) = α := by
  simpa [twoCellMatesTransposition] using Path.symm_symm α

@[simp] theorem twoCellVerticalPath_assoc {C : StrictTwoCategory}
    {a b : C.Obj} {f g h k : C.Hom a b}
    (α : twoCellAsPath f g) (β : twoCellAsPath g h) (γ : twoCellAsPath h k) :
    twoCellVerticalPath (twoCellVerticalPath α β) γ =
      twoCellVerticalPath α (twoCellVerticalPath β γ) := by
  simp [twoCellVerticalPath]
  rfl

noncomputable def twoCategoryRewrite {C : StrictTwoCategory} {a b : C.Obj}
    {f g : C.Hom a b} (α β : twoCellAsPath f g) : Prop :=
  Path.toEq α = Path.toEq β

noncomputable def twoCategoryRewriteConfluent {C : StrictTwoCategory} {a b : C.Obj}
    {f g : C.Hom a b} : Prop :=
  ∀ α β γ : twoCellAsPath f g,
    twoCategoryRewrite α β → twoCategoryRewrite α γ →
      ∃ δ : twoCellAsPath f g,
        twoCategoryRewrite β δ ∧ twoCategoryRewrite γ δ

theorem twoCategoryCoherence_fromConfluence {C : StrictTwoCategory}
    {a b : C.Obj} {f g : C.Hom a b} :
    twoCategoryRewriteConfluent (C := C) (a := a) (b := b) (f := f) (g := g) := by
  intro α β γ hαβ hαγ
  refine ⟨β, rfl, ?_⟩
  exact Eq.trans hαγ.symm hαβ

end ComputationalPaths
