/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.TwoComplex.Coherence
import Mathlib.CategoryTheory.Functor.Basic

/-!
# Vertices over a point

A 2-complex is read in a bicategory whose arrows have inverses.  For an object `a`, a *vertex over
`a`* is a vertex `v` with an arrow `γ` from `a` to the object of `v`.  An arrow between two of these
is a base path `r` with a 2-cell from `γ ≫ r` to the other arrow.  Two of them count as equal if a
derivation accounts for the difference.

* `Under F a`: the vertices over `a`.  They form a category in which every arrow is
  invertible.
* `Under.push p`: an arrow `p` from `a` to `b` sends the vertices over `b` to those over `a`.
* `Under.ofCell t`: a 2-cell `t` between two arrows to the object of `v` as an arrow.
* `Under.exists_deriv`: two base paths with a 2-cell between them have the same arrow only if the
  2-cell comes from a derivation.  This is the reason for these definitions.
-/

namespace ComputationalPaths.TwoComplex

open TypedPath CategoryTheory Bicategory

universe u w₂ w₁ w

variable {B : Type w} [Bicategory.{w₂, w₁} B] [Inverses B] {X : TwoComplex.{u}}

/-- A reading of a 2-complex in a bicategory: its graph, and a 2-cell for every cell. -/
structure Reading₂ (X : TwoComplex.{u}) (B : Type w) [Bicategory.{w₂, w₁} B] [Inverses B] extends
    Reading X.graph B where
  /-- The 2-cell of a cell. -/
  cell : ∀ ⦃v w : X.graph.Vertex⦄ (c : X.Cell v w), toReading.path (X.left c) ⟶
    toReading.path (X.right c)

namespace Reading₂

variable (F : Reading₂ X B) {v w : X.graph.Vertex}

/-- The 2-cell of a derivation. -/
noncomputable def der {p q : BasePath X.graph v w} (d : Deriv X p q) : F.path p ⟶ F.path q :=
  F.deriv F.cell d

/-- The object of a vertex, the arrow of a base path and the 2-cell of a derivation. -/
theorem der_eq {p q : BasePath X.graph v w} {d e : Deriv X p q} (h : DerivEq d e) :
    F.der d = F.der e := F.deriv_eq F.cell h

/-- A use of the groupoid laws has its 2-cell. -/
theorem der_law {p q : BasePath X.graph v w} (l : Law p q) : F.der (.law l.baseEq) = F.law l :=
  F.deriv_law F.cell _ l

end Reading₂

/-- A vertex over the object `a`: a vertex with an arrow to it. -/
structure Under (F : Reading₂ X B) (a : B) where
  /-- The vertex. -/
  vertex : X.graph.Vertex
  /-- The arrow. -/
  arrow : a ⟶ F.obj vertex

namespace Under

variable {F : Reading₂ X B} {a b c : B} {x y z t : Under F a}

/-- The representatives of arrows between two vertices over `a`. -/
structure Pre (x y : Under F a) where
  /-- The base path. -/
  path : BasePath X.graph x.vertex y.vertex
  /-- The 2-cell. -/
  cell : x.arrow ≫ F.path path ⟶ y.arrow

/-- A derivation accounts for the difference. -/
def Pre.Rel (f g : Pre x y) : Prop :=
  ∃ d : Deriv X f.path g.path, x.arrow ◁ F.der d ≫ g.cell = f.cell

theorem Pre.rel_equivalence : Equivalence (Pre.Rel (x := x) (y := y)) where
  refl f := ⟨.law (.rfl _), by
    rw [F.der_law (.rfl f.path)]; simp [Reading.law]⟩
  symm := fun ⟨d, h⟩ => ⟨d.symm, by
    rw [← h, show F.der d.symm = CategoryTheory.inv (F.der d) from rfl]
    rw [← whiskerLeft_comp_assoc, IsIso.inv_hom_id]; simp⟩
  trans := fun ⟨d, h⟩ ⟨e, k⟩ => ⟨d.trans e, by
    rw [← h, ← k, show F.der (d.trans e) = F.der d ≫ F.der e from rfl]; simp⟩

/-- The arrows between two vertices over `a`. -/
def Hom (x y : Under F a) := Quotient (α := Pre x y) ⟨_, Pre.rel_equivalence⟩

/-- The class of a base path and a 2-cell. -/
def cls (r : BasePath X.graph x.vertex y.vertex) (φ : x.arrow ≫ F.path r ⟶ y.arrow) : Hom x y :=
  Quotient.mk _ ⟨r, φ⟩

theorem cls_eq {r s : BasePath X.graph x.vertex y.vertex} {φ : x.arrow ≫ F.path r ⟶ y.arrow}
    {ψ : x.arrow ≫ F.path s ⟶ y.arrow} : (cls r φ : Hom x y) = cls s ψ ↔
      ∃ d : Deriv X r s, x.arrow ◁ F.der d ≫ ψ = φ :=
  ⟨fun h => Quotient.exact (s := ⟨_, Pre.rel_equivalence⟩) h,
    fun h => Quotient.sound (s := ⟨_, Pre.rel_equivalence⟩) h⟩

theorem ind {P : Hom x y → Prop} (h : ∀ r φ, P (cls r φ)) (f : Hom x y) : P f :=
  Quotient.ind (fun f => h f.1 f.2) f

/-- Uses of the groupoid laws do not matter. -/
theorem cls_law {r s : BasePath X.graph x.vertex y.vertex} {φ : x.arrow ≫ F.path r ⟶ y.arrow}
    {ψ : x.arrow ≫ F.path s ⟶ y.arrow} (l : Law r s) (h : x.arrow ◁ F.law l ≫ ψ = φ) :
    (cls r φ : Hom x y) = cls s ψ :=
  cls_eq.2 ⟨.law l.baseEq, by
    rw [F.der_law l]; exact h⟩

/-- Composition. -/
def comp : Hom x y → Hom y z → Hom x z :=
  Quotient.map₂ (fun f g => ⟨f.path.trans g.path,
      (α_ x.arrow (F.path f.path) (F.path g.path)).inv ≫ f.cell ▷ F.path g.path ≫ g.cell⟩) (by
    rintro f f' ⟨d, h⟩ g g' ⟨e, k⟩
    refine ⟨d.hcomp e, ?_⟩
    change x.arrow ◁ (F.der d ▷ F.path g.path ≫ F.path f'.path ◁ F.der e) ≫ _ = _
    dsimp only
    rw [← h, ← k, comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc]
    bicategory)

noncomputable instance : Category (Under F a) where
  Hom := Hom
  id x := cls (.refl _) (ρ_ x.arrow).hom
  comp := comp
  id_comp {x y} f := by
    induction f using ind with
    | _ r φ => exact cls_law (.refl_trans r) (show _ ◁ (λ_ _).hom ≫ φ = _ by bicategory)
  comp_id {x y} f := by
    induction f using ind with
    | _ r φ => exact cls_law (.trans_refl r) (show _ ◁ (ρ_ _).hom ≫ φ = _ by bicategory)
  assoc {x y z t} f g h := by
    induction f using ind with | _ r φ =>
    induction g using ind with | _ s ψ =>
    induction h using ind with | _ k χ =>
      exact cls_law (.assoc r s k) (show _ ◁ (α_ _ _ _).hom ≫ _ = _ by bicategory)

theorem cls_comp_cls (r : BasePath X.graph x.vertex y.vertex) (φ : x.arrow ≫ F.path r ⟶ y.arrow)
    (s : BasePath X.graph y.vertex z.vertex) (ψ : y.arrow ≫ F.path s ⟶ z.arrow) :
    CategoryStruct.comp (X := x) (Y := y) (Z := z) (cls r φ) (cls s ψ) =
      cls (r.trans s) ((α_ _ _ _).inv ≫ φ ▷ F.path s ≫ ψ) := rfl

/-- The inverse of an arrow, on representatives. -/
noncomputable def invCell (r : BasePath X.graph x.vertex y.vertex)
    (φ : x.arrow ≫ F.path r ⟶ y.arrow) :
    y.arrow ≫ F.path r.symm ⟶ x.arrow :=
  CategoryTheory.inv φ ▷ F.path r.symm ≫ (α_ _ _ _).hom ≫
    x.arrow ◁ Inverses.unit (F.path r) ≫ (ρ_ _).hom

theorem cls_invCell (r : BasePath X.graph x.vertex y.vertex)
    (φ : x.arrow ≫ F.path r ⟶ y.arrow) :
    CategoryStruct.comp (X := x) (Y := y) (Z := x) (cls r φ) (cls r.symm (invCell r φ)) = 𝟙 x := by
  refine cls_law (.trans_symm r) ?_
  change x.arrow ◁ Inverses.unit (F.path r) ≫ (ρ_ _).hom =
    (α_ x.arrow (F.path r) (Inverses.inv (F.path r))).inv ≫
      φ ▷ _ ≫ CategoryTheory.inv φ ▷ _ ≫ (α_ _ _ _).hom ≫ _ ≫ _
  rw [← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id_assoc]
  rfl

/-- Every arrow is invertible. -/
theorem isIso (f : x ⟶ y) : IsIso f := by
  have right : ∀ {x y : Under F a} (f : x ⟶ y), ∃ g : y ⟶ x, f ≫ g = 𝟙 x := by
    intro x y f
    induction f using ind with | _ r φ => exact ⟨_, cls_invCell r φ⟩
  obtain ⟨g, hg⟩ := right f
  obtain ⟨h, hh⟩ := right g
  have : h = f := by rw [← Category.id_comp h, ← hg, Category.assoc, hh, Category.comp_id]
  exact ⟨g, hg, this ▸ hh⟩

attribute [instance] isIso

theorem inv_cls (r : BasePath X.graph x.vertex y.vertex) (φ : x.arrow ≫ F.path r ⟶ y.arrow) :
    CategoryTheory.inv (X := x) (Y := y) (cls r φ) = cls r.symm (invCell r φ) :=
  IsIso.inv_eq_of_hom_inv_id (cls_invCell r φ)

/-! ## Moving along an arrow -/

/-- The arrow `p` from `a` to `b` sends the vertices over `b` to vertices over `a`. -/
noncomputable def push (p : a ⟶ b) : Under F b ⥤ Under F a where
  obj x := ⟨x.vertex, p ≫ x.arrow⟩
  map {x y} := Quotient.map (fun f => ⟨f.path, (α_ _ _ _).hom ≫ p ◁ f.cell⟩) fun f g ⟨d, h⟩ =>
    ⟨d, by dsimp only; rw [← h]; bicategory⟩
  map_id x := congrArg (cls (.refl _)) (show _ ≫ p ◁ (ρ_ _).hom = _ by bicategory)
  map_comp {x y z} f g := by
    induction f using ind with | _ r φ =>
    induction g using ind with | _ s ψ =>
      refine congrArg (cls (x := ⟨x.vertex, p ≫ x.arrow⟩) (y := ⟨z.vertex, p ≫ z.arrow⟩)
        (r.trans s)) ?_
      change (α_ p x.arrow (F.path r ≫ F.path s)).hom ≫ p ◁ ((α_ _ _ _).inv ≫ φ ▷ _ ≫ ψ) =
        (α_ _ _ _).inv ≫ ((α_ _ _ _).hom ≫ p ◁ φ) ▷ _ ≫ (α_ _ _ _).hom ≫ p ◁ ψ
      bicategory

theorem push_cls (p : a ⟶ b) {x y : Under F b} (r : BasePath X.graph x.vertex y.vertex)
    (φ : x.arrow ≫ F.path r ⟶ y.arrow) : (push p).map (X := x) (Y := y) (cls r φ) =
      cls (x := (push p).obj x) (y := (push p).obj y) r ((α_ _ _ _).hom ≫ p ◁ φ) := rfl

/-! ## 2-cells as arrows -/

/-- A 2-cell between two arrows to a vertex, as an arrow. -/
def ofCell {v : X.graph.Vertex} {γ δ : a ⟶ F.obj v} (t : γ ⟶ δ) : (⟨v, γ⟩ : Under F a) ⟶ ⟨v, δ⟩ :=
  cls (.refl v) ((ρ_ γ).hom ≫ t)

theorem ofCell_id {v : X.graph.Vertex} (γ : a ⟶ F.obj v) : ofCell (F := F) (𝟙 γ) = 𝟙 _ :=
  congrArg (cls _) (Category.comp_id _)

theorem ofCell_comp {v : X.graph.Vertex} {γ δ ε : a ⟶ F.obj v} (s : γ ⟶ δ) (t : δ ⟶ ε) :
    ofCell (F := F) (s ≫ t) = ofCell s ≫ ofCell t := by
  refine (cls_law (F := F) (x := ⟨v, γ⟩) (y := ⟨v, ε⟩) (.trans_refl (.refl v)) ?_).symm
  change γ ◁ (ρ_ (𝟙 (F.obj v))).hom ≫ _ = _
  bicategory

/-- **Two base paths over the same vertices with a 2-cell between them have the same arrow
exactly if the 2-cell is that of a derivation.** -/
theorem exists_deriv {v w : X.graph.Vertex} {p q : BasePath X.graph v w}
    (t : F.path p ⟶ F.path q) :
    (cls (F := F) (x := ⟨v, 𝟙 _⟩) (y := ⟨w, F.path q⟩) p ((λ_ _).hom ≫ t) = cls q (λ_ _).hom) ↔
      ∃ d : Deriv X p q, F.der d = t := by
  refine cls_eq.trans (exists_congr fun d => ?_)
  change 𝟙 _ ◁ F.der d ≫ (λ_ _).hom = (λ_ _).hom ≫ t ↔ _
  rw [leftUnitor_naturality]
  exact cancel_epi _

end Under

end ComputationalPaths.TwoComplex
