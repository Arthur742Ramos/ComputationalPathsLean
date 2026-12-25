/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.TwoComplex.OverPoint
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Moving the vertices over a point

An arrow `p` from `a` to `b` sends the vertices over `b` to those over `a` (`Under.push`).

* `Under.ofCell_unit`, `Under.ofCell_assoc`, `Under.ofCell_right`: up to 2-cells, this is a functor
  of `p`, and these 2-cells are natural.
* `Under.push_full`, `Under.push_faithful`: nothing is lost, because `p` has an inverse.
-/

namespace ComputationalPaths.TwoComplex

open TypedPath CategoryTheory Bicategory

universe u w₂ w₁ w

variable {B : Type w} [Bicategory.{w₂, w₁} B] [Inverses B]

/-! ## Cancelling an arrow with an inverse -/

namespace Inverses

variable {a b c : B} {f g : b ⟶ c}

/-- A 2-cell after an arrow `p` gives a 2-cell without `p`. -/
noncomputable def cancelLeft (p : a ⟶ b) (θ : p ≫ f ⟶ p ≫ g) : f ⟶ g :=
  (λ_ f).inv ≫ CategoryTheory.inv (counit p) ▷ f ≫ (α_ _ _ _).hom ≫ inv p ◁ θ ≫ (α_ _ _ _).inv ≫
    counit p ▷ g ≫ (λ_ g).hom

theorem cancelLeft_whisker (p : a ⟶ b) (σ : f ⟶ g) : cancelLeft p (p ◁ σ) = σ := by
  have h : (α_ (inv p) p f).hom ≫ inv p ◁ p ◁ σ ≫ (α_ _ _ _).inv = (inv p ≫ p) ◁ σ := by
    bicategory
  have h' : CategoryTheory.inv (counit p) ▷ f ≫ (inv p ≫ p) ◁ σ ≫ counit p ▷ g = 𝟙 b ◁ σ := by
    rw [whisker_exchange, ← comp_whiskerRight_assoc, IsIso.inv_hom_id]; simp
  rw [cancelLeft]
  calc _ = (λ_ f).inv ≫ (CategoryTheory.inv (counit p) ▷ f ≫ ((α_ (inv p) p f).hom ≫
        inv p ◁ p ◁ σ ≫ (α_ _ _ _).inv) ≫ counit p ▷ g) ≫ (λ_ g).hom := by
        simp only [Category.assoc]
    _ = _ := by rw [h, h']; simp

theorem whisker_injective (p : a ⟶ b) : Function.Injective fun σ : f ⟶ g => p ◁ σ :=
  Function.LeftInverse.injective (cancelLeft_whisker p)

/-- **Every 2-cell after an arrow with an inverse comes from one without it.** -/
theorem whisker_cancelLeft (p : a ⟶ b) (θ : p ≫ f ⟶ p ≫ g) : p ◁ cancelLeft p θ = θ := by
  have inj : Function.Injective (cancelLeft (f := f) (g := g) p) := fun θ θ' h => by
    refine whisker_injective (inv p) ?_
    simp only [cancelLeft] at h
    simpa [cancel_epi, cancel_mono, ← Category.assoc] using h
  exact inj (cancelLeft_whisker p _)

end Inverses

namespace Under

variable {X : TwoComplex.{u}} {F : Reading₂ X B} {a b c : B} {x y : Under F a}

/-! ## 2-cells are natural -/

theorem comp_ofCell {v : X.graph.Vertex} {γ δ : a ⟶ F.obj v}
    (r : BasePath X.graph x.vertex v) (φ : x.arrow ≫ F.path r ⟶ γ) (t : γ ⟶ δ) :
    CategoryStruct.comp (X := x) (Y := ⟨v, γ⟩) (Z := ⟨v, δ⟩) (cls r φ) (ofCell t) =
      cls r (φ ≫ t) := by
  refine cls_law (F := F) (x := x) (y := ⟨v, δ⟩) (.trans_refl r) ?_
  change _ ◁ (ρ_ _).hom ≫ _ = _
  bicategory

theorem ofCell_comp_cls {v : X.graph.Vertex} {γ δ : a ⟶ F.obj v} (t : γ ⟶ δ)
    (r : BasePath X.graph v y.vertex) (φ : δ ≫ F.path r ⟶ y.arrow) :
    CategoryStruct.comp (X := ⟨v, γ⟩) (Y := ⟨v, δ⟩) (Z := y) (ofCell t) (cls r φ) =
      cls r (t ▷ F.path r ≫ φ) := by
  refine cls_law (F := F) (x := ⟨v, γ⟩) (y := y) (.refl_trans r) ?_
  change _ ◁ (λ_ _).hom ≫ _ = _
  bicategory

/-- The trivial arrow moves nothing. -/
theorem ofCell_unit (f : x ⟶ y) : f ≫ ofCell (λ_ y.arrow).inv =
    CategoryStruct.comp (Y := (push (𝟙 a)).obj x) (ofCell (λ_ x.arrow).inv)
      ((push (𝟙 a)).map f) := by
  induction f using ind with | _ r φ =>
    refine (comp_ofCell r φ _).trans (Eq.trans
      (congrArg (cls (x := x) (y := (push (𝟙 a)).obj y) r) ?_)
      (ofCell_comp_cls (y := (push (𝟙 a)).obj y) _ r _).symm)
    change _ = (λ_ x.arrow).inv ▷ F.path r ≫ (α_ _ _ _).hom ≫ 𝟙 a ◁ φ
    bicategory

/-- Two arrows after each other move like their composite. -/
theorem ofCell_assoc (p : a ⟶ b) (q : b ⟶ c) {x y : Under F c} (f : x ⟶ y) :
    CategoryStruct.comp (Z := (push (p ≫ q)).obj y) ((push p).map ((push q).map f))
        (ofCell (α_ p q y.arrow).inv) =
      CategoryStruct.comp (Y := (push (p ≫ q)).obj x) (ofCell (α_ p q x.arrow).inv)
        ((push (p ≫ q)).map f) := by
  induction f using ind with | _ r φ =>
    refine (comp_ofCell (x := (push p).obj ((push q).obj x)) r _ _).trans
      (Eq.trans (congrArg (cls (x := (push p).obj ((push q).obj x)) (y := (push (p ≫ q)).obj y) r)
        ?_) (ofCell_comp_cls (y := (push (p ≫ q)).obj y) _ r _).symm)
    change ((α_ p (q ≫ x.arrow) (F.path r)).hom ≫ p ◁ ((α_ q x.arrow (F.path r)).hom ≫ q ◁ φ)) ≫ _ =
      (α_ p q x.arrow).inv ▷ F.path r ≫ (α_ (p ≫ q) x.arrow (F.path r)).hom ≫ (p ≫ q) ◁ φ
    bicategory

/-- Arrows with a 2-cell between them move in the same way. -/
theorem ofCell_right {q q' : a ⟶ b} (t : q ⟶ q') {x y : Under F b} (f : x ⟶ y) :
    CategoryStruct.comp (Z := (push q').obj y) ((push q).map f) (ofCell (t ▷ y.arrow)) =
      CategoryStruct.comp (Y := (push q').obj x) (ofCell (t ▷ x.arrow)) ((push q').map f) := by
  induction f using ind with | _ r φ =>
    refine (comp_ofCell (x := (push q).obj x) r _ _).trans
      (Eq.trans (congrArg (cls (x := (push q).obj x) (y := (push q').obj y) r) ?_)
        (ofCell_comp_cls (y := (push q').obj y) _ r _).symm)
    change ((α_ q x.arrow (F.path r)).hom ≫ q ◁ φ) ≫ _ =
      (t ▷ x.arrow) ▷ F.path r ≫ (α_ q' x.arrow (F.path r)).hom ≫ q' ◁ φ
    rw [Category.assoc, whisker_exchange]
    bicategory

theorem push_ofCell (p : a ⟶ b) {v : X.graph.Vertex} {γ δ : b ⟶ F.obj v} (t : γ ⟶ δ) :
    (push p).map (ofCell (F := F) t) = ofCell (p ◁ t) := by
  refine congrArg (cls (x := (push p).obj ⟨v, γ⟩) (y := (push p).obj ⟨v, δ⟩) _) ?_
  change _ ≫ p ◁ ((ρ_ γ).hom ≫ t) = _
  bicategory

/-! ## Nothing is lost -/

theorem push_faithful (p : a ⟶ b) : (push (F := F) p).Faithful where
  map_injective {x y f g} e := by
    induction f using ind with | _ r φ =>
    induction g using ind with | _ s ψ =>
    obtain ⟨d, h⟩ := cls_eq.1 e
    refine cls_eq.2 ⟨d, Inverses.whisker_injective p ?_⟩
    change (p ≫ x.arrow) ◁ F.der d ≫ (α_ _ _ _).hom ≫ p ◁ ψ = (α_ _ _ _).hom ≫ p ◁ φ at h
    rw [← cancel_epi (α_ p x.arrow (F.path r)).hom, ← h]
    bicategory

theorem push_full (p : a ⟶ b) : (push (F := F) p).Full where
  map_surjective {x y} f := by
    induction f using ind with | _ r φ =>
    let θ : p ≫ x.arrow ≫ F.path r ⟶ p ≫ y.arrow := (α_ _ _ _).inv ≫ φ
    refine ⟨cls r (Inverses.cancelLeft p θ),
      congrArg (cls (x := (push p).obj x) (y := (push p).obj y) r) ?_⟩
    change (α_ _ _ _).hom ≫ p ◁ Inverses.cancelLeft p θ = φ
    exact (congrArg ((α_ p x.arrow (F.path r)).hom ≫ ·) (Inverses.whisker_cancelLeft p θ)).trans
      (Iso.hom_inv_id_assoc _ _)

end Under

end ComputationalPaths.TwoComplex
