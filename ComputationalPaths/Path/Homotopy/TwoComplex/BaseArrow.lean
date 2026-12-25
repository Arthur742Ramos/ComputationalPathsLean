/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.TwoComplex.PushPoint

/-!
# The arrow of a base path

A base path `p` from `v` to `w` is an arrow from the vertex `v` over itself to the vertex `w` over
itself, moved along `p` (`Under.ofBase`).

* `Under.ofBase_refl`, `Under.ofBase_trans`, `Under.ofBase_der`: the arrows of `refl`, of a
  composite, and of two base paths with a derivation between them.
* `Under.ofBase_eq_iff`: if a 2-cell connects the arrows of `p` and `q`, then it is the 2-cell of a
  derivation.
-/

namespace ComputationalPaths.TwoComplex

open TypedPath CategoryTheory Bicategory

universe u w₂ w₁ w

namespace Under

variable {B : Type w} [Bicategory.{w₂, w₁} B] [Inverses B] {X : TwoComplex.{u}}
  {F : Reading₂ X B} {v w z : X.graph.Vertex}

/-- The vertex `v` over itself. -/
def self (F : Reading₂ X B) (v : X.graph.Vertex) : Under F (F.obj v) := ⟨v, 𝟙 _⟩

/-- The arrow of a base path. -/
noncomputable def ofBase (F : Reading₂ X B) (p : BasePath X.graph v w) :
    self F v ⟶ (push (F.path p)).obj (self F w) :=
  cls p ((λ_ _).hom ≫ (ρ_ _).inv)

theorem ofBase_refl : ofBase F (.refl v) = ofCell (λ_ (𝟙 (F.obj v))).inv := by
  refine congrArg (cls (x := self F v) (y := (push (𝟙 _)).obj (self F v)) _) ?_
  change (λ_ (𝟙 (F.obj v))).hom ≫ (ρ_ (𝟙 (F.obj v))).inv = (ρ_ _).hom ≫ (λ_ _).inv
  bicategory

theorem ofBase_trans (p : BasePath X.graph v w) (q : BasePath X.graph w z) :
    ofBase F (p.trans q) =
      CategoryStruct.comp (Z := (push (F.path (p.trans q))).obj (self F z)) (ofBase F p)
        (CategoryStruct.comp (Z := (push (F.path (p.trans q))).obj (self F z))
          ((push (F.path p)).map (ofBase F q)) (ofCell (α_ (F.path p) (F.path q) (𝟙 _)).inv)) := by
  refine Eq.trans ?_ (Category.assoc (Z := (push (F.path (p.trans q))).obj (self F z)) _ _ _)
  refine Eq.trans ?_ (comp_ofCell (F := F) (x := self F v) (p.trans q) _ _).symm
  refine congrArg (cls (x := self F v) (y := (push (F.path (p.trans q))).obj (self F z)) _) ?_
  change (λ_ (F.path p ≫ F.path q)).hom ≫ (ρ_ (F.path p ≫ F.path q)).inv =
    ((α_ (𝟙 _) (F.path p) (F.path q)).inv ≫ ((λ_ _).hom ≫ (ρ_ _).inv) ▷ F.path q ≫
      (α_ (F.path p) (𝟙 _) (F.path q)).hom ≫ F.path p ◁ ((λ_ _).hom ≫ (ρ_ _).inv)) ≫
        (α_ (F.path p) (F.path q) (𝟙 _)).inv
  bicategory

/-- **A 2-cell connects the arrows of two base paths exactly if it is that of a derivation.** -/
theorem ofBase_eq_iff {p q : BasePath X.graph v w} (t : F.path p ⟶ F.path q) :
    CategoryStruct.comp (Z := (push (F.path q)).obj (self F w)) (ofBase F p) (ofCell (t ▷ 𝟙 _)) =
      ofBase F q ↔ ∃ d : Deriv X p q, F.der d = t := by
  refine (Eq.congr_left (comp_ofCell (F := F) (x := self F v) p _ (t ▷ 𝟙 _))).trans
    (cls_eq.trans (exists_congr fun d => ?_))
  change 𝟙 _ ◁ F.der d ≫ (λ_ _).hom ≫ (ρ_ _).inv = ((λ_ _).hom ≫ (ρ_ _).inv) ≫ t ▷ 𝟙 _ ↔ _
  rw [leftUnitor_naturality_assoc, Category.assoc, ← rightUnitor_inv_naturality]
  exact (cancel_epi _).trans (cancel_mono _)

theorem ofBase_der {p q : BasePath X.graph v w} (d : Deriv X p q) :
    CategoryStruct.comp (Z := (push (F.path q)).obj (self F w)) (ofBase F p)
      (ofCell (F.der d ▷ 𝟙 _)) = ofBase F q := (ofBase_eq_iff _).2 ⟨d, rfl⟩

end Under

end ComputationalPaths.TwoComplex
