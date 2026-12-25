/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.TwoComplex.Derivation
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Derivations in a bicategory with inverses

A derivation over a 2-complex can be read in any bicategory whose arrows have inverses up to
2-cells.  Base paths become composites of arrows, and uses of the groupoid laws become
associators, unitors and the 2-cells of the inverses.

* `Inverses B`: a choice of inverses for the arrows and 2-cells of a bicategory `B`.
* `Law p q`: a use of the groupoid laws that says which laws are used.  `Deriv.law` only
  records that there is one.
* `Reading.law_unique`: **coherence for the groupoid laws**.  All uses of the laws between two
  base paths have the same 2-cell.
* `Reading.deriv_eq`: **equal derivations have equal 2-cells.**

The proof of coherence: choose a base path `rep x` in each class `x` of base paths from a fixed
vertex.  Every base path `p` acts on these, by a 2-cell from `rep x ≫ p` to `rep (x ⬝ p)`, and all
groupoid laws respect the action.  So composing a law with `rep x` gives a 2-cell that does not
depend on the law, and `rep x` can be cancelled.
-/

namespace ComputationalPaths.TwoComplex

open TypedPath CategoryTheory Bicategory

universe u w₂ w₁ w

/-! ## Uses of the groupoid laws -/

/-- A use of the groupoid laws of base paths, with the laws that it uses. -/
inductive Law {G : Graph.{u}} :
    {v w : G.Vertex} → BasePath G v w → BasePath G v w → Type u
  | rfl {v w} (p : BasePath G v w) : Law p p
  | sym {v w} {p q : BasePath G v w} (s : Law p q) : Law q p
  | tr {v w} {p q r : BasePath G v w} (s : Law p q) (t : Law q r) : Law p r
  | symm_congr {v w} {p q : BasePath G v w} (s : Law p q) : Law p.symm q.symm
  | trans_congr {v w x} {p p' : BasePath G v w} {q q' : BasePath G w x} (s : Law p p')
      (t : Law q q') : Law (p.trans q) (p'.trans q')
  | assoc {v w x y} (p : BasePath G v w) (q : BasePath G w x) (r : BasePath G x y) :
      Law ((p.trans q).trans r) (p.trans (q.trans r))
  | refl_trans {v w} (p : BasePath G v w) : Law ((BasePath.refl v).trans p) p
  | trans_refl {v w} (p : BasePath G v w) : Law (p.trans (.refl w)) p
  | trans_symm {v w} (p : BasePath G v w) : Law (p.trans p.symm) (.refl v)
  | symm_trans {v w} (p : BasePath G v w) : Law (p.symm.trans p) (.refl w)

namespace Law

variable {G : Graph.{u}} {a b c : G.Vertex}

theorem baseEq {p q : BasePath G a b} (s : Law p q) : BaseEq p q := by
  induction s with
  | rfl p => exact .rfl p
  | sym _ ih => exact ih.sym
  | tr _ _ ih ih' => exact ih.tr ih'
  | symm_congr _ ih => exact .symm_congr ih
  | trans_congr _ _ ih ih' => exact .trans_congr ih ih'
  | assoc p q r => exact .assoc p q r
  | refl_trans p => exact .refl_trans p
  | trans_refl p => exact .trans_refl p
  | trans_symm p => exact .trans_symm p
  | symm_trans p => exact .symm_trans p

theorem nonempty_iff {p q : BasePath G a b} : Nonempty (Law p q) ↔ BaseEq p q := by
  refine ⟨fun ⟨s⟩ => s.baseEq, fun h => ?_⟩
  induction h with
  | rfl p => exact ⟨.rfl p⟩
  | sym _ ih => exact ih.map .sym
  | tr _ _ ih ih' => exact ih.elim fun s => ih'.map s.tr
  | symm_congr _ ih => exact ih.map .symm_congr
  | trans_congr _ _ ih ih' => exact ih.elim fun s => ih'.map s.trans_congr
  | assoc p q r => exact ⟨.assoc p q r⟩
  | refl_trans p => exact ⟨.refl_trans p⟩
  | trans_refl p => exact ⟨.trans_refl p⟩
  | trans_symm p => exact ⟨.trans_symm p⟩
  | symm_trans p => exact ⟨.symm_trans p⟩

/-- Some use of the laws, for base paths that the laws identify. -/
noncomputable def ofBaseEq {p q : BasePath G a b} (h : BaseEq p q) : Law p q :=
  (nonempty_iff.2 h).some

end Law

/-! ## Bicategories with inverses -/

/-- Inverses in a bicategory: every arrow has an inverse up to 2-cells, and every 2-cell has an
inverse. -/
class Inverses (B : Type w) [Bicategory.{w₂, w₁} B] where
  /-- The inverse of an arrow. -/
  inv : {a b : B} → (a ⟶ b) → (b ⟶ a)
  /-- The inverse of an arrow respects 2-cells. -/
  inv₂ : {a b : B} → {f g : a ⟶ b} → (f ⟶ g) → (inv f ⟶ inv g)
  /-- An arrow followed by its inverse. -/
  unit : {a b : B} → (f : a ⟶ b) → (f ≫ inv f ⟶ 𝟙 a)
  /-- An inverse followed by its arrow. -/
  counit : {a b : B} → (f : a ⟶ b) → (inv f ≫ f ⟶ 𝟙 b)
  /-- All 2-cells are invertible. -/
  isIso : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), IsIso η
  unit_nat : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), η ▷ inv f ≫ g ◁ inv₂ η ≫ unit g = unit f
  counit_nat : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
    inv₂ η ▷ f ≫ inv g ◁ η ≫ counit g = counit f
  triangle : ∀ {a b : B} (f : a ⟶ b),
    unit f ▷ f ≫ (λ_ f).hom = (α_ f (inv f) f).hom ≫ f ◁ counit f ≫ (ρ_ f).hom

attribute [instance] Inverses.isIso

variable {B : Type w} [Bicategory.{w₂, w₁} B] [Inverses B]

/-- A reading of a graph in a bicategory: its vertices as objects, its edges as arrows. -/
structure Reading (G : Graph.{u}) (B : Type w) [Bicategory.{w₂, w₁} B] where
  /-- The object of a vertex. -/
  obj : G.Vertex → B
  /-- The arrow of an edge. -/
  edge : {v w : G.Vertex} → G.Edge v w → (obj v ⟶ obj w)

namespace Reading

variable {G : Graph.{u}} (F : Reading G B) {a b c d : G.Vertex}

/-- The arrow of a base path. -/
def path : {a b : G.Vertex} → BasePath G a b → (F.obj a ⟶ F.obj b)
  | _, _, .edge e => F.edge e
  | _, _, .refl a => 𝟙 (F.obj a)
  | _, _, .symm p => Inverses.inv (path p)
  | _, _, .trans p q => path p ≫ path q

/-- The 2-cell of a use of the groupoid laws. -/
noncomputable def law : {a b : G.Vertex} → {p q : BasePath G a b} → Law p q →
    (F.path p ⟶ F.path q)
  | _, _, _, _, .rfl _ => 𝟙 _
  | _, _, _, _, .sym s => CategoryTheory.inv (law s)
  | _, _, _, _, .tr s t => law s ≫ law t
  | _, _, _, _, .symm_congr s => Inverses.inv₂ (law s)
  | _, _, _, _, @Law.trans_congr _ _ _ _ _ p' q _ s t => law s ▷ F.path q ≫ F.path p' ◁ law t
  | _, _, _, _, .assoc p q r => (α_ (F.path p) (F.path q) (F.path r)).hom
  | _, _, _, _, .refl_trans p => (λ_ (F.path p)).hom
  | _, _, _, _, .trans_refl p => (ρ_ (F.path p)).hom
  | _, _, _, _, .trans_symm p => Inverses.unit (F.path p)
  | _, _, _, _, .symm_trans p => Inverses.counit (F.path p)

/-! ### Coherence -/

section Coherence

/-- Base paths up to the groupoid laws. -/
private abbrev Class (a b : G.Vertex) : Type u :=
  Quotient (α := BasePath G a b) ⟨BaseEq, .rfl, .sym, .tr⟩

private def Class.mk (p : BasePath G a b) : Class a b := Quotient.mk _ p

private theorem Class.mk_eq {p q : BasePath G a b} : Class.mk p = Class.mk q ↔ BaseEq p q :=
  ⟨fun h => Quotient.exact (s := ⟨BaseEq, .rfl, .sym, .tr⟩) h,
    fun h => Quotient.sound (s := ⟨BaseEq, .rfl, .sym, .tr⟩) h⟩

private noncomputable def Class.rep (x : Class a b) : BasePath G a b := Quotient.out x

private theorem Class.mk_rep (x : Class a b) : Class.mk x.rep = x := Quotient.out_eq _

/-- The class of `x ⬝ p`. -/
private noncomputable def Class.next (x : Class a b) (p : BasePath G b c) : Class a c :=
  .mk (x.rep.trans p)

private theorem Class.rep_next (x : Class a b) (p : BasePath G b c) :
    BaseEq (x.next p).rep (x.rep.trans p) := mk_eq.1 (mk_rep _)

private theorem Class.next_congr (x : Class a b) {p q : BasePath G b c} (h : BaseEq p q) :
    x.next p = x.next q := mk_eq.2 (.trans_congr (.rfl _) h)

private theorem Class.next_refl (x : Class a b) : x.next (.refl b) = x :=
  (mk_eq.2 (.trans_refl _)).trans x.mk_rep

private theorem Class.next_trans (x : Class a b) (p : BasePath G b c) (q : BasePath G c d) :
    x.next (p.trans q) = (x.next p).next q :=
  mk_eq.2 ((BaseEq.assoc _ _ _).sym.tr (.trans_congr (x.rep_next p).sym (.rfl q)))

private theorem Class.next_symm (x : Class a b) (p : BasePath G c b) :
    (x.next p.symm).next p = x :=
  (next_trans _ _ _).symm.trans ((x.next_congr (.symm_trans p)).trans x.next_refl)

private theorem Class.next_symm' (x : Class a b) (p : BasePath G b c) :
    (x.next p).next p.symm = x :=
  (next_trans _ _ _).symm.trans ((x.next_congr (.trans_symm p)).trans x.next_refl)

/-- The action of an inverse, from the action `c` of the path. -/
private noncomputable def back {a b c : B} {x : a ⟶ c} {y : a ⟶ b} {f : b ⟶ c} (η : y ≫ f ⟶ x) :
    x ≫ Inverses.inv f ⟶ y :=
  CategoryTheory.inv η ▷ Inverses.inv f ≫ (α_ y f (Inverses.inv f)).hom ≫ y ◁ Inverses.unit f ≫
    (ρ_ y).hom

/-- The action of a base path on the chosen paths. -/
private inductive Act {a : G.Vertex} : {b c : G.Vertex} → (p : BasePath G b c) → (x : Class a b) →
    (y : Class a c) → (F.path x.rep ≫ F.path p ⟶ F.path y.rep) → Prop
  | edge {b c : G.Vertex} (e : G.Edge b c) (x : Class a b) (y : Class a c)
      (h : y = x.next (.edge e)) :
      Act (.edge e) x y (F.law (p := x.rep.trans (.edge e))
        (Law.ofBaseEq (h ▸ (x.rep_next (.edge e)).sym)))
  | refl {b : G.Vertex} (x : Class a b) : Act (.refl b) x x (ρ_ _).hom
  | symm {b c : G.Vertex} {p : BasePath G b c} {x : Class a c} {y : Class a b}
      {η : F.path y.rep ≫ F.path p ⟶ F.path x.rep} (h : Act p y x η) : Act p.symm x y (back η)
  | trans {b c d : G.Vertex} {p : BasePath G b c} {q : BasePath G c d} {x : Class a b}
      {y : Class a c} {z : Class a d} {η : F.path x.rep ≫ F.path p ⟶ F.path y.rep}
      {θ : F.path y.rep ≫ F.path q ⟶ F.path z.rep} (h : Act p x y η) (k : Act q y z θ) :
      Act (p.trans q) x z ((α_ _ _ _).inv ≫ η ▷ F.path q ≫ θ)

variable {F}

private theorem Act.next {p : BasePath G b c} {x : Class a b} {y : Class a c}
    {η : F.path x.rep ≫ F.path p ⟶ F.path y.rep} (h : F.Act p x y η) : y = x.next p := by
  induction h with
  | edge e x y h => exact h
  | refl x => exact x.next_refl.symm
  | symm _ ih => subst ih; exact (Class.next_symm' _ _).symm
  | trans _ _ ih ih' => rw [ih', ih, Class.next_trans]

private theorem Act.exists (p : BasePath G b c) : ∀ (x : Class a b) (y : Class a c),
    y = x.next p → ∃ η, F.Act p x y η := by
  induction p with
  | edge e => exact fun x y h => ⟨_, .edge e x y h⟩
  | refl b => rintro x _ rfl; rw [Class.next_refl]; exact ⟨_, .refl x⟩
  | symm p ih =>
      rintro x _ rfl
      obtain ⟨η, h⟩ := ih (x.next p.symm) x (x.next_symm p).symm
      exact ⟨_, .symm h⟩
  | trans p q ih ih' =>
      rintro x _ rfl
      obtain ⟨η, h⟩ := ih x _ rfl
      obtain ⟨θ, k⟩ := ih' (x.next p) (x.next (p.trans q)) (x.next_trans p q)
      exact ⟨_, .trans h k⟩

private theorem Act.unique {p : BasePath G b c} {x : Class a b} {y : Class a c}
    {η θ : F.path x.rep ≫ F.path p ⟶ F.path y.rep} (h : F.Act p x y η) (k : F.Act p x y θ) :
    η = θ := by
  induction h with
  | edge e x y h => cases k; rfl
  | refl x => cases k; rfl
  | symm h ih => cases k with | symm k => rw [ih k]
  | trans h h' ih ih' =>
      cases k with
      | trans k k' =>
          obtain rfl := h.next.trans k.next.symm
          rw [ih k, ih' k']

private theorem Act.of_eq {p : BasePath G b c} {x : Class a b} {y : Class a c}
    {η θ : F.path x.rep ≫ F.path p ⟶ F.path y.rep} (h : F.Act p x y η) (e : η = θ) :
    F.Act p x y θ := e ▸ h

section Cells

variable {a b c d : B} {x : a ⟶ c} {y : a ⟶ b} {f g : b ⟶ c}

private theorem back_natural (σ : f ⟶ g) (η : y ≫ g ⟶ x) :
    back (y ◁ σ ≫ η) = x ◁ Inverses.inv₂ σ ≫ back η := by
  have e : y ◁ σ ▷ Inverses.inv f = (α_ _ _ _).inv ≫ (y ◁ σ) ▷ _ ≫ (α_ _ _ _).hom := by simp
  have e' : CategoryTheory.inv (y ◁ σ ≫ η) ≫ y ◁ σ = CategoryTheory.inv η := by
    rw [IsIso.inv_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [back, back, whisker_exchange_assoc, ← Inverses.unit_nat σ, whiskerLeft_comp, e]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, e']
  simp

private theorem back_unit (η : y ≫ f ⟶ x) :
    (α_ y f (Inverses.inv f)).inv ≫ η ▷ Inverses.inv f ≫ back η =
      y ◁ Inverses.unit f ≫ (ρ_ y).hom := by
  rw [back, ← comp_whiskerRight_assoc, IsIso.hom_inv_id]
  simp

private theorem back_counit (η : y ≫ f ⟶ x) :
    (α_ x (Inverses.inv f) f).inv ≫ back η ▷ f ≫ η = x ◁ Inverses.counit f ≫ (ρ_ x).hom := by
  have e : (y ◁ Inverses.unit f) ▷ f ≫ (ρ_ y).hom ▷ f =
      (α_ _ _ _).hom ≫ y ◁ (Inverses.unit f ▷ f ≫ (λ_ f).hom) := by simp
  have e' : back η ▷ f = CategoryTheory.inv η ▷ Inverses.inv f ▷ f ≫ (α_ _ _ _).hom ≫
      (y ≫ f) ◁ Inverses.counit f ≫ (ρ_ _).hom := by
    rw [back, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight, e, Inverses.triangle]
    bicategory
  rw [e', Category.assoc, Category.assoc, Category.assoc, ← rightUnitor_naturality,
    whisker_exchange_assoc, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight, IsIso.inv_hom_id]
  simp

omit [Inverses B] in
private theorem act_trans {z : a ⟶ d} {f f' : b ⟶ c} {g g' : c ⟶ d} (σ : f ⟶ f') (τ : g ⟶ g')
    (η : y ≫ f' ⟶ x) (θ : x ≫ g' ⟶ z) :
    (α_ y f g).inv ≫ (y ◁ σ ≫ η) ▷ g ≫ x ◁ τ ≫ θ =
      y ◁ (σ ▷ g ≫ f' ◁ τ) ≫ (α_ y f' g').inv ≫ η ▷ g' ≫ θ := by
  rw [comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc]
  bicategory

omit [Inverses B] in
private theorem act_assoc {e : B} {z : a ⟶ d} {w : a ⟶ e} {g : c ⟶ d} {h : d ⟶ e} (η : y ≫ f ⟶ x)
    (θ : x ≫ g ⟶ z) (κ : z ≫ h ⟶ w) :
    (α_ y (f ≫ g) h).inv ≫ ((α_ y f g).inv ≫ η ▷ g ≫ θ) ▷ h ≫ κ =
      y ◁ (α_ f g h).hom ≫ (α_ y f (g ≫ h)).inv ≫ η ▷ (g ≫ h) ≫ (α_ x g h).inv ≫ θ ▷ h ≫ κ := by
  bicategory

omit [Inverses B] in
private theorem act_left (η : y ≫ f ⟶ x) :
    (α_ y (𝟙 b) f).inv ≫ (ρ_ y).hom ▷ f ≫ η = y ◁ (λ_ f).hom ≫ η := by
  bicategory

omit [Inverses B] in
private theorem act_right (η : y ≫ f ⟶ x) :
    (α_ y f (𝟙 c)).inv ≫ η ▷ 𝟙 c ≫ (ρ_ x).hom = y ◁ (ρ_ f).hom ≫ η := by
  bicategory

private theorem act_sym {σ : f ⟶ g} (η : y ≫ f ⟶ x) (θ : y ≫ g ⟶ x)
    (e : η = y ◁ σ ≫ θ) : θ = y ◁ CategoryTheory.inv σ ≫ η := by
  rw [e, ← whiskerLeft_comp_assoc, IsIso.inv_hom_id]
  simp

/-- Whiskering with an arrow that is isomorphic to an identity can be cancelled. -/
private theorem cancel {x : b ⟶ b} (i : x ⟶ 𝟙 b) {σ τ : f ⟶ g} (e : x ◁ σ = x ◁ τ) : σ = τ := by
  have h : 𝟙 b ◁ σ = 𝟙 b ◁ τ := by
    rw [← cancel_epi (i ▷ f), ← whisker_exchange, ← whisker_exchange, e]
  simpa using h

end Cells

/-- The groupoid laws respect the action. -/
private theorem Act.law {p q : BasePath G b c} (s : Law p q) : ∀ {x : Class a b} {y : Class a c}
    {η : F.path x.rep ≫ F.path q ⟶ F.path y.rep}, F.Act q x y η →
      F.Act p x y (F.path x.rep ◁ F.law s ≫ η) := by
  induction s with
  | rfl p => exact fun h => h.of_eq (by simp [Reading.law])
  | sym s ih =>
      intro x y η h
      obtain ⟨θ, k⟩ := Act.exists (F := F) _ x y (h.next.trans (x.next_congr s.baseEq))
      exact k.of_eq (act_sym _ _ (h.unique (ih k)))
  | tr s t ih ih' => exact fun h => (ih (ih' h)).of_eq (by simp [Reading.law])
  | symm_congr s ih =>
      intro x y η h
      cases h with
      | symm h => exact (Act.symm (ih h)).of_eq (back_natural _ _)
  | trans_congr s t ih ih' =>
      intro x y η h
      cases h with
      | trans h k => exact ((ih h).trans (ih' k)).of_eq (act_trans _ _ _ _)
  | assoc p q r =>
      intro x y η h
      cases h with
      | trans h k =>
          cases k with
          | trans k l => exact ((h.trans k).trans l).of_eq (act_assoc _ _ _)
  | refl_trans p => exact fun {x _ _} h => ((Act.refl x).trans h).of_eq (act_left _)
  | trans_refl p => exact fun {_ y _} h => (h.trans (.refl y)).of_eq (act_right _)
  | trans_symm p =>
      intro x y η h
      cases h
      obtain ⟨θ, k⟩ := Act.exists (F := F) p x _ rfl
      exact (k.trans k.symm).of_eq (back_unit _)
  | symm_trans p =>
      intro x y η h
      cases h
      obtain ⟨θ, k⟩ := Act.exists (F := F) p (x.next p.symm) x (x.next_symm p).symm
      exact (k.symm.trans k).of_eq (back_counit _)

/-- **Coherence for the groupoid laws.**  All uses of the laws between two base paths have the same
2-cell. -/
theorem law_unique {p q : BasePath G a b} (s t : Law p q) : F.law s = F.law t := by
  let x : Class a a := .mk (.refl a)
  obtain ⟨η, h⟩ := Act.exists (F := F) q x _ rfl
  have e := (h.law s).unique (h.law t)
  exact cancel (F.law (Law.ofBaseEq (Class.mk_eq.1 x.mk_rep))) ((cancel_mono η).1 e)

end Coherence

/-! ### Derivations -/

section Cells

variable {a b c d : B} {f f' f'' : a ⟶ b} {g g' g'' : b ⟶ c} {h h' : c ⟶ d}

omit [Inverses B] in
private theorem cell_interchange (σ : f ⟶ f') (σ' : f' ⟶ f'') (τ : g ⟶ g') (τ' : g' ⟶ g'') :
    (σ ≫ σ') ▷ g ≫ f'' ◁ (τ ≫ τ') = (σ ▷ g ≫ f' ◁ τ) ≫ σ' ▷ g' ≫ f'' ◁ τ' := by
  rw [comp_whiskerRight, whiskerLeft_comp, Category.assoc, Category.assoc, whisker_exchange_assoc]

omit [Inverses B] in
private theorem cell_assoc (σ : f ⟶ f') (τ : g ⟶ g') (υ : h ⟶ h') :
    ((σ ▷ g ≫ f' ◁ τ) ▷ h ≫ (f' ≫ g') ◁ υ) ≫ (α_ f' g' h').hom =
      (α_ f g h).hom ≫ σ ▷ (g ≫ h) ≫ f' ◁ (τ ▷ h ≫ g' ◁ υ) := by
  bicategory

omit [Inverses B] in
private theorem cell_left (σ : f ⟶ f') {o : 𝟙 a ⟶ 𝟙 a} {l : 𝟙 a ≫ f ⟶ f} {l' : 𝟙 a ≫ f' ⟶ f'}
    (ho : o = 𝟙 _) (hl' : l' = (λ_ f').hom) (hl : l = (λ_ f).hom) :
    (o ▷ f ≫ 𝟙 a ◁ σ) ≫ l' = l ≫ σ := by
  rw [ho, hl, hl']; bicategory

omit [Inverses B] in
private theorem cell_right (σ : f ⟶ f') {o : 𝟙 b ⟶ 𝟙 b} {r : f ≫ 𝟙 b ⟶ f} {r' : f' ≫ 𝟙 b ⟶ f'}
    (ho : o = 𝟙 _) (hr' : r' = (ρ_ f').hom) (hr : r = (ρ_ f).hom) :
    (σ ▷ 𝟙 b ≫ f' ◁ o) ≫ r' = r ≫ σ := by
  rw [ho, hr, hr']; bicategory

end Cells

variable {X : TwoComplex.{u}} (F : Reading X.graph B)
  (cell : ∀ ⦃v w : X.graph.Vertex⦄ (c : X.Cell v w), F.path (X.left c) ⟶ F.path (X.right c))

/-- The 2-cell of a derivation, for a choice of a 2-cell for each cell of the complex. -/
noncomputable def deriv : {v w : X.graph.Vertex} → {p q : BasePath X.graph v w} → Deriv X p q →
    (F.path p ⟶ F.path q)
  | _, _, _, _, .law h => F.law (.ofBaseEq h)
  | _, _, _, _, .cell c => cell c
  | _, _, _, _, .symm d => CategoryTheory.inv (deriv d)
  | _, _, _, _, .trans d e => deriv d ≫ deriv e
  | _, _, _, _, @Deriv.hcomp _ _ _ _ _ p' q _ d e =>
      deriv d ▷ F.path q ≫ F.path p' ◁ deriv e
  | _, _, _, _, .inv d => Inverses.inv₂ (deriv d)

/-- The 2-cell of a use of the laws is the 2-cell of any use of the laws. -/
theorem deriv_law {v w : X.graph.Vertex} {p q : BasePath X.graph v w} (h : BaseEq p q)
    (s : Law p q) : F.deriv cell (.law h) = F.law s := F.law_unique _ s

/-- **Equal derivations have equal 2-cells.** -/
theorem deriv_eq {v w : X.graph.Vertex} {p q : BasePath X.graph v w} {d e : Deriv X p q}
    (h : DerivEq d e) : F.deriv cell d = F.deriv cell e := by
  induction h with
  | rfl => rfl
  | sym _ ih => exact ih.symm
  | tr _ _ ih ih' => exact ih.trans ih'
  | symm_congr _ ih => simp only [deriv, ih]
  | trans_congr _ _ ih ih' => simp only [deriv, ih, ih']
  | hcomp_congr _ _ ih ih' => simp only [deriv, ih, ih']
  | inv_congr _ ih => exact congrArg Inverses.inv₂ ih
  | law_trans h k => exact F.law_unique (.tr (.ofBaseEq h) (.ofBaseEq k)) _
  | law_hcomp h k => exact F.law_unique (.trans_congr (.ofBaseEq h) (.ofBaseEq k)) _
  | assoc d e f => exact Category.assoc _ _ _
  | @refl_trans _ _ p q d =>
      exact (congrArg (· ≫ F.deriv cell d) (F.deriv_law cell _ (.rfl _))).trans (Category.id_comp _)
  | @trans_refl _ _ p q d =>
      exact (congrArg (F.deriv cell d ≫ ·) (F.deriv_law cell _ (.rfl _))).trans (Category.comp_id _)
  | @trans_symm _ _ p q d =>
      exact (IsIso.hom_inv_id _).trans (F.law_unique (.rfl p) _)
  | @symm_trans _ _ p q d =>
      exact (IsIso.inv_hom_id _).trans (F.law_unique (.rfl q) _)
  | interchange d e d' e' => exact cell_interchange _ _ _ _
  | nat_assoc d e f =>
      change _ ≫ F.deriv cell (.law _) = F.deriv cell (.law _) ≫ _
      rw [F.deriv_law cell _ (.assoc _ _ _), F.deriv_law cell _ (.assoc _ _ _)]
      exact cell_assoc _ _ _
  | @nat_refl_trans _ _ p q d =>
      exact cell_left (F.deriv cell d) (F.law_unique _ (.rfl (.refl _)))
        (F.law_unique _ (.refl_trans q)) (F.law_unique _ (.refl_trans p))
  | @nat_trans_refl _ _ p q d =>
      exact cell_right (F.deriv cell d) (F.law_unique _ (.rfl (.refl _)))
        (F.law_unique _ (.trans_refl q)) (F.law_unique _ (.trans_refl p))
  | nat_trans_symm d =>
      change _ ≫ F.deriv cell (.law _) = F.deriv cell (.law _)
      rw [F.deriv_law cell _ (.trans_symm _), F.deriv_law cell _ (.trans_symm _)]
      exact (Category.assoc _ _ _).trans (Inverses.unit_nat _)
  | nat_symm_trans d =>
      change _ ≫ F.deriv cell (.law _) = F.deriv cell (.law _)
      rw [F.deriv_law cell _ (.symm_trans _), F.deriv_law cell _ (.symm_trans _)]
      exact (Category.assoc _ _ _).trans (Inverses.counit_nat _)

end Reading

end ComputationalPaths.TwoComplex
