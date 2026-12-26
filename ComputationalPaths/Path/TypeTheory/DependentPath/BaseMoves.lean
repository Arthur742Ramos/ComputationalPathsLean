/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.TwoComplex.PushPoint
import ComputationalPaths.Path.TypeTheory.DependentPath.BaseData

/-!
# Moving data of the base along a path, in all later worlds

A path `q` from `a` to `b` turns data of `b` into data of `a`: put `q` in front of each path to a
vertex.  Here this is done in all later worlds at once, with the restricted path in each of them.
The laws of this operation are arrows, and they commute with maps of worlds.
-/

namespace ComputationalPaths.DependentPath

open TypedPath hiding Hom
open Judgement World TwoComplex CategoryTheory Bicategory

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {Δ Δ' : World S X.rel}

/-! ## Restriction of arrows -/

namespace Cell

variable {A : Ty S} {a b : PointOf Δ A} {p : PathOf a b} (θ : World.Hom Δ' Δ)

theorem res_lunit {p' : PathOf (a.res θ) (b.res θ)} (hp : p' = p.res θ)
    (h : (PathOf.one (a.res θ)).comp p' = ((PathOf.one a).comp p).res θ) :
    res θ h hp (lunit p) = lunit p' := by
  subst hp; exact mk_congr (Tm.lunit_subst _ _ _ _ _)

end Cell

section Arrows

variable {a b : PointOf Δ .base} (θ : World.Hom Δ' Δ)

theorem World.Data.res_ofCell {v : X.graph.Vertex} {γ δ : a ⟶ Δ.reading.obj v} (t : γ ⟶ δ)
    {γ' δ' : bpt θ a ⟶ Δ'.reading.obj v} (hγ : γ' = PathOf.res θ γ) (hδ : δ' = PathOf.res θ δ) :
    HEq ((Data.res θ).map (Under.ofCell (F := Δ.reading) t))
      (Under.ofCell (F := Δ'.reading) (Cell.res θ hγ hδ t)) := by
  subst hγ hδ
  refine heq_of_eq (congrArg (Under.cls (x := Data.resObj θ ⟨v, γ⟩) (y := Data.resObj θ ⟨v, δ⟩)
    (.refl v)) ?_)
  have h : (PathOf.res θ γ).comp (.one _) = (γ.comp (.one _)).res θ :=
    Cell.comp_res (p := γ) (s := .one _) θ rfl rfl
  exact (Cell.res_comp θ h rfl rfl (Cell.runit γ) t).trans
    (congrArg (· ≫ _) (Cell.res_runit θ (p := γ) rfl h))

/-- The path between paths of `Under.push`: from `(q ⬝ α) ⬝ s` over `q ⬝ (α ⬝ s)` to `q ⬝ β`. -/
def pushTerm (a b v w q α s β t : Tm S) : Tm S :=
  Tm.trans (.id .base a w) (Tm.trans .base a v w (Tm.trans .base a b v q α) s)
    (Tm.trans .base a b w q (Tm.trans .base b v w α s)) (Tm.trans .base a b w q β)
    (Tm.assoc .base a b v w q α s) (Tm.compL .base a b w q (Tm.trans .base b v w α s) β t)

theorem pushTerm_subst (a b v w q α s β t : Tm S) (σ : Nat → Tm S) :
    (pushTerm a b v w q α s β t).subst σ = pushTerm (a.subst σ) (b.subst σ) (v.subst σ) (w.subst σ)
      (q.subst σ) (α.subst σ) (s.subst σ) (β.subst σ) (t.subst σ) := by
  simp only [pushTerm, Tm.trans_subst, Tm.assoc_subst, Tm.compL_subst, Exp.subst]

/-- Moving data along a path. -/
noncomputable abbrev World.Data.push {a b : PointOf Δ .base} (q : PathOf a b) :
    Δ.Data b ⥤ Δ.Data a := Under.push (F := Δ.reading) q

/-- Restriction of a path of the base. -/
def World.bpath (q : PathOf a b) : PathOf (bpt θ a) (bpt θ b) := q.res θ

theorem World.Data.res_push (q : PathOf a b) {x y : Δ.Data b} (f : x ⟶ y) :
    HEq ((Data.res θ).map ((Data.push q).map f))
      ((Data.push (bpath θ q)).map ((Data.res θ).map f)) := by
  induction f using Under.ind with | _ r φ =>
  induction φ using Cell.ind with | _ t h =>
  have hr := congrArg Subtype.val (Δ.reading_path_res θ r)
  refine World.Data.cls_heq (x := Data.resObj θ ((Data.push q).obj x))
    (y := Data.resObj θ ((Data.push q).obj y))
    (x' := (Data.push (bpath θ q)).obj (Data.resObj θ x))
    (y' := (Data.push (bpath θ q)).obj (Data.resObj θ y))
    rfl rfl (Tm.trans_subst _ _ _ _ _ _ _) rfl (Tm.trans_subst _ _ _ _ _ _ _) HEq.rfl ?_
  exact (pushTerm_subst a.1 b.1 (.vertex x.vertex) (.vertex y.vertex) q.1 x.arrow.1
    (Δ.reading.path r).1 y.arrow.1 t θ.sub).trans (congrArg (fun s => pushTerm (a.1.subst θ.sub)
      (b.1.subst θ.sub) (.vertex x.vertex) (.vertex y.vertex) (q.1.subst θ.sub)
      (x.arrow.1.subst θ.sub) s (y.arrow.1.subst θ.sub) (t.subst θ.sub)) hr.symm)

end Arrows


/-! ## The same, for a given restricted point -/

section Raw

variable {θ : World.Hom Δ' Δ} {a b d : PointOf Δ .base} {a' b' d' : PointOf Δ' .base}
  (ea : a'.1 = a.1.subst θ.sub) (eb : b'.1 = b.1.subst θ.sub) (ed : d'.1 = d.1.subst θ.sub)

/-- The path `λ⁻¹` from a datum to the datum moved along the trivial path. -/
noncomputable def World.Data.unitArr (x : Δ.Data a) : x ⟶ (push (.one a)).obj x :=
  Under.ofCell (F := Δ.reading) (λ_ x.arrow).inv

/-- Moving along two paths, and along their composite. -/
noncomputable def World.Data.assocArr (p : PathOf a b) (q : PathOf b d) (x : Δ.Data d) :
    (push p).obj ((push q).obj x) ⟶ (push (p.comp q)).obj x :=
  Under.ofCell (F := Δ.reading) (α_ p q x.arrow).inv

/-- Moving along two paths with a path between them. -/
noncomputable def World.Data.cellArr {q r : PathOf a b} (t : q ⟶ r) (x : Δ.Data b) :
    (push q).obj x ⟶ (push r).obj x :=
  Under.ofCell (F := Δ.reading) (Cell.right x.arrow t)

/-- Restriction of a cell to given restrictions of its two sides. -/
def Cell.on {q r : PathOf a b} {q' r' : PathOf a' b'} (hq : q'.1 = q.1.subst θ.sub)
    (hr : r'.1 = r.1.subst θ.sub) : (q ⟶ r) → (q' ⟶ r') :=
  have e : (Exp.id (.id .base a.1 b.1) q.1 r.1).subst θ.sub =
      .id (.id .base a'.1 b'.1) q'.1 r'.1 :=
    (congr (congr (congrArg Exp.id (congr (congrArg (Exp.id .base) ea) eb)) hq) hr).symm
  Quotient.map (fun t => ⟨t.1.subst θ.sub, e.subst (motive := Δ'.Has _) (t.2.sub θ)⟩)
    fun _ _ h => e.subst (motive := fun A => Connected X.rel Δ'.ctx A _ _) (h.sub θ)

theorem Cell.on_id {q : PathOf a b} {q' : PathOf a' b'} (hq : q'.1 = q.1.subst θ.sub) :
    Cell.on ea eb hq hq (𝟙 q) = 𝟙 q' := by
  obtain rfl : a' = bpt θ a := Subtype.ext ea
  obtain rfl : b' = bpt θ b := Subtype.ext eb
  exact Cell.res_id θ (p := q) (Subtype.ext hq)

theorem Cell.on_comp {q r s : PathOf a b} {q' r' s' : PathOf a' b'} (hq : q'.1 = q.1.subst θ.sub)
    (hr : r'.1 = r.1.subst θ.sub) (hs : s'.1 = s.1.subst θ.sub) (t : q ⟶ r) (t' : r ⟶ s) :
    Cell.on ea eb hq hs (t ≫ t') = Cell.on ea eb hq hr t ≫ Cell.on ea eb hr hs t' := by
  obtain rfl : a' = bpt θ a := Subtype.ext ea
  obtain rfl : b' = bpt θ b := Subtype.ext eb
  exact Cell.res_comp θ (Subtype.ext hq) (Subtype.ext hr) (Subtype.ext hs) t t'

theorem Cell.on_inv_runit {q : PathOf a b} {q' r' : PathOf a' b'} (hq : q'.1 = q.1.subst θ.sub)
    (hr : r'.1 = (q.comp (.one b)).1.subst θ.sub) :
    HEq (Cell.on ea eb hq hr (CategoryTheory.inv (Cell.runit q)))
      (CategoryTheory.inv (Cell.runit q')) := by
  obtain rfl : a' = bpt θ a := Subtype.ext ea
  obtain rfl : b' = bpt θ b := Subtype.ext eb
  obtain rfl : q' = bpath θ q := Subtype.ext hq
  obtain rfl : r' = (bpath θ q).comp (.one _) := Subtype.ext (hr.trans
    (congrArg Subtype.val (Cell.comp_res (p := q) (s := .one b) θ rfl rfl)).symm)
  refine heq_of_eq ((Cell.res_inv θ (Subtype.ext hr) rfl (Cell.runit q)).trans ?_)
  exact congrArg (fun η : (bpath θ q).comp (.one _) ⟶ bpath θ q => CategoryTheory.inv η)
    (Cell.res_runit θ (p := q) rfl (Subtype.ext hr))

theorem raw_push {q : PathOf a b} {q' : PathOf a' b'} (hq : q'.1 = q.1.subst θ.sub) :
    (rawBase S).res θ b b' eb ⋙ Data.push q' = Data.push q ⋙ (rawBase S).res θ a a' ea := by
  obtain rfl : a' = bpt θ a := Subtype.ext ea
  obtain rfl : b' = bpt θ b := Subtype.ext eb
  obtain rfl : q' = bpath θ q := Subtype.ext hq
  refine CategoryTheory.Functor.hext (fun x => eq_of_heq (Data.obj_heq rfl rfl ?_)) fun x y f => ?_
  · exact (Tm.trans_subst (S := S) .base a.1 b.1 (.vertex x.vertex) q.1 x.arrow.1 θ.sub).symm
  · exact (Data.res_push θ q f).symm

theorem raw_push_obj {q : PathOf a b} {q' : PathOf a' b'} (hq : q'.1 = q.1.subst θ.sub)
    (x : Δ.Data b) : ((rawBase S).res θ a a' ea).obj ((Data.push q).obj x) =
      (Data.push q').obj (((rawBase S).res θ b b' eb).obj x) :=
  (Functor.congr_obj (raw_push ea eb hq) x).symm

theorem raw_unit (x : Δ.Data a) : HEq (((rawBase S).res θ a a' ea).map (Data.unitArr x))
    (Data.unitArr (((rawBase S).res θ a a' ea).obj x)) := by
  obtain rfl : a' = bpt θ a := Subtype.ext ea
  have h := Cell.comp_res (p := .one a) (s := x.arrow) θ rfl rfl
  refine (Data.res_ofCell θ _ rfl h).trans (heq_of_eq (congrArg _ ?_))
  refine (Cell.res_inv θ h rfl (Cell.lunit _)).trans ?_
  exact congrArg (fun η => CategoryTheory.inv η) (Cell.res_lunit θ rfl h)

theorem raw_cell {q r : PathOf a b} {q' r' : PathOf a' b'} (hq : q'.1 = q.1.subst θ.sub)
    (hr : r'.1 = r.1.subst θ.sub) (t : q ⟶ r) (x : Δ.Data b) :
    HEq (((rawBase S).res θ a a' ea).map (Data.cellArr t x))
      (Data.cellArr (Cell.on ea eb hq hr t) (((rawBase S).res θ b b' eb).obj x)) := by
  obtain rfl : a' = bpt θ a := Subtype.ext ea
  obtain rfl : b' = bpt θ b := Subtype.ext eb
  obtain rfl : q' = bpath θ q := Subtype.ext hq
  obtain rfl : r' = bpath θ r := Subtype.ext hr
  have h := Cell.comp_res (p := q) (s := x.arrow) θ rfl rfl
  have h' := Cell.comp_res (p := r) (s := x.arrow) θ rfl rfl
  exact (Data.res_ofCell θ _ h h').trans (heq_of_eq (congrArg _
    (Cell.res_right θ rfl rfl rfl t)))

include eb in
theorem raw_assoc {p : PathOf a b} {q : PathOf b d} {p' : PathOf a' b'} {q' : PathOf b' d'}
    (hp : p'.1 = p.1.subst θ.sub) (hq : q'.1 = q.1.subst θ.sub) (x : Δ.Data d) :
    HEq (((rawBase S).res θ a a' ea).map (Data.assocArr p q x))
      (Data.assocArr p' q' (((rawBase S).res θ d d' ed).obj x)) := by
  obtain rfl : a' = bpt θ a := Subtype.ext ea
  obtain rfl : b' = bpt θ b := Subtype.ext eb
  obtain rfl : d' = bpt θ d := Subtype.ext ed
  obtain rfl : p' = bpath θ p := Subtype.ext hp
  obtain rfl : q' = bpath θ q := Subtype.ext hq
  have h := Cell.comp_res (p := q) (s := x.arrow) θ rfl rfl
  have h' := Cell.comp_res (p := p) (s := q) θ rfl rfl
  have h₁ := Cell.comp_res (p := p) (s := q.comp x.arrow) θ rfl h
  have h₂ := Cell.comp_res (p := p.comp q) (s := x.arrow) θ h' rfl
  refine (Data.res_ofCell θ _ h₁ h₂).trans (heq_of_eq (congrArg _ ?_))
  refine (Cell.res_inv θ h₂ h₁ (Cell.assoc p q _)).trans ?_
  exact congrArg (fun η => CategoryTheory.inv η) (Cell.res_assoc θ rfl rfl rfl h₂ h₁)

end Raw

end ComputationalPaths.DependentPath
