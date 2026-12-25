/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WorldReading

/-!
# The groupoid of data of a point of the base

Let `a` be a point of the base type in a world `Δ`.  Its *data* are the vertices with a path from
`a` to them.  An arrow between two of them is a base path together with a path between paths, up to
derivations over the complex.

* `World.Data Δ a`: this groupoid.
* `World.Data.ofPath_eq_iff`: whether a path between two base paths comes from a derivation is a
  question about arrows of this groupoid.
* `World.Data.res θ`: a map of worlds acts on it, by substitution.
* `World.Hom.IsEquiv θ`: every term along `θ` comes from exactly one term, up to paths.  Then
  restriction along `θ` is an equivalence of groupoids (`World.Data.res_isEquivalence`).
* `World.Data.res_base_isEquivalence`: **path induction for data**.  Restriction from `Δ.path a` to
  its start is an equivalence of groupoids.  So all data over a path come from data at its start.
* `World.Data.res_at_isEquivalence`: the same for the other end of the path.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex CategoryTheory Bicategory

universe u

/-! ## Maps of worlds that lose nothing -/

section

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {Δ Δ' : World S R} {A : Ty S}
  {a b p : Tm S}

/-- A map `θ` from `Δ'` to `Δ` *loses nothing* if every term in `Δ'` of a type from `Δ` comes
from a term in `Δ`, and this term is unique, both up to paths. -/
structure World.Hom.IsEquiv (θ : Hom Δ' Δ) : Prop where
  /-- Terms lift. -/
  lift : ∀ {B : Ty S} {c : Tm S}, Derivable R (ty Δ.ctx B) → Δ'.Has c (B.subst θ.sub) →
    ∃ t, Δ.Has t B ∧ Connected R Δ'.ctx (B.subst θ.sub) (t.subst θ.sub) c
  /-- Lifts are unique. -/
  cancel : ∀ {B : Ty S} {s t : Tm S}, Δ.Has s B → Δ.Has t B →
    Connected R Δ'.ctx (B.subst θ.sub) (s.subst θ.sub) (t.subst θ.sub) → Connected R Δ.ctx B s t

/-- The start of a path loses nothing: this is path induction. -/
theorem World.Hom.IsEquiv.base (h : Δ.Has a A) : (Hom.base h).IsEquiv where
  lift hB hc := ⟨_, jOver_spec h hB hc⟩
  cancel := connected_of_base h

/-- No other end of a path loses anything either. -/
theorem World.Hom.IsEquiv.at (h : Δ.Has a A) (hp : Δ.Has p (.id A a b)) :
    (Hom.at h hp).IsEquiv where
  lift {B c} hB hc := by
    obtain ⟨z, hz, e⟩ := exists_filler h hB hp hc
    refine ⟨_, (jOver_spec h hB hz).1, ?_⟩
    rwa [show (jOver B a z).subst (Hom.at h hp).sub = .J B a z b p from jOver_inst₂ _ _ _ _ _]
  cancel hs ht := connected_of_at h hs ht hp

end

/-! ## Restriction of cells -/

section Cells

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {Δ Δ' : World S R} {A : Ty S}

/-- Restriction of a point along a map of worlds. -/
def PointOf.res (θ : Hom Δ' Δ) (a : PointOf Δ A) : PointOf Δ' (A.subst θ.sub) := ⟨_, a.2.sub θ⟩

/-- Restriction of a path along a map of worlds. -/
def PathOf.res (θ : Hom Δ' Δ) {a b : PointOf Δ A} (p : PathOf a b) : PathOf (a.res θ) (b.res θ) :=
  ⟨_, p.2.sub θ⟩

namespace Cell

variable (θ : Hom Δ' Δ) {a b c d : PointOf Δ A} {p q r : PathOf a b} {s t : PathOf b c}
  {p' q' r' : PathOf (a.res θ) (b.res θ)} {s' t' : PathOf (b.res θ) (c.res θ)}

theorem mk_congr {s t : Tm S} {hs : Δ.Has s (.id (.id A a.1 b.1) p.1 q.1)}
    {ht : Δ.Has t (.id (.id A a.1 b.1) p.1 q.1)} (e : s = t) : mk s hs = mk t ht := by
  subst e; rfl

/-- Restriction of a cell along a map of worlds.  Its two sides are the restrictions of the old
ones only up to equations, because substitution does not compute on the path operations. -/
def res (hp : p' = p.res θ) (hq : q' = q.res θ) : (p ⟶ q) → (p' ⟶ q') :=
  Quotient.map (fun t => ⟨_, by rw [hp, hq]; exact t.2.sub θ⟩) fun _ _ h => by
    subst hp hq; exact h.sub θ

variable (hp : p' = p.res θ) (hq : q' = q.res θ) (hr : r' = r.res θ) (hs : s' = s.res θ)
  (ht : t' = t.res θ)

theorem res_id : res θ hp hp (𝟙 p) = 𝟙 p' := by subst hp; rfl

theorem res_comp (η : p ⟶ q) (ζ : q ⟶ r) :
    res θ hp hr (η ≫ ζ) = res θ hp hq η ≫ res θ hq hr ζ := by
  subst hp hq hr
  induction η using Cell.ind; induction ζ using Cell.ind
  exact mk_congr (Tm.trans_subst _ _ _ _ _ _ _)

theorem res_inv (η : p ⟶ q) :
    res θ hq hp (CategoryTheory.inv η) = CategoryTheory.inv (res θ hp hq η) := by
  refine (IsIso.inv_eq_of_hom_inv_id ?_).symm
  rw [← res_comp, IsIso.hom_inv_id, res_id]

include hp hs in
theorem comp_res : p'.comp s' = (p.comp s).res θ := by
  rw [hp, hs]; exact Subtype.ext (Tm.trans_subst _ _ _ _ _ _ _).symm

theorem res_left (η : s ⟶ t) : res θ (comp_res θ hp hs) (comp_res θ hp ht) (left p η) =
    left p' (res θ hs ht η) := by
  subst hp hs ht
  induction η using Cell.ind; exact mk_congr (Tm.compL_subst _ _ _ _ _ _ _ _ _)

theorem res_right (η : p ⟶ q) : res θ (comp_res θ hp hs) (comp_res θ hq hs) (right s η) =
    right s' (res θ hp hq η) := by
  subst hp hq hs
  induction η using Cell.ind; exact mk_congr (Tm.compR_subst _ _ _ _ _ _ _ _ _)

theorem res_runit (h : p'.comp (.one (b.res θ)) = (p.comp (.one b)).res θ) :
    res θ h hp (runit p) = runit p' := by
  subst hp; exact mk_congr (Tm.runit_subst _ _ _ _ _)

include hp hs in
theorem res_assoc {v : PathOf c d} {v' : PathOf (c.res θ) (d.res θ)} (hv : v' = v.res θ)
    (h : (p'.comp s').comp v' = ((p.comp s).comp v).res θ)
    (h' : p'.comp (s'.comp v') = (p.comp (s.comp v)).res θ) :
    res θ h h' (assoc p s v) = assoc p' s' v' := by
  subst hp hs hv; exact mk_congr (Tm.assoc_subst _ _ _ _ _ _ _ _ _)

/-! ### Path induction for cells -/

variable {θ} (H : θ.IsEquiv)
include H

theorem res_injective : Function.Injective (res θ hp hq) := by
  subst hp hq
  intro η ζ e
  induction η using Cell.ind with | _ s hs =>
  induction ζ using Cell.ind with | _ t ht => exact mk_eq.2 (H.cancel hs ht (mk_eq.1 e))

theorem res_surjective : Function.Surjective (res θ hp hq) := by
  subst hp hq
  intro η
  induction η using Cell.ind with | _ s hs =>
    obtain ⟨t, ht, e⟩ := H.lift (.id p.2.regular.2 p.2 q.2) hs
    exact ⟨mk t ht, mk_eq.2 e⟩

end Cell

end Cells

/-! ## Data of a point of the base -/

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {Δ Δ' : World S X.rel}
  {v w : X.graph.Vertex} {a : PointOf Δ .base}

/-- The data of a point `a` of the base: the vertices with a path from `a` to them. -/
abbrev World.Data (Δ : World S X.rel) (a : PointOf Δ .base) : Type u := Under Δ.reading a

noncomputable instance : Category.{u} (Δ.Data a) :=
  inferInstanceAs (Category.{u} (Under Δ.reading a))

/-- Restriction of a point of the base. -/
def World.bpt (θ : Hom Δ' Δ) (a : PointOf Δ .base) : PointOf Δ' .base := a.res θ

theorem World.reading_path_res (θ : Hom Δ' Δ) (r : BasePath X.graph v w) :
    Δ'.reading.path r = (Δ.reading.path r).res θ :=
  Subtype.ext (((Δ'.graphReading_path r).trans (quote_subst r θ.sub).symm).trans
    (congrArg (fun t => t.subst θ.sub) (Δ.graphReading_path r)).symm)

theorem World.reading_der_res (θ : Hom Δ' Δ) {r s : BasePath X.graph v w} (d : Deriv X r s) :
    Cell.res θ (Δ.reading_path_res θ r) (Δ.reading_path_res θ s) (Δ.reading.der d) =
      Δ'.reading.der d := by
  rw [Δ.reading_der, Δ'.reading_der]
  exact Cell.mk_congr (derivTerm_subst d θ.sub)

namespace World.Data

/-- Restriction of data, on objects. -/
noncomputable def resObj (θ : Hom Δ' Δ) (x : Δ.Data a) : Δ'.Data (bpt θ a) :=
  ⟨x.vertex, PathOf.res θ x.arrow⟩

theorem side_res (θ : Hom Δ' Δ) (x : Δ.Data a) {y : Δ.Data a}
    (r : BasePath X.graph x.vertex y.vertex) : (resObj θ x).arrow ≫ Δ'.reading.path r =
      PathOf.res θ (x.arrow ≫ Δ.reading.path r) :=
  Cell.comp_res (p := x.arrow) (s := Δ.reading.path r) θ rfl (Δ.reading_path_res θ r)

theorem res_whisker (θ : Hom Δ' Δ) (x y : Δ.Data a) {r s : BasePath X.graph x.vertex y.vertex}
    (d : Deriv X r s) (ψ : x.arrow ≫ Δ.reading.path s ⟶ y.arrow) :
    Cell.res θ (side_res θ x r) rfl (x.arrow ◁ Δ.reading.der d ≫ ψ) =
      Bicategory.whiskerLeft (resObj θ x).arrow (Δ'.reading.der d) ≫
        Cell.res θ (side_res θ x s) rfl ψ := by
  have e := Cell.res_comp θ (side_res θ x r) (side_res θ x s)
    (rfl : (resObj θ y).arrow = PathOf.res θ y.arrow) (Cell.left x.arrow (Δ.reading.der d)) ψ
  have e' := Cell.res_left θ (rfl : (resObj θ x).arrow = PathOf.res θ x.arrow)
    (Δ.reading_path_res θ r) (Δ.reading_path_res θ s) (Δ.reading.der d)
  have e' := e'.trans (congrArg (Cell.left _) (Δ.reading_der_res θ d))
  exact e.trans (congrArg (· ≫ _) e')

/-- **Restriction of data along a map of worlds.** -/
noncomputable def res (θ : Hom Δ' Δ) : Δ.Data a ⥤ Δ'.Data (bpt θ a) where
  obj := resObj θ
  map {x y} := Quotient.map (fun f => ⟨f.path, Cell.res θ (side_res θ x f.path) rfl f.cell⟩)
    fun f g ⟨d, h⟩ => ⟨d, (res_whisker θ x y d g.cell).symm.trans (congrArg _ h)⟩
  map_id x := congrArg (Under.cls (.refl _)) (Cell.res_runit θ rfl _)
  map_comp {x y z} f g := by
    induction f using Under.ind with | _ r φ =>
    induction g using Under.ind with | _ s ψ =>
    refine congrArg (Under.cls (x := resObj θ x) (y := resObj θ z) (r.trans s)) ?_
    have hr := Δ.reading_path_res θ r
    have hs := Δ.reading_path_res θ s
    have hx : (resObj θ x).arrow = PathOf.res θ x.arrow := rfl
    have h₀ := Cell.comp_res (p := Δ.reading.path r) (s := Δ.reading.path s) θ hr hs
    have h₁ := Cell.comp_res (p := x.arrow) (s := (Δ.reading.path r).comp (Δ.reading.path s)) θ hx
      h₀
    have h₄ := Cell.comp_res (p := x.arrow) (s := Δ.reading.path r) θ hx hr
    have h₂ := Cell.comp_res (p := x.arrow.comp (Δ.reading.path r)) (s := Δ.reading.path s) θ h₄ hs
    have h₃ := Cell.comp_res (p := y.arrow) (s := Δ.reading.path s) θ
      (rfl : (resObj θ y).arrow = PathOf.res θ y.arrow) hs
    have e₁ := Cell.res_comp θ h₁ h₂ (rfl : (resObj θ z).arrow = PathOf.res θ z.arrow)
      (CategoryTheory.inv (Cell.assoc x.arrow (Δ.reading.path r) (Δ.reading.path s)))
      (Cell.right (Δ.reading.path s) φ ≫ ψ)
    have e₂ := Cell.res_comp θ h₂ h₃ (rfl : (resObj θ z).arrow = PathOf.res θ z.arrow)
      (Cell.right (Δ.reading.path s) φ) ψ
    have e₃ := Cell.res_inv θ h₂ h₁ (Cell.assoc x.arrow (Δ.reading.path r) (Δ.reading.path s))
    have e₅ := Cell.res_assoc (p := x.arrow) (s := Δ.reading.path r) (v := Δ.reading.path s) θ hx hr
      hs h₂ h₁
    have e₃ := e₃.trans (congrArg (fun η => CategoryTheory.inv η) e₅)
    have e₄ := Cell.res_right (p := x.arrow.comp (Δ.reading.path r)) (s := Δ.reading.path s) θ
      h₄ rfl hs φ
    exact e₁.trans (congrArg₂ (· ≫ ·) e₃ (e₂.trans (congrArg (· ≫ _) e₄)))

/-- **A map of worlds that loses nothing gives an equivalence of data.** -/
theorem res_isEquivalence {θ : Hom Δ' Δ} (H : θ.IsEquiv) : (res (a := a) θ).IsEquivalence where
  faithful := ⟨fun {x y f g} e => by
    induction f using Under.ind with | _ r φ =>
    induction g using Under.ind with | _ s ψ =>
    obtain ⟨d, h⟩ := Under.cls_eq.1 e
    exact Under.cls_eq.2 ⟨d, Cell.res_injective (side_res θ x r) rfl H
      ((res_whisker θ x y d ψ).trans h)⟩⟩
  full := ⟨fun {x y} f => by
    induction f using Under.ind with | _ r φ =>
    obtain ⟨ψ, h⟩ := Cell.res_surjective (side_res θ x r)
      (rfl : (resObj θ y).arrow = PathOf.res θ y.arrow) H φ
    exact ⟨Under.cls r ψ, congrArg (Under.cls (x := resObj θ x) (y := resObj θ y) r) h⟩⟩
  essSurj := ⟨fun ⟨v, γ⟩ => by
    obtain ⟨t, ht, e⟩ := H.lift (.id (.base Δ.ok) a.2 (.vertex v Δ.ok)) γ.2
    let x : Δ.Data a := ⟨v, ⟨t, ht⟩⟩
    let f : resObj θ x ⟶ ⟨v, γ⟩ := Under.ofCell (Cell.mk _ e.choose_spec)
    exact ⟨x, ⟨@asIso _ _ _ _ f (Under.isIso f)⟩⟩⟩

/-- **Path induction for data**: the data over a path are those at its start. -/
theorem res_base_isEquivalence {A : Ty S} {c : Tm S} (h : Δ.Has c A)
    {a : PointOf (Δ.path h) .base} : (res (a := a) (Hom.base h)).IsEquivalence :=
  res_isEquivalence (.base h)

/-- The data over a path are also those at any other end of it. -/
theorem res_at_isEquivalence {A : Ty S} {b c p : Tm S} (h : Δ.Has c A) (hp : Δ.Has p (.id A c b))
    {a : PointOf (Δ.path h) .base} : (res (a := a) (Hom.at h hp)).IsEquivalence :=
  res_isEquivalence (.at h hp)

/-- The arrow of the base path `p` from the vertex `v` to the vertex `w` with a path `q` from `v`,
for a path between paths `t` from `p` to `q`. -/
noncomputable def ofPath {p q : BasePath X.graph v w} (t : Tm S)
    (h : Δ.Has t (.id (Coef.pathTy S v w) (quote S p) (quote S q))) :
    (⟨v, 𝟙 _⟩ : Δ.Data (Δ.reading.obj v)) ⟶ ⟨w, Δ.reading.path q⟩ :=
  Under.cls p ((λ_ _).hom ≫ quotedCell t h)

/-- **Data detect derivations.**  A path `t` between two base paths `p` and `q` is connected to the
term of a derivation exactly if `p` with `t` and `q` with `refl` are the same arrow. -/
theorem ofPath_eq_iff {p q : BasePath X.graph v w} {t : Tm S}
    (h : Δ.Has t (.id (Coef.pathTy S v w) (quote S p) (quote S q))) :
    ofPath t h = ofPath _ (World.Has.refl₁ (.quote Δ.ok q)) ↔ ∃ d : Deriv X p q,
      Connected X.rel Δ.ctx (.id (Coef.pathTy S v w) (quote S p) (quote S q))
        (derivTerm S d) t := by
  have e : quotedCell _ (World.Has.refl₁ (Derivable.quote Δ.ok q)) =
      𝟙 (Δ.reading.path q) :=
    Cell.mk_congr (congrArg Exp.refl (Δ.graphReading_path q).symm)
  rw [ofPath, ofPath, e, Category.comp_id]
  refine (Under.exists_deriv (F := Δ.reading) (quotedCell t h)).trans (exists_congr fun d => ?_)
  rw [Δ.reading_der]
  refine Cell.mk_eq.trans ?_
  simp only [World.graphReading_path]
  rfl

end World.Data

end ComputationalPaths.DependentPath
