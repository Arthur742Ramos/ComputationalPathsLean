/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.BasePull

/-!
# Pulling values back along a path

The operations of `BasePull.lean` for values, in terms of raw terms.  All of them commute with maps
of stages.

* `Value.pull a q x`: the value `x` of `b`, pulled back along the path `q` from `a` to `b`.
* `Value.unit`, `Value.assoc`, `Value.recell`: the links that make this a functor of `q`.
* `Net.pull_value`, `Net.unit_value`, `Net.assoc_value`, `Net.recell_value`: their description by
  data.
* `Net.pull_res`, `Net.unit_res`, `Net.assoc_res`, `Net.cell_res`: they commute with restriction.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex CategoryTheory Bicategory
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {Δ Δ' : World S X.rel}

/-! ## Restriction of arrows -/

namespace Cell

variable {A : Ty S} {a b : PointOf Δ A} {p : PathOf a b} (θ : Hom Δ' Δ)

theorem res_lunit {p' : PathOf (a.res θ) (b.res θ)} (hp : p' = p.res θ)
    (h : (PathOf.one (a.res θ)).comp p' = ((PathOf.one a).comp p).res θ) :
    res θ h hp (lunit p) = lunit p' := by
  subst hp; exact mk_congr (Tm.lunit_subst _ _ _ _ _)

end Cell

section Arrows

variable {a b : PointOf Δ .base} (θ : Hom Δ' Δ)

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

/-! ## Restriction of data and links -/

namespace Net

variable {c c' : Stage S} {a b d : PointOf c.world .base} (ρ : Map c' c)

/-- Restriction of data along a map of stages. -/
noncomputable def res (N : Net a c.corners) : Net (bpt ρ.map a) c'.corners where
  obj k := (Data.res ρ.map).obj (N.obj (ρ.fn k))
  map k l := (Data.res ρ.map).map (N.map (ρ.fn k) (ρ.fn l))
  map_comp k l n := by rw [← Functor.map_comp, N.map_comp]

theorem value_res (N : Net a c.corners) : N.value.res ρ = (N.res ρ).value := rfl

/-- Restriction of a link along a map of stages. -/
noncomputable def Link.res {N N' : Net a c.corners} (l : Link N N') :
    Link (N.res ρ) (N'.res ρ) where
  arr k := (Data.res ρ.map).map (l.arr (ρ.fn k))
  nat k n := by
    change (Data.res ρ.map).map _ ≫ _ = _ ≫ (Data.res ρ.map).map _
    rw [← Functor.map_comp, ← Functor.map_comp, l.nat]

theorem Link.value_res {N N' : Net a c.corners} (l : Link N N') :
    l.value.res ρ.sq = (l.res ρ).value := by
  refine congrArg Value.dots (Link.dots_eq ?_ ?_ fun k => heq_of_eq ?_)
  · exact congrArg (fun D => (Dots.res ρ.map D).along ρ.fn) l.dots_start
  · exact congrArg (fun D => (Dots.res ρ.map D).along ρ.fn) l.dots_end
  · exact congrArg (Data.res ρ.map).map (l.dots_map (ρ.fn k))

theorem pull_res (q : PathOf a b) (N : Net b c.corners) :
    ((N.pull q).res ρ).dots = ((N.res ρ).pull (bpath ρ.map q)).dots :=
  Dots.ext' rfl (fun _ => rfl) (fun _ => Tm.trans_subst _ _ _ _ _ _ _)
    fun _ _ => Data.res_push ρ.map q _

/-- Data that are equal at two copies of the corners. -/
theorem Link.dots_congr {K : Type} {Δ : World S X.rel} {a a' : PointOf Δ .base} {N N' : Net a K}
    {M M' : Net a' K} {l : Link N N'} {m : Link M M'} (h : N.dots = M.dots) (h' : N'.dots = M'.dots)
    (e : ∀ k, HEq (l.arr k) (m.arr k)) : l.dots = m.dots :=
  Link.dots_eq (l.dots_start.trans h) (l.dots_end.trans h') fun k =>
    (heq_of_eq (l.dots_map k)).trans (e k)

theorem pull_dots_congr {K : Type} {Δ : World S X.rel} {a a' b b' : PointOf Δ .base}
    {q : PathOf a b} {q' : PathOf a' b'} {N : Net b K} {N' : Net b' K} (ha : a.1 = a'.1)
    (hq : q.1 = q'.1) (hN : N.dots = N'.dots) : (N.pull q).dots = (N'.pull q').dots := by
  obtain rfl : a = a' := Subtype.ext ha
  obtain rfl : b = b' := congrArg Dots.pt hN
  obtain rfl : q = q' := Subtype.ext hq
  rw [dots_injective hN]

theorem unit_res (N : Net a c.corners) :
    ((unitLink N).res ρ).dots = (unitLink (N.res ρ)).dots := by
  refine Link.dots_congr rfl (pull_res ρ _ N) fun k => ?_
  have h := Cell.comp_res (p := .one a) (s := (N.obj (ρ.fn k)).arrow) ρ.map rfl rfl
  refine (Data.res_ofCell ρ.map _ rfl h).trans (heq_of_eq (congrArg _ ?_))
  refine (Cell.res_inv ρ.map h rfl (Cell.lunit _)).trans ?_
  exact congrArg (fun η => CategoryTheory.inv η) (Cell.res_lunit ρ.map rfl h)

theorem cell_res {q q' : PathOf a b} (t : q ⟶ q') (N : Net b c.corners) :
    ((cellLink t N).res ρ).dots = (cellLink (q := bpath ρ.map q) (q' := bpath ρ.map q')
      (Cell.res ρ.map rfl rfl t) (N.res ρ)).dots := by
  refine Link.dots_congr (pull_res ρ _ N) (pull_res ρ _ N) fun k => ?_
  have h := Cell.comp_res (p := q) (s := (N.obj (ρ.fn k)).arrow) ρ.map rfl rfl
  have h' := Cell.comp_res (p := q') (s := (N.obj (ρ.fn k)).arrow) ρ.map rfl rfl
  exact (Data.res_ofCell ρ.map _ h h').trans (heq_of_eq (congrArg _
    (Cell.res_right ρ.map rfl rfl rfl t)))

theorem assoc_res (p : PathOf a b) (q : PathOf b d) (N : Net d c.corners) :
    ((assocLink p q N).res ρ).dots =
      (assocLink (bpath ρ.map p) (bpath ρ.map q) (N.res ρ)).dots := by
  refine Link.dots_congr ?_ ?_ fun k => ?_
  · refine (pull_res ρ p _).trans (pull_dots_congr rfl rfl (pull_res ρ q N))
  · refine (pull_res ρ (p.comp q) N).trans (pull_dots_congr rfl ?_ rfl)
    exact Tm.trans_subst _ _ _ _ _ _ _
  have h := Cell.comp_res (p := q) (s := (N.obj (ρ.fn k)).arrow) ρ.map rfl rfl
  have h' := Cell.comp_res (p := p) (s := q) ρ.map rfl rfl
  have h₁ := Cell.comp_res (p := p) (s := q.comp (N.obj (ρ.fn k)).arrow) ρ.map rfl h
  have h₂ := Cell.comp_res (p := p.comp q) (s := (N.obj (ρ.fn k)).arrow) ρ.map h' rfl
  refine (Data.res_ofCell ρ.map _ h₁ h₂).trans (heq_of_eq (congrArg _ ?_))
  refine (Cell.res_inv ρ.map h₂ h₁ (Cell.assoc p q _)).trans ?_
  exact congrArg (fun η => CategoryTheory.inv η) (Cell.res_assoc ρ.map rfl rfl rfl h₂ h₁)

end Net

/-! ## The operations on values -/

namespace Value

variable {c c' : Stage S}

/-- Apply a function to the data of a base value. -/
noncomputable def onBase {c₁ : Stage S}
    (F : ∀ b : PointOf c.world .base, Net b c.corners → Value c₁) :
    Value c → Value c₁
  | ⟨.dots, D⟩ => F D.down.pt D.down.net
  | _ => .star

open Classical in
/-- The value `x` of `b`, pulled back along the path `q` from `a` to `b`. -/
noncomputable def pull (a q : Tm S) : Value c → Value c :=
  onBase fun b N => if h : c.world.Has a .base ∧ c.world.Has q (.id .base a b.1) then
    (N.pull (a := ⟨a, h.1⟩) ⟨q, h.2⟩).value else .star

/-- The link from `x` to `x`, pulled back along the trivial path. -/
noncomputable def unit : Value c → Value c.sq := onBase fun _ N => N.unitLink.value

open Classical in
/-- The link from the value `x` of a point `d`, pulled back along a path `q` from `b` to `d` and
then along a path `p` from `a` to `b`, to `x`, pulled back along the composite. -/
noncomputable def assoc (a b p q : Tm S) : Value c → Value c.sq :=
  onBase fun d N => if h : c.world.Has a .base ∧ c.world.Has b .base ∧
      c.world.Has p (.id .base a b) ∧ c.world.Has q (.id .base b d.1) then
    (N.assocLink (a := ⟨a, h.1⟩) (b := ⟨b, h.2.1⟩) ⟨p, h.2.2.1⟩ ⟨q, h.2.2.2⟩).value else .star

open Classical in
/-- The link between the value `x` of `b`, pulled back along two paths from `a` to `b` with a path
`t` between them. -/
noncomputable def recell (a q q' t : Tm S) : Value c → Value c.sq :=
  onBase fun b N => if h : c.world.Has a .base ∧ c.world.Has q (.id .base a b.1) ∧
      c.world.Has q' (.id .base a b.1) ∧ c.world.Has t (.id (.id .base a b.1) q q') then
    (N.cellLink (a := ⟨a, h.1⟩) (q := ⟨q, h.2.1⟩) (q' := ⟨q', h.2.2.1⟩)
      (Cell.mk t h.2.2.2)).value else .star

end Value

namespace Net

variable {c c' : Stage S} {a b d : PointOf c.world .base} (ρ : Map c' c)

theorem pull_value (q : PathOf a b) (N : Net b c.corners) :
    N.value.pull a.1 q.1 = (N.pull q).value :=
  dif_pos (c := c.world.Has a.1 .base ∧ c.world.Has q.1 (.id .base a.1 b.1)) ⟨a.2, q.2⟩

theorem assoc_value (p : PathOf a b) (q : PathOf b d) (N : Net d c.corners) :
    N.value.assoc a.1 b.1 p.1 q.1 = (N.assocLink p q).value :=
  dif_pos (c := c.world.Has a.1 .base ∧ c.world.Has b.1 .base ∧
    c.world.Has p.1 (.id .base a.1 b.1) ∧ c.world.Has q.1 (.id .base b.1 d.1)) ⟨a.2, b.2, p.2, q.2⟩

theorem recell_value {q q' : PathOf a b} {t : Tm S}
    (h : c.world.Has t (.id (.id .base a.1 b.1) q.1 q'.1)) (N : Net b c.corners) :
    N.value.recell a.1 q.1 q'.1 t = (N.cellLink (Cell.mk t h)).value :=
  dif_pos (c := c.world.Has a.1 .base ∧ c.world.Has q.1 (.id .base a.1 b.1) ∧
    c.world.Has q'.1 (.id .base a.1 b.1) ∧ c.world.Has t (.id (.id .base a.1 b.1) q.1 q'.1))
      ⟨a.2, q.2, q'.2, h⟩

theorem unit_value (N : Net a c.corners) : N.value.unit = N.unitLink.value := rfl

end Net
end ComputationalPaths.DependentPath
