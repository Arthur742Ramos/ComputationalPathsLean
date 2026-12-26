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

/-! ## Restriction of data and links -/

namespace Net

variable {c c' : Stage S} {a b d : PointOf c.world .base} (ρ : Map c' c)

/-- Restriction of data along a map of stages. -/
noncomputable def res (N : Net a c.corners) : Net (bpt ρ.map a) c'.corners where
  obj k := (Spot.res rfl).obj (N.obj (ρ.fn k))
  map k l := (Spot.res rfl).map (N.map (ρ.fn k) (ρ.fn l))
  map_comp k l n := by rw [← Functor.map_comp, N.map_comp]

theorem value_res (N : Net a c.corners) : N.value.res ρ = (N.res ρ).value := rfl

/-- Restriction of a link along a map of stages. -/
noncomputable def Link.res {N N' : Net a c.corners} (l : Link N N') :
    Link (N.res ρ) (N'.res ρ) where
  arr k := (Spot.res rfl).map (l.arr (ρ.fn k))
  nat k n := by
    change (Spot.res rfl).map _ ≫ _ = _ ≫ (Spot.res rfl).map _
    rw [← Functor.map_comp, ← Functor.map_comp, l.nat]

theorem Link.value_res {N N' : Net a c.corners} (l : Link N N') :
    l.value.res ρ.sq = (l.res ρ).value := by
  refine congrArg Value.dots (Link.dots_eq ?_ ?_ fun k => heq_of_eq ?_)
  · exact congrArg (fun D => (Corners.res ρ.map D).along ρ.fn) l.dots_start
  · exact congrArg (fun D => (Corners.res ρ.map D).along ρ.fn) l.dots_end
  · exact congrArg (Spot.res rfl).map (l.dots_map (ρ.fn k))

theorem pull_res (q : PathOf a b) (N : Net b c.corners) :
    ((N.pull q).res ρ).dots = ((N.res ρ).pull (bpath ρ.map q)).dots :=
  Corners.ext' rfl (fun _ => heq_of_eq (Spot.push_res_obj rfl rfl rfl _))
    fun _ _ => Spot.push_res rfl rfl rfl _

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
  obtain rfl : b = b' := congrArg Corners.pt hN
  obtain rfl : q = q' := Subtype.ext hq
  rw [dots_injective hN]

theorem unit_res (N : Net a c.corners) :
    ((unitLink N).res ρ).dots = (unitLink (N.res ρ)).dots :=
  Link.dots_congr rfl (pull_res ρ _ N) fun k => Spot.unit_res rfl (N.obj (ρ.fn k))

theorem cell_res {q q' : PathOf a b} (t : q ⟶ q') (N : Net b c.corners) :
    ((cellLink t N).res ρ).dots = (cellLink (q := bpath ρ.map q) (q' := bpath ρ.map q')
      (Cell.res ρ.map rfl rfl t) (N.res ρ)).dots :=
  Link.dots_congr (pull_res ρ _ N) (pull_res ρ _ N) fun k =>
    Spot.cell_res rfl rfl rfl rfl t (N.obj (ρ.fn k))

theorem assoc_res (p : PathOf a b) (q : PathOf b d) (N : Net d c.corners) :
    ((assocLink p q N).res ρ).dots =
      (assocLink (bpath ρ.map p) (bpath ρ.map q) (N.res ρ)).dots := by
  refine Link.dots_congr ?_ ?_ fun k => Spot.assoc_res rfl rfl rfl rfl rfl (N.obj (ρ.fn k))
  · refine (pull_res ρ p _).trans (pull_dots_congr rfl rfl (pull_res ρ q N))
  · refine (pull_res ρ (p.comp q) N).trans (pull_dots_congr rfl ?_ rfl)
    exact Tm.trans_subst _ _ _ _ _ _ _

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
