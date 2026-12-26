/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PullValue
import ComputationalPaths.Path.TypeTheory.DependentPath.ValueInduction

/-!
# Reading the value of a path of the base

The value of a path `q` from `a` to `b` is a link from the value `x` of `a`, moved along `q`, to the
value `y` of `b`.  Moving uses a formula that is not needed any more: this file turns such a link
into a link from `x` to `y`, pulled back along `q`.

* `HasEta h x Y κ H`: over the path variable `q`, the link `H` goes from `x` to the moved `x`,
  pulled back along `q`.  It is determined by its restriction to the start of the path.
* `readVal a b q x z`: the link from `x` to `y` pulled back along `q`, for the value `z` of `q`.
* `exists_read`: this is composition with an arrow, after pulling back.  So `z` can be recovered
  from its reading (`readVal_injective`), and every link is a reading (`exists_readVal_eq`).
* `readVal_res`: readings commute with restriction.
* `readVal_refl`: the reading of `refl a` is the unit link.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex CategoryTheory
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S} {a b q : Tm S}
  {x y : Value c} {z : Value c.sq}

/-- A right value of a point of the base consists of data of this point. -/
theorem Net.of_right (hx : Code.base.Rt c (.id c) a x) :
    ∃ (a' : PointOf c.world .base) (N : Net a' c.corners), a = a'.1 ∧ x = N.value := by
  obtain ⟨D, rfl, rfl⟩ := hx
  exact ⟨D.pt, D.net, rfl, rfl⟩

theorem Net.right {a : PointOf c.world .base} (N : Net a c.corners) :
    Code.base.Rt c (.id c) a.1 N.value := ⟨_, rfl, rfl⟩

theorem Net.Link.right {a : PointOf c.world .base} {N N' : Net a c.corners} (l : Link N N') :
    Code.base.Rt c.sq (.id _) a.1 l.value := ⟨_, rfl, rfl⟩

theorem Net.of_right_at {a : PointOf c.world .base} (hx : Code.base.Rt c (.id c) a.1 x) :
    ∃ N : Net a c.corners, x = N.value := by
  obtain ⟨a', N, h, e⟩ := of_right hx
  obtain rfl := Subtype.ext h
  exact ⟨N, e⟩

/-- A pulled back link. -/
theorem Net.Link.pull_value {a b : PointOf c.world .base} {N N' : Net b c.corners} (q : PathOf a b)
    (l : Link N N') : l.value.pull a.1 q.1 = (l.pull q).value := by
  refine (Net.pull_value (c := c.sq) q l.dots.net).trans (congrArg Value.dots ?_)
  refine dots_eq ?_ ?_ fun k => heq_of_eq ?_
  · exact pull_dots_congr (K := c.corners) rfl rfl (N := (l.dots.along fun k => (k, false)).net)
      l.dots_start
  · exact pull_dots_congr (K := c.corners) rfl rfl (N := (l.dots.along fun k => (k, true)).net)
      l.dots_end
  · exact congrArg (Spot.push q).map (l.dots_map k)

/-- Pulling back commutes with restriction. -/
theorem Value.pull_res (hx : Code.base.Rt c (.id c) b x) (hq : c.world.Has q (.id .base a b))
    (ρ : Map c' c) : (x.pull a q).res ρ = (x.res ρ).pull (a.subst ρ.sub) (q.subst ρ.sub) := by
  obtain ⟨b, N, rfl, rfl⟩ := Net.of_right hx
  let a' : PointOf c.world .base := ⟨a, hq.regular.2.id_inv.2.1⟩
  let q' : PathOf a' b := ⟨q, hq⟩
  refine (congrArg (Value.res · ρ) (Net.pull_value q' N)).trans ?_
  exact (congrArg Value.dots (Net.pull_res ρ q' N)).trans (Net.pull_value (bpath ρ.map q') _).symm

/-- The value of `b`, pulled back along a path from `a` to `b`, is right for `a`. -/
theorem Value.pull_right (hx : Code.base.Rt c (.id c) b x) (hq : c.world.Has q (.id .base a b)) :
    Code.base.Rt c (.id c) a (x.pull a q) := by
  obtain ⟨b, N, rfl, rfl⟩ := Net.of_right hx
  let a' : PointOf c.world .base := ⟨a, hq.regular.2.id_inv.2.1⟩
  let q' : PathOf a' b := ⟨q, hq⟩
  exact (Net.pull_value q' N).symm ▸ (N.pull q').right

theorem Value.unit_res (hx : Code.base.Rt c (.id c) a x) (ρ : Map c' c) :
    x.unit.res ρ.sq = (x.res ρ).unit := by
  obtain ⟨a, N, rfl, rfl⟩ := Net.of_right hx
  exact (Net.Link.value_res ρ _).trans (congrArg Value.dots (Net.unit_res ρ N))

section Composite

variable {x y : Value c.sq} (hx : (Code.base : Code c.sq).Rt _ (.id _) a x)
  (hy : (Code.base : Code c.sq).Rt _ (.id _) a y) (h : x.res (c.side true) = y.res (c.side false))
include hx hy h

/-- The composite of two links between data of a point is right. -/
theorem Value.compAt_right : (Code.base : Code c.sq).Rt _ (.id _) a (x.compAt a y) :=
  Code.Good.link_right (T := (.base : Code c)) trivial hx hy h

theorem Value.compAt_start : (x.compAt a y).res (c.side false) = x.res (c.side false) :=
  Code.Good.link_start (T := (.base : Code c)) trivial hx hy h

theorem Value.compAt_end : (x.compAt a y).res (c.side true) = y.res (c.side true) :=
  Code.Good.link_end (T := (.base : Code c)) trivial hx hy h

/-- Composition commutes with restriction. -/
theorem Value.compAt_res (ρ : Map c' c) :
    (x.compAt a y).res ρ.sq = (x.res ρ.sq).compAt (a.subst ρ.sub) (y.res ρ.sq) :=
  (Code.Good.link_res (T := (.base : Code c)) trivial hx hy h ρ).symm

end Composite

/-- Over the path variable, the link from `x` to the moved `x`, pulled back along the path. -/
structure HasEta (h : c.world.Has a .base) (x : Value c) (Y : Value (c.path h)) (κ : Value c.sq)
    (H : Value (c.path h).sq) : Prop where
  /-- `Y` is the moved value. -/
  lift : IsRefl h .base x Y κ
  /-- The link is right. -/
  right : (Code.base : Code (c.path h).sq).Rt _ (.id _) a.wk.wk H
  /-- The link starts at `x`. -/
  start : H.res ((c.path h).side false) = x.res (c.back h)
  /-- It ends at `Y`, pulled back along the path. -/
  «end» : H.res ((c.path h).side true) = Y.pull a.wk.wk (.var 0)
  /-- At the start of the path it is the unit link, up to the link `κ`. -/
  base : H.res (c.base h).sq = x.unit.compAt a (κ.flip.pull a (.refl a))

namespace HasEta

variable {h : c.world.Has a .base} {Y Y' : Value (c.path h)} {κ κ' : Value c.sq}
  {H H' : Value (c.path h).sq}

theorem unique (K : HasEta h x Y κ H) (K' : HasEta h x Y' κ' H') : Y = Y' ∧ κ = κ' ∧ H = H' := by
  obtain ⟨rfl, rfl⟩ := K.lift.unique (T := (.base : Code c)) trivial K'.lift
  refine ⟨rfl, rfl, Code.Nice.link_ext h (.refl h.regular.2 h)
    (E := .base) (Code.Good.nice trivial) K.right K'.right (K.base.trans K'.base.symm) ?_⟩
  rintro (_ | _)
  · exact K.start.trans K'.start.symm
  · exact K.end.trans K'.end.symm

/-- The value `κ` as a link. -/
theorem _root_.ComputationalPaths.DependentPath.IsRefl.net {a : PointOf c.world .base}
    {Y : Value (c.path a.2)} {N : Net a c.corners} (I : IsRefl a.2 .base N.value Y κ) :
    ∃ (M : Net a c.corners) (l : Net.Link M N), κ = l.value ∧ Y.res (c.base a.2) = M.value := by
  obtain ⟨M, eM⟩ := Net.of_right_at (a := a) (x := Y.res (c.base a.2))
    (Code.Good.res_right (T := (.base : Code (c.path a.2))) trivial I.right (c.base a.2))
  obtain ⟨l, rfl⟩ := Net.exists_link_value (N := M) (N' := N) (I.start.trans eM) I.end
  exact ⟨M, l, rfl, eM⟩

/-- The unit link after the link `κ`. -/
theorem base_link {a : PointOf c.world .base} {N M : Net a c.corners} (l : Net.Link M N) :
    N.value.unit.compAt a.1 (l.value.flip.pull a.1 (.refl a.1)) =
      (N.unitLink.comp (l.inv.pull (.one a))).value := by
  rw [Net.Link.value_flip]
  exact (congrArg _ (Net.Link.pull_value (.one a) l.inv)).trans (Net.Link.value_comp _ _)

theorem «exists» {a : PointOf c.world .base} (N : Net a c.corners) :
    ∃ Y κ H, HasEta a.2 N.value Y κ H := by
  obtain ⟨Y, κ, I⟩ := IsRefl.exists (h := a.2) (T := .base) trivial rfl N.right
  obtain ⟨M, l, rfl, eM⟩ := I.net
  have hp : (c.path a.2).world.Has (.var 0) (.id .base a.1.wk.wk (.var 1)) := World.Hom.path_ok a.2
  have hW : Code.base.Rt (c.path a.2) (.id _) a.1.wk.wk (N.value.res (c.back a.2)) := by
    have := Code.Good.res_right (T := (.base : Code c)) trivial N.right (c.back a.2)
    rwa [show a.1.subst (c.back a.2).sub = _ from World.Hom.subst_back _ a.2] at this
  obtain ⟨v, V, ev, rfl⟩ := Net.of_right (c := c.path a.2) I.right
  let a' : PointOf (c.path a.2).world .base := ⟨a.1.wk.wk, hp.regular.2.id_inv.2.1⟩
  let q' : PathOf a' v := ⟨.var 0, ev ▸ hp⟩
  have eV : V.value.pull a.1.wk.wk (.var 0) = (V.pull q').value := Net.pull_value q' V
  have ea : a.1.wk.wk.subst (c.at a.2 (.refl a.2.regular.2 a.2)).sub = a.1 := Exp.wk_wk_inst₂ _ _ _
  obtain ⟨H, rH, h₀, h₁, h₂⟩ := Code.Nice.full_link a.2 (.refl a.2.regular.2 a.2)
    (E := (.base : Code (c.path a.2).sq)) (Code.Good.nice trivial) (u := a.1.wk.wk)
    (W := N.value.res (c.back a.2))
    (W' := V.value.pull a.1.wk.wk (.var 0))
    (r := N.value.unit.compAt a.1 (l.value.flip.pull a.1 (.refl a.1)))
    hW (by rw [eV]; exact (V.pull q').right) (by
      rw [Exp.wk_wk_inst₂, base_link]; exact Net.Link.right _) (by
      rw [base_link, Net.Link.value_side, Value.res_res]
      exact (Value.res_id _).symm) (by
      rw [base_link, Net.Link.value_side]
      refine Eq.trans ?_ (Value.pull_res (c := c.path a.2) I.right hp (c.at a.2 _)).symm
      rw [ea]
      exact (Net.pull_value (.one a) M).symm.trans (congrArg (Value.pull a.1 (.refl a.1)) eM.symm))
  exact ⟨_, _, H, I, rH, h₀, h₁, h₂⟩

private theorem base_res {a : PointOf c.world .base} {Y : Value (c.path a.2)} {N : Net a c.corners}
    (I : IsRefl a.2 .base N.value Y κ) (ρ : Map c' c) :
    (N.value.unit.compAt a.1 (κ.flip.pull a.1 (.refl a.1))).res ρ.sq = (N.value.res ρ).unit.compAt
      (a.1.subst ρ.sub)
      ((κ.res ρ.sq).flip.pull (a.1.subst ρ.sub) (.refl (a.1.subst ρ.sub))) := by
  obtain ⟨M, l, rfl, -⟩ := I.net
  have e : (N.value.unit).res (c.side true) =
      (l.value.flip.pull a.1 (.refl a.1)).res (c.side false) := by
    rw [Net.Link.value_flip, show l.inv.value.pull a.1 (.refl a.1) = _ from
      Net.Link.pull_value (.one a) l.inv, Net.Link.value_side]
    exact Net.Link.value_side _ true
  have r : (Code.base : Code c.sq).Rt _ (.id _) a.1 (l.value.flip.pull a.1 (.refl a.1)) := by
    rw [Net.Link.value_flip]
    exact (Net.Link.pull_value (.one a) l.inv).symm ▸ (l.inv.pull (.one a)).right
  refine (Value.compAt_res (x := N.value.unit) N.unitLink.right r e ρ).trans ?_
  rw [Value.unit_res N.right, Value.flip_res,
    Net.Link.value_flip]
  exact congrArg _ (Value.pull_res (c := c.sq) l.inv.right a.2.refl₁ ρ.sq)

theorem res (hx : Code.base.Rt c (.id c) a x) (K : HasEta h x Y κ H) (ρ : Map c' c) :
    HasEta (h.sub ρ.map) (x.res ρ) (Y.res (Stage.over h ρ)) (κ.res ρ.sq)
      (H.res (Stage.over h ρ).sq) where
  lift := K.lift.res (T := (.base : Code c)) trivial ρ
  right := by
    have := Code.Good.res_right (T := (.base : Code (c.path h).sq)) trivial K.right
      (Stage.over h ρ).sq
    rwa [show a.wk.wk.subst (Stage.over h ρ).sq.sub = _ from
      (congrArg (Exp.subst _) (Stage.over_sub h ρ)).trans (by rw [wk_subst_lift, wk_subst_lift])]
      at this
  start := (Value.res_res H _ _).trans ((congrArg H.res (Stage.side_comp (Stage.over h ρ)
    false)).trans ((Value.res_res H _ _).symm.trans ((congrArg (Value.res · (Stage.over h ρ))
      K.start).trans ((Value.res_res x _ _).trans
      ((congrArg x.res (Stage.back_over h ρ)).trans (Value.res_res x ρ _).symm)))))
  «end» := by
    refine (Value.res_res H _ _).trans ((congrArg H.res (Stage.side_comp (Stage.over h ρ)
      true)).trans ((Value.res_res H _ _).symm.trans ((congrArg (Value.res · (Stage.over h ρ))
        K.end).trans ?_)))
    refine (Value.pull_res (c := c.path h) K.lift.right (World.Hom.path_ok h) _).trans ?_
    refine congrArg₂ (fun s t => Value.pull s t (Y.res (Stage.over h ρ))) ?_ ?_
    · rw [Stage.over_sub, wk_subst_lift, wk_subst_lift]
    · rw [Stage.over_sub]; rfl
  base := by
    refine (Value.res_res H _ _).trans ((congrArg (fun τ : Map c' (c.path h) => H.res τ.sq)
      (Stage.over_base h ρ)).trans ((Value.res_res H _ _).symm.trans ((congrArg (Value.res · ρ.sq)
        K.base).trans ?_)))
    obtain ⟨a, N, rfl, rfl⟩ := Net.of_right hx
    exact base_res K.lift ρ

end HasEta

/-- The link at a path is right. -/
theorem HasEta.at_right {h : c.world.Has a .base} {Y : Value (c.path h)} {κ : Value c.sq}
    {H : Value (c.path h).sq} (K : HasEta h x Y κ H) (hq : c.world.Has q (.id .base a b)) :
    (Code.base : Code c.sq).Rt _ (.id _) a (H.res (c.at h hq).sq) := by
  have := Code.Good.res_right (T := (.base : Code (c.path h).sq)) trivial K.right (c.at h hq).sq
  rwa [show a.wk.wk.subst (c.at h hq).sq.sub = a from Exp.wk_wk_inst₂ _ _ _] at this

/-- The link from `x` to `y`, pulled back along the path `q` from `a` to `b`, for the value `z` of
`q`. -/
noncomputable def readVal (a b q : Tm S) (x : Value c) (z : Value c.sq) : Value c.sq :=
  Value.the fun r => ∃ (h : c.world.Has a .base) (hq : c.world.Has q (.id .base a b))
    (Y : Value (c.path h)) (κ : Value c.sq) (H : Value (c.path h).sq), HasEta h x Y κ H ∧
      r = (H.res (c.at h hq).sq).compAt a (z.pull a q)

theorem HasEta.readVal_eq {h : c.world.Has a .base} {Y : Value (c.path h)} {κ : Value c.sq}
    {H : Value (c.path h).sq} (K : HasEta h x Y κ H) (hq : c.world.Has q (.id .base a b)) :
    readVal a b q x z = (H.res (c.at h hq).sq).compAt a (z.pull a q) := by
  refine Value.the_eq ⟨h, hq, Y, κ, H, K, rfl⟩ ?_
  rintro _ ⟨_, _, Y', κ', H', K', rfl⟩
  obtain ⟨-, -, rfl⟩ := K.unique K'
  rfl

/-- **Reading a path value is composition with an arrow**, after pulling back. -/
theorem exists_read {a b : PointOf c.world .base} (N : Net a c.corners) (q : PathOf a b) :
    ∃ (Y : Net b c.corners) (e : Net.Link N (Y.pull q)),
      Code.base.Mv a.1 b.1 q.1 N.value Y.value ∧ ∀ {M : Net b c.corners} (l : Net.Link Y M),
        readVal a.1 b.1 q.1 N.value l.value = (e.comp (l.pull q)).value := by
  obtain ⟨Y, κ, H, K⟩ := HasEta.exists N
  have m := K.lift.mv (T := (.base : Code c)) rfl q.2
  obtain ⟨V, eV⟩ : ∃ V : Net b c.corners, Y.res (c.at a.2 q.2) = V.value := Net.of_right_at
    (Code.Good.res_right (T := (.base : Code (c.path a.2))) trivial K.lift.right (c.at a.2 q.2))
  have h₀ : (H.res (c.at a.2 q.2).sq).res (c.side false) = N.value := by
    rw [Value.res_res, Stage.side_comp, ← Value.res_res, K.start, Value.res_res]
    exact Value.res_id _
  have h₁ : (H.res (c.at a.2 q.2).sq).res (c.side true) = (V.pull q).value := by
    rw [Value.res_res, Stage.side_comp, ← Value.res_res, K.end]
    refine (Value.pull_res (c := c.path a.2) K.lift.right (World.Hom.path_ok a.2) _).trans ?_
    rw [show a.1.wk.wk.subst (c.at a.2 q.2).sub = a.1 from Exp.wk_wk_inst₂ _ _ _, eV]
    exact Net.pull_value q V
  obtain ⟨e, he⟩ := Net.exists_link_value h₀ h₁
  refine ⟨V, e, eV ▸ m, fun l => ?_⟩
  rw [K.readVal_eq q.2, he, Net.Link.pull_value, Net.Link.value_comp]

/-- Readings commute with restriction. -/
theorem readVal_res {a b : PointOf c.world .base} (N : Net a c.corners) (q : PathOf a b)
    (hz : (Code.id .base a.1 b.1 N.value y).Rt c (.id c) q.1 (.path z)) (ρ : Map c' c) :
    readVal (a.1.subst ρ.sub) (b.1.subst ρ.sub) (q.1.subst ρ.sub) (N.value.res ρ) (z.res ρ.sq) =
      (readVal a.1 b.1 q.1 N.value z).res ρ.sq := by
  obtain ⟨Y, κ, H, K⟩ := HasEta.exists N
  obtain ⟨-, z', e, r, e', m⟩ := Code.right_id.1 hz
  obtain rfl := Value.path.inj e
  have e₁ : (H.res (c.at a.2 q.2).sq).res (c.side true) = (z.pull a.1 q.1).res (c.side false) := by
    rw [Value.res_res, Stage.side_comp, ← Value.res_res, K.end]
    refine (Value.pull_res (c := c.path a.2) K.lift.right (World.Hom.path_ok a.2) _).trans ?_
    rw [show a.1.wk.wk.subst (c.at a.2 q.2).sub = a.1 from Exp.wk_wk_inst₂ _ _ _]
    refine Eq.trans ?_ (Value.pull_res (c := c.sq) r q.2 (c.side false)).symm
    rw [Stage.sub_side, Exp.subst_var, Exp.subst_var]
    exact congrArg (Value.pull a.1 q.1) (Code.Good.mv_unique (T := (.base : Code c)) trivial
      (K.lift.mv (T := (.base : Code c)) rfl q.2) m)
  rw [K.readVal_eq q.2, Value.compAt_res (K.at_right q.2) (Value.pull_right (c := c.sq) r q.2) e₁,
    (K.res N.right ρ).readVal_eq (q.2.sub' ρ.map)]
  congr 1
  · refine (Value.res_res H _ _).trans (Eq.trans ?_ (Value.res_res H _ _).symm)
    exact congrArg (fun τ : Map c' (c.path a.2) => H.res τ.sq) (Stage.over_at a.2 q.2 ρ)
  · exact (Value.pull_res (c := c.sq) r q.2 ρ.sq).symm

/-- **The reading of `refl a` is the unit link.** -/
theorem readVal_refl {a : PointOf c.world .base} (N : Net a c.corners) :
    readVal a.1 a.1 (.refl a.1) N.value (reflVal .base a.1 N.value).link = N.unitLink.value := by
  obtain ⟨Y, κ, H, K⟩ := HasEta.exists N
  obtain ⟨M, l, rfl, -⟩ := K.lift.net
  rw [reflVal_eq (T := (.base : Code c)) (h := a.2) trivial rfl K.lift, Value.link_path,
    K.readVal_eq a.2.refl₁,
    show (H.res (c.at a.2 a.2.refl₁).sq) = _ from K.base, HasEta.base_link]
  refine (congrArg _ (Net.Link.pull_value (.one a) l)).trans ?_
  rw [Net.Link.value_comp, Net.Link.comp_assoc, ← Net.Link.pull_comp, Net.Link.inv_comp,
    Net.Link.pull_refl, Net.Link.comp_refl]

section Link

variable {a b : PointOf c.world .base} {N : Net a c.corners} {M : Net b c.corners} {q : PathOf a b}

/-- The reading of a right value is a link. -/
theorem exists_readVal (hz : (Code.id .base a.1 b.1 N.value M.value).Rt c (.id c) q.1 (.path z)) :
    ∃ r : Net.Link N (M.pull q), readVal a.1 b.1 q.1 N.value z = r.value := by
  obtain ⟨Y, e, m, h⟩ := exists_read N q
  obtain ⟨-, z', e₁, r, e', m'⟩ := Code.right_id.1 hz
  obtain rfl := Value.path.inj e₁
  obtain ⟨l, rfl⟩ := Net.exists_link_value
    (Code.Good.mv_unique (T := (.base : Code c)) trivial m' m) e'
  exact ⟨_, h l⟩

/-- **A right value is determined by its reading.** -/
theorem readVal_injective {z' : Value c.sq}
    (hz : (Code.id .base a.1 b.1 N.value M.value).Rt c (.id c) q.1 (.path z))
    (hz' : (Code.id .base a.1 b.1 N.value M.value).Rt c (.id c) q.1 (.path z'))
    (h : readVal a.1 b.1 q.1 N.value z = readVal a.1 b.1 q.1 N.value z') : z = z' := by
  obtain ⟨Y, e, m, k⟩ := exists_read N q
  obtain ⟨-, _, e₁, r, e₂, m₁⟩ := Code.right_id.1 hz
  obtain ⟨-, _, e₁', r', e₂', m₁'⟩ := Code.right_id.1 hz'
  obtain rfl := Value.path.inj e₁
  obtain rfl := Value.path.inj e₁'
  obtain ⟨l, rfl⟩ := Net.exists_link_value
    (Code.Good.mv_unique (T := (.base : Code c)) trivial m₁ m) e₂
  obtain ⟨l', rfl⟩ := Net.exists_link_value
    (Code.Good.mv_unique (T := (.base : Code c)) trivial m₁' m) e₂'
  rw [k, k] at h
  have := Net.Link.value_injective h
  rw [Net.pull_injective q (Net.Link.comp_left_cancel this)]

/-- **Every link is a reading.** -/
theorem exists_readVal_eq (r : Net.Link N (M.pull q)) : ∃ z,
    (Code.id .base a.1 b.1 N.value M.value).Rt c (.id c) q.1 (.path z) ∧
      readVal a.1 b.1 q.1 N.value z = r.value := by
  obtain ⟨Y, e, m, k⟩ := exists_read N q
  obtain ⟨l, hl⟩ := Net.exists_pull q (e.inv.comp r)
  refine ⟨l.value, Code.right_id.2 ⟨q.2, _, rfl, l.right, l.value_side true, ?_⟩, ?_⟩
  · rw [Net.Link.value_side]; exact m
  · rw [k, hl, ← Net.Link.comp_assoc]
    congr 1
    refine (congrArg (Net.Link.comp · r) ?_).trans r.refl_comp
    exact Net.Link.ext (funext fun _ => CategoryTheory.IsIso.hom_inv_id _)

end Link

end ComputationalPaths.DependentPath
