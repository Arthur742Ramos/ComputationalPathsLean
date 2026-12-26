/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.InductionData

/-!
# Types with a code have rigid values

A type with a code in the universe (`Exp.HasCode`) is a set at the level of values: two links
between right values of the same term are equal if they agree at one side (`Code.Rigid`,
`Code.Good.rigid`).  So for these types

* a right value is given by its restriction to one corner (`Rigid.ext_dot`, `Rigid.exists_dot`),
* a right value over a path is given by its restriction to one end (`Rigid.path_ext`,
  `Rigid.path_exists`),
* every right link is constant (`Rigid.link_eq`), and
* connected paths move values in the same way (`Rigid.mv_congr`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' c'' : Stage S}

namespace Code

/-- Two links between right values of the same term are equal if they agree at one side. -/
def Rigid (T : Code c) : Prop := ∀ ⦃c' : Stage S⦄ (ρ : Map c'.sq c) (e : Bool) ⦃t : Tm S⦄
  ⦃x y : Value c'.sq⦄, T.Rt c'.sq ρ t x → T.Rt c'.sq ρ t y →
    x.res (c'.side e) = y.res (c'.side e) → x = y

theorem Rigid.res {T : Code c} (hT : T.Rigid) (ρ : Map c' c) : (T.res ρ).Rigid := by
  intro c'' τ e t x y hx hy h
  rw [rt_res] at hx hy
  exact hT _ e hx hy h

/-- One half of the step for functions. -/
theorem rigid_app {A : Code c} {B₀ : Ty S} {B} (hT : (Code.pi A B₀ B).Good)
    (hB : ∀ (c' : Stage S) (ρ : Map c' c) t x, A.Rt c' ρ t x → (B c' ρ t x).Rigid)
    {ρ : Map c'.sq c} (e : Bool) {f : Tm S} {x y : Value c'.sq}
    (hx : (Code.pi A B₀ B).Rt c'.sq ρ f x) (hy : (Code.pi A B₀ B).Rt c'.sq ρ f y)
    (h : x.res (c'.side e) = y.res (c'.side e)) {τ : Map c'' c'.sq} {a : Tm S} {v w : Value c''}
    (H : x.App c'' τ a v w) : y.App c'' τ a v w := by
  let σ : Map c'' c' := c'.pr.comp τ
  have em : σ.sq.comp (Stage.mix τ) = τ := Stage.sq_mix τ
  have hv : A.Rt c'' (ρ.comp τ) a v := hx.arg H
  obtain ⟨v', hv', ev, -⟩ := (hT.1.nice.res (ρ.comp σ.sq)).pick_exists
    (fun k => (τ.fn k).2) (t := a) (x := v) (by
      rw [res_res, Map.assoc]
      rw [show σ.sq.comp (c''.pick fun k => (τ.fn k).2) = τ from em, rt_res_id]; exact hv)
  rw [rt_res_id] at hv'
  obtain ⟨w₁, h₁, r₁⟩ := hx.exists (ρ := σ.sq) hv'
  obtain ⟨w₂, h₂, r₂⟩ := hy.exists (ρ := σ.sq) hv'
  have e₁ := hx.res h₁ (c''.side e)
  have e₂ := hy.res h₂ (c''.side e)
  rw [Stage.side_comp, Stage.sub_side, Exp.subst_var, ← Value.app_res] at e₁ e₂
  rw [h] at e₁
  rw [Value.app_res] at e₁ e₂
  have ew : w₁ = w₂ := hB _ _ _ _ hv' (.id _) e r₁ r₂ (hy.unique e₁ e₂)
  subst ew
  have m₁ := hx.res h₁ (Stage.mix τ)
  have m₂ := hy.res h₂ (Stage.mix τ)
  rw [em, show (Stage.mix τ).sub = (.var : Nat → Tm S) from rfl, Exp.subst_var,
    show v'.res (Stage.mix τ) = v from ev] at m₁ m₂
  rwa [hx.unique H m₁]

/-- **Types with a code have rigid values.** -/
theorem Good.rigid {T : Code c} (hT : T.Good) (h : T.ty.HasCode) : T.Rigid := by
  induction T with
  | base => exact h.elim
  | univ => exact h.elim
  | fam F a => intro c' ρ e t x y hx hy _; exact hx.2.trans hy.2.symm
  | el C =>
      intro c' ρ e t x y hx hy h
      exact elt_ext (C := (C.res ρ.map).along ρ.fn) (right_el.2 hx) (right_el.2 hy) e h
  | nat =>
      rintro c' ρ e t _ _ ⟨m, rfl, -⟩ ⟨n, rfl, -⟩ h
      exact congrArg Value.num (Value.num.inj h)
  | sig A B₀ B ih ih' =>
      rintro c' ρ e t _ _ ⟨-, x₁, x₂, rfl, r₁, r₂⟩ ⟨-, y₁, y₂, rfl, s₁, s₂⟩ h'
      obtain rfl := ih hT.1 h.1 ρ e r₁ s₁ (Value.res_pair_inj h').1
      obtain ⟨g, eB, -⟩ := hT.2 _ _ _ _ r₁
      obtain rfl := ih' _ _ _ _ g (by rw [eB]; exact h.2.subst _) (.id _) e r₂ s₂
        (Value.res_pair_inj h').2
      rfl
  | pi A B₀ B ih ih' =>
      intro c' ρ e t x y hx hy h'
      have hB : ∀ (c' : Stage S) (ρ : Map c' _) t x, A.Rt c' ρ t x → (B c' ρ t x).Rigid :=
        fun c' ρ t x hx => by
          obtain ⟨g, eB, -⟩ := hT.2 _ _ _ _ hx
          exact ih' _ _ _ _ g (by rw [eB]; exact h.2.subst _)
      exact Value.fn_ext (IsFn.shape hx) (IsFn.shape hy) fun c'' τ a v w =>
        ⟨rigid_app hT hB e hx hy h', rigid_app hT hB e hy hx h'.symm⟩
  | id A a b u v ih =>
      rintro c' ρ e t _ _ ⟨-, z, rfl, hz, e₁, m⟩ ⟨-, z', rfl, hz', e₁', m'⟩ h'
      have hA := hT.1
      have e₀ : z.res (c'.sq.side false) = z'.res (c'.sq.side false) :=
        (hA.res ρ).mv_unique (a := a.subst ρ.sub) (b := b.subst ρ.sub) (q := t) (x := u.res ρ)
          (by rw [Mv, rel_res, ty_res]; exact m) (by rw [Mv, rel_res, ty_res]; exact m')
      refine congrArg Value.path ((hA.res (ρ.comp c'.sq.pr)).nice.box_ext e
        ((rt_res_id _ _).2 hz) ((rt_res_id _ _).2 hz') ?_ e₀ (e₁.trans e₁'.symm))
      exact Value.path.inj h'

namespace Rigid

/-- The same, for a code over both copies. -/
theorem side_ext {T : Code c.sq} (hT : T.Rigid) {t : Tm S} {x y : Value c.sq} (e : Bool)
    (hx : T.Rt _ (.id _) t x) (hy : T.Rt _ (.id _) t y)
    (h : x.res (c.side e) = y.res (c.side e)) : x = y := hT (.id _) e hx hy h

/-- The corner `k₀` at the start and all corners at the end. -/
abbrev _root_.ComputationalPaths.DependentPath.Stage.fan (c : Stage S) (k₀ : c.corners) :
    Map c.sq c := ⟨.id _, fun x => bif x.2 then x.1 else k₀⟩

/-- All corners, sent to the only corner. -/
abbrev _root_.ComputationalPaths.DependentPath.Stage.toDot (c : Stage S) : Map c (c.on Unit) :=
  ⟨.id _, fun _ => ()⟩

section Corner

variable {T : Code c} (hT : T.Rigid) (hg : T.Good) {t : Tm S} {x y : Value c}
include hT hg

/-- **A right value is determined by its restriction to one corner.** -/
theorem ext_dot (k₀ : c.corners) (hx : T.Rt c (.id c) t x) (hy : T.Rt c (.id c) t y)
    (h : x.res (c.dot k₀) = y.res (c.dot k₀)) : x = y := by
  have e : (c.fan k₀).comp (c.side false) = (c.dot k₀).comp c.toDot := rfl
  have := (hT.res (c.fan k₀)).side_ext false
    (hg.res_var hx (ρ := c.fan k₀) rfl) (hg.res_var hy (ρ := c.fan k₀) rfl)
    (by rw [Value.res_res, Value.res_res, e, ← Value.res_res, ← Value.res_res, h])
  have := congrArg (Value.res · (c.side true)) this
  rwa [Value.res_res, Value.res_res, show (c.fan k₀).comp (c.side true) = .id c from rfl,
    Value.res_id, Value.res_id] at this

/-- **A right value at one corner comes from a right value at all corners.** -/
theorem exists_dot (k₀ : c.corners) {x₀ : Value (c.on Unit)}
    (h₀ : (T.res (c.dot k₀)).Rt _ (.id _) t x₀) :
    ∃ x, T.Rt c (.id c) t x ∧ x.res (c.dot k₀) = x₀ := by
  have e : (c.fan k₀).comp (c.side false) = (c.dot k₀).comp c.toDot := rfl
  have h₁ := (hg.res _).res_var h₀ (ρ := c.toDot) rfl
  obtain ⟨y, hy, ey, -⟩ := (hg.res (c.fan k₀)).ext false (t := t) (x := x₀.res c.toDot)
    (h₁.cast (by rw [res_res, res_res, e]))
  have hy' := (hg.res _).res_var hy (ρ := c.side true) rfl
  rw [res_res, show (c.fan k₀).comp (c.side true) = .id c from rfl, res_id] at hy'
  refine ⟨_, hy', ?_⟩
  let m : Map (c.on Bool) (c.on Unit) := ⟨.id _, fun _ => ()⟩
  have em : (c.fan k₀).comp (c.tooth k₀) = (c.dot k₀).comp m :=
    Map.ext rfl (funext fun e => by cases e <;> rfl)
  have k := (hT.res (c.fan k₀)).res (c.tooth k₀)
  have k' := ext_dot k ((hg.res _).res _) false (x := y.res (c.tooth k₀)) (y := x₀.res m)
    ((hg.res _).res_var hy rfl)
    (((hg.res _).res_var h₀ (ρ := m) rfl).cast (by rw [res_res, em, res_res])) (by
      rw [Value.res_res, Value.res_res]
      have := congrArg (Value.res · (c.dot k₀)) ey
      rw [Value.res_res, Value.res_res] at this
      exact this)
  have := congrArg (Value.res · (c.tip true)) k'
  rw [Value.res_res, Value.res_res, show m.comp (c.tip true) = .id _ from rfl, Value.res_id] at this
  rw [Value.res_res]; exact this

/-- **Every right link is constant.** -/
theorem link_eq {z : Value c.sq} (hz : (T.res c.pr).Rt _ (.id _) t z) (e : Bool) :
    z = (z.res (c.side e)).res c.pr := by
  have h := (hg.res c.pr).res_var hz (ρ := c.side e) rfl
  rw [Code.pr_side] at h
  refine (hT.res c.pr).side_ext e hz (hg.res_var h (ρ := c.pr) rfl) ?_
  rw [Value.res_res (z.res _), Stage.pr_side, Value.res_id]

theorem link_ends {z : Value c.sq} (hz : (T.res c.pr).Rt _ (.id _) t z) :
    z.res (c.side false) = z.res (c.side true) := by
  have := congrArg (Value.res · (c.side false)) (hT.link_eq hg hz true)
  rwa [Value.res_res (z.res _), Stage.pr_side, Value.res_id] at this

end Corner

section Path

variable {A : Ty S} {a b p u : Tm S} {h : c.world.Has a A} (hp : c.world.Has p (.id A a b))
  {T : Code (c.path h)} (hT : T.Rigid) (hg : T.Good)
include hT hg

/-- **A right value over a path is determined by its restriction to one end.** -/
theorem path_ext {x y : Value (c.path h)} (hx : T.Rt _ (.id _) u x) (hy : T.Rt _ (.id _) u y)
    (e : x.res (c.at h hp) = y.res (c.at h hp)) : x = y := by
  have hr := hg.res_right hx ((c.at h hp).comp c.pr)
  obtain ⟨Z, hZ, z₀, z₁, -⟩ := (hg.res (c.path h).pr).nice.full_link h hp (W := x) (W' := y)
    (r := x.res ((c.at h hp).comp c.pr)) (hx.cast (Code.pr_side _ _)) (hy.cast (Code.pr_side _ _))
    (by
      rw [Map.subst_comp, Stage.sub_pr, Exp.subst_var] at hr
      refine hr.cast ?_
      rw [Code.res_res, Stage.pr_at])
    (by rw [Value.res_res, Map.assoc, Stage.pr_side, Map.comp_id])
    (by rw [Value.res_res, Map.assoc, Stage.pr_side, Map.comp_id]; exact e)
  rw [← z₀, ← z₁]; exact hT.link_ends hg hZ

/-- **A right value at an end of a path comes from a right value over the path.** -/
theorem path_exists {x : Value c} (hu : (c.path h).world.Has u T.ty)
    (hx : (T.res (c.at h hp)).Rt c (.id c) (u.subst (inst₂ b p)) x) :
    ∃ y, T.Rt _ (.id _) u y ∧ y.res (c.at h hp) = x := by
  obtain ⟨Y, κ, H⟩ := hg.lift h hp hu hx
  refine ⟨Y, H.rt, H.start.symm.trans (Eq.trans ?_ H.end)⟩
  exact (hT.res (c.at h hp)).link_ends (hg.res _) (H.link.cast (by rw [atEnd, res_res]))

end Path

/-- **Connected paths move values in the same way.** -/
theorem mv_congr {T : Code c} (hT : T.Rigid) (hg : T.Good) {a b p q r : Tm S} {x y y' : Value c}
    (hr : c.world.Has r (.id (.id T.ty a b) p q)) (H : T.Mv a b p x y) (H' : T.Mv a b q x y') :
    y = y' := by
  obtain ⟨h, hp, Y, κ, K, rfl⟩ := mv_iff.1 H
  obtain ⟨_, hq, Y', κ', K', rfl⟩ := mv_iff.1 H'
  obtain ⟨rfl, -⟩ := IsRefl.unique hg (h := h) K K'
  have hv : (c.path hp).world.Has (.var 1)
      (.id (T.ty.subst (c.back hp).sub) (a.subst (c.back hp).sub) (b.subst (c.back hp).sub)) := by
    have := World.Hom.end_ok hp
    rw [← World.Hom.subst_back _ hp] at this; exact this
  let g : Map (c.path hp) (c.path h) :=
    (Stage.over h (c.back hp)).comp ((c.path hp).at (h.sub (c.back hp).map) hv)
  have eg : ∀ {q r : Tm S} (hq : c.world.Has q (.id T.ty a b))
      (hr : c.world.Has r (.id (.id T.ty a b) p q)), g.comp (c.at hp hr) = c.at h hq :=
    fun {q r} hq hr => by
      refine Map.ext (World.Hom.ext (funext fun i => ?_)) rfl
      change (((Stage.over h (c.back hp)).sub i).subst (inst₂ _ _)).subst (inst₂ q r) = inst₂ b q i
      rw [Stage.over_sub]
      rcases i with _ | _ | i
      · rfl
      · change (b.subst (c.back hp).sub).subst _ = b
        rw [show b.subst (c.back hp).sub = b.wk.wk from World.Hom.subst_back b hp,
          Exp.wk_wk_inst₂]
      · rfl
  have eb : (c.back h).comp g = c.back hp := by
    refine Map.ext (World.Hom.ext (funext fun i => ?_)) rfl
    rfl
  have hY : (T.res (c.back hp)).Rt _ (.id _) (b.subst (c.back hp).sub) (Y.res g) := by
    have := (hg.res _).res_right K.rt g
    rw [res_res, eb] at this
    refine this.cast' rfl rfl |> fun k => ?_
    have et : (Exp.var 1 : Tm S).subst g.sub = b.subst (c.back hp).sub := by
      change ((Stage.over h (c.back hp)).sub 1).subst
        ((c.path hp).at (h.sub (c.back hp).map) hv).sub = _
      rw [Stage.over_sub]; rfl
    rwa [et] at k
  have hy : T.Rt c (.id c) b (Y.res (c.at h hp)) := by
    have := (hg.res _).res_right K.rt (c.at h hp)
    rwa [back_at] at this
  have key := (hT.res (c.back hp)).path_ext (.refl hp.regular.2 hp) (hg.res _) hY
    (hg.res_right hy (c.back hp)) (by
      rw [Value.res_res, eg hp, Value.res_res, Stage.back_at, Value.res_id])
  have := congrArg (Value.res · (c.at hp hr)) key
  rw [Value.res_res, eg hq, Value.res_res, Stage.back_at, Value.res_id] at this
  exact this.symm

end Rigid

end Code

end ComputationalPaths.DependentPath
