/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.InductionData
import ComputationalPaths.Path.TypeTheory.DependentPath.LinkComposites

/-!
# Values of path induction

Let `D` be a family over the paths from `a`, let `x` be a value of `d : C[a, refl a]`, and let `z`
be the value of a path `q` from `a` to `b`.  The value of `J C a d b q` is made in four steps.

1. Move `x` along the value of `refl a` to the start of the family over the path variable.
2. Move it back along `jBeta`.
3. Lift the result to the path variable.  This is a value of path induction over it.
4. Restrict the lift to `(b, q)`, and move it along `z`.

`InductionOver` has the first three steps, and `IsInduction` all four.  The links that occur in
these steps, composed, are the value of `jBeta` (`betaLink`, `IsBeta`).

Both values exist, are unique, are right for their types, and are stable under restriction.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

/-- The first three steps: `W` is the value of path induction over the path variable. -/
structure InductionOver (D : Family c) (h : c.world.Has D.pt D.ty) (d : Tm S) (x : Value c)
    (Y : Value (c.path h)) (κ e : Value c.sq) (w : Value c) (l : Value c.sq)
    (W : Value (c.path h)) (κ' : Value c.sq) : Prop where
  /-- The value of `refl a`. -/
  refl : IsRefl h D.code D.val Y κ
  /-- The value `x`, moved along it. -/
  ext : Ext (D.along D.pt (.refl D.pt) κ) true d x e
  /-- The result, moved back along `jBeta`. -/
  back : IsBack ((D.over h Y).res (c.base h)) (.J D.mot D.pt d D.pt (.refl D.pt)) d
    (.jBeta D.mot D.pt d) (e.res (c.side false)) w l
  /-- Its lift. -/
  lift : IsLift h (.refl h.regular.2 h) (D.over h Y) ((D.over h Y).atEnd (.refl h.regular.2 h))
    (jOver D.mot D.pt d) w W κ'

variable {D : Family c} {h : c.world.Has D.pt D.ty} {d : Tm S} {x : Value c}

namespace InductionOver

variable {Y Y' W W' : Value (c.path h)} {κ κ' e e' l l' m m' : Value c.sq} {w w' : Value c}

/-- The codes and terms at the start of the path. -/
theorem base_ty (hD : D.Good) (H : IsRefl h D.code D.val Y κ) :
    ((D.over h Y).res (c.base h)).ty = D.mot.subst (inst₂ D.pt (.refl D.pt)) := by
  rw [Code.ty_res, hD.over_ty H]; rfl

theorem beta_ok (hD : D.Good) (H : IsRefl h D.code D.val Y κ)
    (hd : c.world.Has d (D.mot.subst (inst₂ D.pt (.refl D.pt)))) :
    c.world.Has (.jBeta D.mot D.pt d) (.id ((D.over h Y).res (c.base h)).ty
      (.J D.mot D.pt d D.pt (.refl D.pt)) d) := by
  rw [base_ty hD H]; exact .jBeta h.regular.2 h (hD.mot h) hd

theorem over_ok (hD : D.Good) (H : IsRefl h D.code D.val Y κ)
    (hd : c.world.Has d (D.mot.subst (inst₂ D.pt (.refl D.pt)))) :
    (c.path h).world.Has (jOver D.mot D.pt d) (D.over h Y).ty := by
  rw [hD.over_ty H]; exact (jOver_spec h (hD.mot h) hd).1

theorem start_res (hD : D.Good) (H : IsRefl h D.code D.val Y κ) (ρ : Map c' c) :
    ((D.over h Y).res (c.base h)).res ρ =
      ((D.res ρ).over (h.sub ρ.map) (Y.res (Stage.over h ρ))).res (c'.base (h.sub ρ.map)) := by
  rw [Code.res_res, ← Stage.over_base, ← Code.res_res, Family.over_res hD H]; rfl

theorem start (hD : D.Good) (H : IsRefl h D.code D.val Y κ) :
    (D.along D.pt (.refl D.pt) κ).res (c.side false) = (D.over h Y).res (c.base h) :=
  hD.along_start (H.path_right hD.ty) H _

theorem «exists» (hD : D.Good) (H : IsRefl h D.code D.val Y κ)
    (hd : c.world.Has d (D.mot.subst (inst₂ D.pt (.refl D.pt))))
    (hx : (D.fam c (.id c) D.pt (.refl D.pt) D.val (.path κ)).Rt c (.id c) d x) :
    ∃ e w l W κ', InductionOver D h d x Y κ e w l W κ' := by
  have hz := H.path_right hD.ty
  obtain ⟨e, he⟩ := Ext.exists (hD.along_good hz) (hx.cast (hD.along_end hz))
  have hT := hD.over_good H
  obtain ⟨w, l, B, hw, -⟩ := IsBack.exists (hT.res (c.base h)) (beta_ok hD H hd)
    ((((hD.along_good hz).res_var he.right (ρ := c.side false) rfl)).cast (start hD H).symm)
  obtain ⟨W, κ', L⟩ := hT.lift h (.refl h.regular.2 h) (over_ok hD H hd) (x := w)
    (by rw [jOver_inst₂]; exact hw)
  exact ⟨e, w, l, W, κ', H, he, B, L⟩

theorem unique (hD : D.Good) (H : InductionOver D h d x Y κ e w l W m)
    (H' : InductionOver D h d x Y' κ' e' w' l' W' m') :
    Y = Y' ∧ κ = κ' ∧ e = e' ∧ w = w' ∧ l = l' ∧ W = W' ∧ m = m' := by
  obtain ⟨H₁, H₂, H₃, H₄⟩ := H
  obtain ⟨H₁', H₂', H₃', H₄'⟩ := H'
  obtain ⟨rfl, rfl⟩ := H₁.unique hD.code H₁'
  obtain rfl := H₂.unique (hD.along_good (H₁.path_right hD.ty)) H₂'
  have hT := hD.over_good H₁
  obtain ⟨rfl, rfl⟩ := H₃.unique (hT.res _).nice H₃'
  obtain ⟨rfl, rfl⟩ := H₄.unique hT H₄'
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem res (hD : D.Good) (H : InductionOver D h d x Y κ e w l W m) (ρ : Map c' c) :
    InductionOver (D.res ρ) (h.sub ρ.map) (d.subst ρ.sub) (x.res ρ) (Y.res (Stage.over h ρ))
      (κ.res ρ.sq) (e.res ρ.sq) (w.res ρ) (l.res ρ.sq) (W.res (Stage.over h ρ)) (m.res ρ.sq) := by
  obtain ⟨H₁, H₂, H₃, H₄⟩ := H
  have hz := H₁.path_right hD.ty
  have hT := hD.over_good H₁
  refine ⟨H₁.res hD.code ρ, ?_, ?_, ?_⟩
  · have := H₂.res (hD.along_good hz) ρ
    rwa [Family.along_res hD hz] at this
  · have := H₃.res (hT.res _).nice ρ
    rw [Code.res_res, ← Stage.over_base, ← Code.res_res, Family.over_res hD H₁, Value.res_res,
      ← Stage.side_comp, ← Value.res_res] at this
    exact this
  · have := H₄.res' hT ρ
    rw [Family.over_res hD H₁, jOver_subst] at this
    exact this

end InductionOver

/-- `v` is the value of `J C a d b q`, if `x` is the value of `d` and `z` is that of `q`. -/
def IsInduction (D : Family c) (d : Tm S) (x : Value c) (b q : Tm S) (z : Value c.sq)
    (v : Value c) : Prop :=
  ∃ (h : c.world.Has D.pt D.ty) (hq : c.world.Has q (.id D.ty D.pt b)) (Y W : Value (c.path h))
    (κ e l m e' : Value c.sq) (w : Value c), InductionOver D h d x Y κ e w l W m ∧
      Ext (D.along b q z) false (.J D.mot D.pt d b q) (W.res (c.at h hq)) e' ∧
        e'.res (c.side true) = v

namespace IsInduction

variable {b q : Tm S} {y v v' : Value c} {z : Value c.sq}

theorem «exists» (hD : D.Good) (hq : (Code.id D.code D.pt b D.val y).Rt c (.id c) q (.path z))
    (hd : c.world.Has d (D.mot.subst (inst₂ D.pt (.refl D.pt))))
    (hx : ∀ {Y κ}, IsRefl hD.has D.code D.val Y κ →
      (D.fam c (.id c) D.pt (.refl D.pt) D.val (.path κ)).Rt c (.id c) d x) :
    ∃ v, IsInduction D d x b q z v ∧
      (D.fam c (.id c) b q y (.path z)).Rt c (.id c) (.J D.mot D.pt d b q) v := by
  obtain ⟨Y, κ, R⟩ := IsRefl.exists (h := hD.has) hD.code hD.ty hD.val
  obtain ⟨e, w, l, W, m, H⟩ := InductionOver.exists hD R hd (hx R)
  have hq' : c.world.Has q (.id D.ty D.pt b) := hD.ty ▸ (Code.right_id.1 hq).1
  have hW := (hD.over_good R).res_right H.lift.rt (c.at hD.has hq')
  rw [show (jOver D.mot D.pt d).subst (c.at hD.has hq').sub = _ from jOver_inst₂ _ _ _ _ _] at hW
  obtain ⟨e', E⟩ := Ext.exists (hD.along_good hq) (hW.cast (hD.along_start hq R hq'))
  exact ⟨_, ⟨hD.has, hq', Y, W, κ, e, l, m, e', w, H, E, rfl⟩,
    ((hD.along_good hq).res_var E.right (ρ := c.side true) rfl).cast (hD.along_end hq).symm⟩

theorem unique (hD : D.Good) (hq : (Code.id D.code D.pt b D.val y).Rt c (.id c) q (.path z))
    (H : IsInduction D d x b q z v) (H' : IsInduction D d x b q z v') : v = v' := by
  obtain ⟨h, hq', Y, W, κ, e, l, m, e', w, H, E, rfl⟩ := H
  obtain ⟨_, _, Y', W', κ', f, l', m', f', w', H', E', rfl⟩ := H'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := H.unique hD H'
  rw [E.unique (hD.along_good hq) E']

theorem res (hD : D.Good) (hq : (Code.id D.code D.pt b D.val y).Rt c (.id c) q (.path z))
    (H : IsInduction D d x b q z v) (ρ : Map c' c) : IsInduction (D.res ρ) (d.subst ρ.sub)
      (x.res ρ) (b.subst ρ.sub) (q.subst ρ.sub) (z.res ρ.sq) (v.res ρ) := by
  obtain ⟨h, hq', Y, W, κ, e, l, m, e', w, H, E, rfl⟩ := H
  refine ⟨h.sub ρ.map, hq'.sub' ρ.map, _, _, _, _, _, _, e'.res ρ.sq, _, H.res hD ρ, ?_, ?_⟩
  · have := E.res (hD.along_good hq) ρ
    rw [Family.along_res hD hq, Value.res_res, ← Stage.over_at, ← Value.res_res] at this
    exact this
  · rw [Value.res_res, Stage.side_comp, ← Value.res_res]

end IsInduction

/-! ## The computation rule -/

/-- The link from the value of `J C a d a (refl a)`, moved along `jBeta`, to the value `x` of `d`.
It is made of the links that occur in the value. -/
noncomputable def betaLink (D : Family c) (h : c.world.Has D.pt D.ty) (d : Tm S)
    (Y : Value (c.path h)) (κ e l m e' : Value c.sq) : Value c.sq :=
  let j := Exp.J D.mot D.pt d D.pt (.refl D.pt)
  let β := Exp.jBeta D.mot D.pt d
  let E := D.along D.pt (.refl D.pt) κ
  E.compBits true false true d (E.compBits true false false d (E.compBits true false false d
    (E.move j d β e').flip ((((D.over h Y).res (c.base h)).res c.pr).move j d β m)) l) e

/-- `ζ` is the link that gives the value of `jBeta C a d`. -/
def IsBeta (D : Family c) (d : Tm S) (x : Value c) (ζ : Value c.sq) : Prop :=
  ∃ (h : c.world.Has D.pt D.ty) (Y W : Value (c.path h)) (κ e l m e' : Value c.sq) (w : Value c),
    InductionOver D h d x Y κ e w l W m ∧
      Ext (D.along D.pt (.refl D.pt) κ) false (.J D.mot D.pt d D.pt (.refl D.pt))
        (W.res (c.base h)) e' ∧ betaLink D h d Y κ e l m e' = ζ

namespace IsBeta

variable {ζ ζ' : Value c.sq}

theorem unique (hD : D.Good) (H : IsBeta D d x ζ) (H' : IsBeta D d x ζ') : ζ = ζ' := by
  obtain ⟨h, Y, W, κ, e, l, m, e', w, H, E, rfl⟩ := H
  obtain ⟨_, Y', W', κ', f, l', m', f', w', H', E', rfl⟩ := H'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := H.unique hD H'
  rw [E.unique (hD.along_good (H.refl.path_right hD.ty)) E']

/-- What the links of the computation rule connect. -/
theorem links (hD : D.Good) (hd : c.world.Has d (D.mot.subst (inst₂ D.pt (.refl D.pt))))
    {Y W : Value (c.path h)} {κ e l m e' : Value c.sq} {w : Value c}
    (H : InductionOver D h d x Y κ e w l W m)
    (E : Ext (D.along D.pt (.refl D.pt) κ) false (.J D.mot D.pt d D.pt (.refl D.pt))
      (W.res (c.base h)) e') :
    let j := Exp.J D.mot D.pt d D.pt (.refl D.pt)
    let β := Exp.jBeta D.mot D.pt d
    let E₀ := D.along D.pt (.refl D.pt) κ
    let T₀ := (D.over h Y).res (c.base h)
    c.sq.world.Has β (.id E₀.ty j d) ∧ E₀.Rt _ (.id _) j e' ∧
      (E₀.res (c.bits false true)).Rt _ (.id _) d (E₀.move j d β e') ∧
      (E₀.res (c.bits false false)).Rt _ (.id _) d ((T₀.res c.pr).move j d β m) ∧
      (E₀.res (c.bits false false)).Rt _ (.id _) d l ∧
      (E₀.res (c.bits false true)).Rt _ (.id _) d e ∧
      ((E₀.move j d β e').flip.res (c.side true) =
        ((T₀.res c.pr).move j d β m).res (c.side false)) ∧
      ((T₀.res c.pr).move j d β m).res (c.side true) = l.res (c.side false) ∧
      l.res (c.side true) = e.res (c.side false) := by
  have hz := H.refl.path_right hD.ty
  have g := hD.along_good hz
  have hT := (hD.over_good H.refl).res (c.base h)
  have s := InductionOver.start hD H.refl
  have hβ := InductionOver.beta_ok hD H.refl hd
  have hc : ((D.over h Y).res (c.base h)).res c.pr =
      (D.along D.pt (.refl D.pt) κ).res (c.bits false false) := by
    rw [Stage.bits_same, ← Code.res_res, s]
  have hβ' : c.sq.world.Has (.jBeta D.mot D.pt d) (.id (D.along D.pt (.refl D.pt) κ).ty
      (.J D.mot D.pt d D.pt (.refl D.pt)) d) := by
    rw [InductionOver.base_ty hD H.refl] at hβ
    rw [Family.along, hD.fam_ty (hD.at_along hz)]; exact hβ
  have hm := H.lift.link
  rw [Code.atEnd, ← Code.res_res, jOver_inst₂] at hm
  have hβ₂ : c.sq.world.Has (.jBeta D.mot D.pt d) (.id (((D.over h Y).res (c.base h)).res c.pr).ty
      (.J D.mot D.pt d D.pt (.refl D.pt)) d) := by
    rw [Code.ty_res, Stage.sub_pr, Exp.subst_var]; exact hβ
  obtain ⟨-, l₁, l₂, l₃⟩ := H.back.spec hT hβ
    ((g.res_var H.ext.right (ρ := c.side false) rfl).cast s.symm)
  refine ⟨hβ', E.right, ?_, ?_, ?_, ?_, ?_, ?_, l₃⟩
  · rw [Stage.bits_id, Code.res_id]; exact g.move_right hβ' E.right
  · exact ((hT.res c.pr).move_right hβ₂ hm).cast hc.symm
  · exact l₁.cast hc.symm
  · rw [Stage.bits_id, Code.res_id]; exact H.ext.right
  · rw [Value.flip_side, hT.move_side hβ hm, H.lift.start]
    have := g.move_res_var hβ' E.right (ρ := c.side false) rfl
    rw [s, E.side] at this
    exact this.symm
  · rw [hT.move_side hβ hm, H.lift.end, l₂]

theorem «exists» (hD : D.Good) (hd : c.world.Has d (D.mot.subst (inst₂ D.pt (.refl D.pt))))
    {Y : Value (c.path hD.has)} {κ : Value c.sq} (R : IsRefl hD.has D.code D.val Y κ)
    {v : Value c} (hv : IsInduction D d x D.pt (.refl D.pt) κ v) :
    ∃ ζ, IsBeta D d x ζ ∧ (Code.id (D.fam c (.id c) D.pt (.refl D.pt) D.val (.path κ))
      (.J D.mot D.pt d D.pt (.refl D.pt)) d v x).Rt c (.id c) (.jBeta D.mot D.pt d) (.path ζ) := by
  have hz := R.path_right hD.ty
  have g := hD.along_good hz
  obtain ⟨h, hq, Y', W, κ', e, l, m, e', w, H, E, rfl⟩ := hv
  obtain ⟨rfl, rfl⟩ := R.unique hD.code H.refl
  obtain ⟨hβ, r₀, r₁, r₂, r₃, r₄, s₁, s₂, s₃⟩ := links hD hd H E
  have r₁ := g.flip_right r₁
  have t₂ := g.compBits_right r₁ r₂ s₁
  have s₂' := (g.compBits_end r₁ r₂ s₁).trans s₂
  have t₃ := g.compBits_right t₂ r₃ s₂'
  have s₃' := (g.compBits_end t₂ r₃ s₂').trans s₃
  have t₄ := g.compBits_right t₃ r₄ s₃'
  have ef : (D.along D.pt (.refl D.pt) κ).res (c.bits true true) =
      (D.fam c (.id c) D.pt (.refl D.pt) D.val (.path κ)).res c.pr := by
    rw [Stage.bits_same, ← Code.res_res, hD.along_end hz]
  have hβ' := g.move_right hβ r₀
  refine ⟨_, ⟨h, Y, W, κ, e, l, m, e', w, H, E, rfl⟩, Code.right_id.2 ⟨?_, _, rfl,
    t₄.cast ef.symm, ?_, ?_⟩⟩
  · rw [← hD.along_end hz, Code.ty_res, Stage.sub_side, Exp.subst_var]; exact hβ
  · exact (g.compBits_end t₃ r₄ s₃').trans H.ext.side
  · have e₁ := (g.compBits_start t₃ r₄ s₃').trans ((g.compBits_start t₂ r₃ s₂').trans
      (g.compBits_start r₁ r₂ s₁))
    rw [Value.flip_side] at e₁
    have := (g.move_spec hβ r₀).res g (c.side true)
    rw [Stage.sub_side, Exp.subst_var, Exp.subst_var, Exp.subst_var, hD.along_end hz] at this
    exact e₁.symm ▸ this

theorem res (hD : D.Good) (hd : c.world.Has d (D.mot.subst (inst₂ D.pt (.refl D.pt))))
    (H : IsBeta D d x ζ) (ρ : Map c' c) :
    IsBeta (D.res ρ) (d.subst ρ.sub) (x.res ρ) (ζ.res ρ.sq) := by
  obtain ⟨h, Y, W, κ, e, l, m, e', w, H, E, rfl⟩ := H
  have hz := H.refl.path_right hD.ty
  have g := hD.along_good hz
  have hT := (hD.over_good H.refl).res (c.base h)
  obtain ⟨hβ, r₀, r₁, r₂, r₃, r₄, s₁, s₂, s₃⟩ := links hD hd H E
  have r₁ := g.flip_right r₁
  have t₂ := g.compBits_right r₁ r₂ s₁
  have s₂' := (g.compBits_end r₁ r₂ s₁).trans s₂
  have t₃ := g.compBits_right t₂ r₃ s₂'
  have s₃' := (g.compBits_end t₂ r₃ s₂').trans s₃
  refine ⟨h.sub ρ.map, _, _, _, _, _, _, e'.res ρ.sq, _, H.res hD ρ, ?_, ?_⟩
  · have := E.res g ρ
    rw [Family.along_res hD hz, Value.res_res, ← Stage.over_base, ← Value.res_res] at this
    exact this
  · have hm := H.lift.link
    rw [Code.atEnd, ← Code.res_res, jOver_inst₂] at hm
    have hβ₂ : c.sq.world.Has (.jBeta D.mot D.pt d)
        (.id (((D.over h Y).res (c.base h)).res c.pr).ty
          (.J D.mot D.pt d D.pt (.refl D.pt)) d) := by
      rw [Code.ty_res, Stage.sub_pr, Exp.subst_var]; exact InductionOver.beta_ok hD H.refl hd
    have e₁ := g.move_res hβ r₀ ρ.sq
    have e₂ := (hT.res c.pr).move_res hβ₂ hm ρ.sq
    rw [Family.along_res hD hz] at e₁
    rw [Code.res_res, Stage.pr_comp, ← Code.res_res, InductionOver.start_res hD H.refl] at e₂
    rw [betaLink, ← g.compBits_res t₃ r₄ s₃', ← g.compBits_res t₂ r₃ s₂', ← g.compBits_res r₁ r₂ s₁,
      ← Value.flip_res, ← e₁, ← e₂, Family.along_res hD hz]
    rfl

end IsBeta

end ComputationalPaths.DependentPath
