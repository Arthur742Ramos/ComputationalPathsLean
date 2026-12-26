/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.InductionValue
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseRigid

/-!
# Path induction in families of types with a code

Let `D` be a family over the paths from `a` whose types have a code in the universe.  The values of
these types are rigid (`UniverseRigid.lean`).  So every step in the value of `J C a d b q` has an
inverse, and for a fixed path `q` the value of `J C a d b q` determines the value of `d`
(`IsInduction.inj`), and every right value comes from a value of `d` (`IsInduction.surj`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

/-- Moving along a path is injective on the values of a type with a code. -/
theorem Code.Rigid.mv_inj {T : Code c} (hT : T.Rigid) (hg : T.Good) {a b q : Tm S}
    {x x' y : Value c} (H : T.Mv a b q x y) (H' : T.Mv a b q x' y) : x = x' := by
  obtain ⟨h, hq, Y, κ, K, e⟩ := Code.mv_iff.1 H
  obtain ⟨_, _, Y', κ', K', e'⟩ := Code.mv_iff.1 H'
  obtain rfl := (hT.res (c.back h)).path_ext hq (hg.res _) K.rt K'.rt (e.trans e'.symm)
  have := (hT.res c.pr).side_ext false K.link K'.link (K.start.trans K'.start.symm)
  rw [← K.end, ← K'.end, this]

/-- The value of `a` that belongs to a value of `b` is moved to this value. -/
theorem Code.Rigid.back_mv {T : Code c} (hT : T.Rigid) (hg : T.Good) {a b q : Tm S}
    {x y : Value c} {l : Value c.sq} (hq : c.world.Has q (.id T.ty a b))
    (hy : T.Rt c (.id c) b y) (B : IsBack T a b q y x l) : T.Mv a b q x y := by
  obtain ⟨hx, hl, l₀, l₁⟩ := B.spec hg.nice hq hy
  have m := hg.move_spec hq hx
  rwa [← l₀, hT.link_ends hg hl, l₁] at m

/-- A value of `a` belongs to the moved value of `b`. -/
theorem Code.Rigid.mv_back {T : Code c} (hT : T.Rigid) (hg : T.Good) {a b q : Tm S}
    {x y : Value c} (hq : c.world.Has q (.id T.ty a b)) (hy : T.Rt c (.id c) b y)
    (m : T.Mv a b q x y) : ∃ l, IsBack T a b q y x l := by
  obtain ⟨x', l, B, -⟩ := IsBack.exists hg.nice hq hy
  obtain rfl := hT.mv_inj hg m (hT.back_mv hg hq hy B)
  exact ⟨l, B⟩

namespace IsInduction

variable {D : Family c} {d b q : Tm S} {x x' y v : Value c} {z : Value c.sq}

section

variable (hD : D.Good) (hm : D.mot.HasCode)
include hD hm

theorem along_rigid (hz : (Code.id D.code D.pt b D.val y).Rt c (.id c) q (.path z)) :
    (D.along b q z).Rigid :=
  (hD.along_good hz).rigid (by rw [Family.along, hD.fam_ty (hD.at_along hz)]; exact hm.subst _)

theorem over_rigid {h : c.world.Has D.pt D.ty} {Y : Value (c.path h)} {κ : Value c.sq}
    (R : IsRefl h D.code D.val Y κ) : (D.over h Y).Rigid :=
  (hD.over_good R).rigid (by rw [hD.over_ty R]; exact hm)

variable (hz : (Code.id D.code D.pt b D.val y).Rt c (.id c) q (.path z))
include hz

/-- **The value of `J C a d b q` determines the value of `d`.** -/
theorem inj (hd : c.world.Has d (D.mot.subst (inst₂ D.pt (.refl D.pt))))
    (H : IsInduction D d x b q z v) (H' : IsInduction D d x' b q z v) : x = x' := by
  obtain ⟨h, hq, Y, W, κ, e, l, m, e', w, ⟨R, E, B, L⟩, E₁, r₁⟩ := H
  obtain ⟨_, _, Y', W', κ', f, l', m', f', w', ⟨R', F, B', L'⟩, F₁, s₁⟩ := H'
  obtain ⟨rfl, rfl⟩ := R.unique hD.code R'
  have g := hD.over_good R
  have k := over_rigid hD hm R
  obtain rfl := (along_rigid hD hm hz).side_ext true E₁.right F₁.right (r₁.trans s₁.symm)
  obtain rfl := k.path_ext hq g L.rt L'.rt (E₁.side.symm.trans F₁.side)
  obtain rfl := (k.res _).side_ext false L.link L'.link (L.start.trans L'.start.symm)
  obtain rfl : w = w' := L.end.symm.trans L'.end
  have g₀ := g.res (c.base h)
  have k₀ := k.res (c.base h)
  have hz₀ := R.path_right hD.ty
  have hβ := InductionOver.beta_ok hD R hd
  have hr : ∀ {t e}, Ext (D.along D.pt (.refl D.pt) κ) true d t e →
      ((D.over h Y).res (c.base h)).Rt c (.id c) d (e.res (c.side false)) := fun E =>
    ((hD.along_good hz₀).res_var E.right (ρ := c.side false) rfl).cast
      (InductionOver.start hD R).symm
  obtain ⟨-, a₁, a₂, a₃⟩ := B.spec g₀.nice hβ (hr E)
  obtain ⟨-, b₁, b₂, b₃⟩ := B'.spec g₀.nice hβ (hr F)
  obtain rfl := (k₀.res c.pr).side_ext false a₁ b₁ (a₂.trans b₂.symm)
  obtain rfl := (along_rigid hD hm hz₀).side_ext false E.right F.right (a₃.symm.trans b₃)
  exact E.side.symm.trans F.side

/-- **Every right value of `J C a d b q` comes from a value of `d`.** -/
theorem surj (hd : c.world.Has d (D.mot.subst (inst₂ D.pt (.refl D.pt))))
    (hv : (D.fam c (.id c) b q y (.path z)).Rt c (.id c) (.J D.mot D.pt d b q) v)
    {Y : Value (c.path hD.has)} {κ : Value c.sq} (R : IsRefl hD.has D.code D.val Y κ) :
    ∃ x, (D.fam c (.id c) D.pt (.refl D.pt) D.val (.path κ)).Rt c (.id c) d x ∧
      IsInduction D d x b q z v := by
  have hq : c.world.Has q (.id D.ty D.pt b) := hD.ty ▸ (Code.right_id.1 hz).1
  have hz₀ := R.path_right hD.ty
  have g := hD.over_good R
  have k := over_rigid hD hm R
  have ga := hD.along_good hz
  have ga₀ := hD.along_good hz₀
  obtain ⟨e', E'⟩ := Ext.exists ga (hv.cast (hD.along_end hz))
  have r₁ := (ga.res_var E'.right (ρ := c.side false) rfl).cast (hD.along_start hz R hq).symm
  obtain ⟨W, hW, eW⟩ := k.path_exists hq g (InductionOver.over_ok hD R hd)
    (by rw [jOver_inst₂]; exact r₁)
  have hw := g.res_right hW (c.base hD.has)
  rw [show (jOver D.mot D.pt d).subst (c.base hD.has).sub = _ from jOver_inst₂ _ _ _ _ _] at hw
  -- the lift of the value at the start
  obtain ⟨W', m, L⟩ := g.lift hD.has (.refl hD.has.regular.2 hD.has) (InductionOver.over_ok hD R hd)
    (x := W.res (c.base hD.has)) (by rw [jOver_inst₂]; exact hw)
  have g₀ := g.res (c.base hD.has)
  have k₀ := k.res (c.base hD.has)
  have em : W'.res (c.base hD.has) = W.res (c.base hD.has) := L.start.symm.trans
    ((k₀.link_ends g₀ (L.link.cast (by rw [Code.atEnd, Code.res_res]; rfl))).trans L.end)
  obtain rfl := k.path_ext (.refl hD.has.regular.2 hD.has) g L.rt hW em
  -- its value along the computation rule
  have hβ := InductionOver.beta_ok hD R hd
  have hx₁ := g₀.move_right hβ hw
  obtain ⟨l, B⟩ := k₀.mv_back g₀ hβ hx₁ (g₀.move_spec hβ hw)
  obtain ⟨e, E⟩ := Ext.exists ga₀.nice (hx₁.cast (InductionOver.start hD R))
  refine ⟨e.res (c.side true), ((ga₀.res_var E.right (ρ := c.side true) rfl).cast
    (hD.along_end hz₀).symm), hD.has, hq, Y, W', κ, e, l, m, e', _, ⟨R, E.other true, ?_, L⟩, ?_,
      E'.side⟩
  · rw [E.side]; exact B
  · rw [eW]; exact E'.other false

omit hm hz in
/-- The family along a constant path is constant. -/
theorem along_const {y₀ : Value c}
    (hz₀ : (Code.id D.code D.pt b D.val y₀).Rt c (.id c) q (.path (y₀.res c.pr))) :
    D.along b q (y₀.res c.pr) = (D.fam c (.id c) b q y₀ (.path (y₀.res c.pr))).res c.pr := by
  rw [← hD.fam_res (hD.at_end hz₀) c.pr, Stage.sub_pr, Exp.subst_var, Exp.subst_var, Family.along]
  refine congrArg _ (Eq.trans (congrArg Value.path ?_) (Value.res_path _ _).symm)
  rw [Value.res_res, Value.res_res]; rfl

omit hz in
/-- **The value of `J C a d b q` for a value `z` of `q` is the one for a constant value, moved along
the family over `z`.** -/
theorem link {y₀ v₀ : Value c}
    (hz₀ : (Code.id D.code D.pt b D.val y₀).Rt c (.id c) q (.path (y₀.res c.pr)))
    (H₀ : IsInduction D d x b q (y₀.res c.pr) v₀) (H : IsInduction D d x b q z v) :
    ∃ e, Ext (D.along b q z) false (.J D.mot D.pt d b q) v₀ e ∧ e.res (c.side true) = v := by
  obtain ⟨h, hq, Y, W, κ, e, l, m, e', w, I, E, r⟩ := H
  obtain ⟨_, _, Y', W', κ', f, l', m', f', w', I', F, r'⟩ := H₀
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := I.unique hD I'
  refine ⟨e', ⟨E.right, E.side.trans ?_, E.flat⟩, r⟩
  have k := along_rigid hD hm hz₀
  have g := hD.along_good hz₀
  have e₁ := F.side
  have r₁ := F.right
  rw [along_const hD hz₀] at k g r₁
  have g' := g.res (c.side true)
  have k' := k.res (c.side true)
  rw [Code.pr_side] at g' k'
  rw [← F.side, k'.link_ends g' r₁, r']

end

end IsInduction

end ComputationalPaths.DependentPath
