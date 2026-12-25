/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.SourceValue

/-!
# The link from path induction back to the given value

If the value `y'` of `s` was computed from the value `y` of `t` (`IsSource`), then the value of
`J C a s b q` is linked to `y` over the path `σ` from `J C a s b q` to `t`.  So `σ` has a value.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

namespace Value

theorem sq_side (z : Value c.sq) (ρ : Map c' c) (i : Bool) :
    (z.res ρ.sq).res (c'.side i) = (z.res (c.side i)).res ρ := by
  rw [res_res, res_res, Stage.side_comp]

variable {A : Ty S} {a b p : Tm S} (h : c.world.Has a A) (hp : c.world.Has p (.id A a b))

theorem over_at (W : Value (c.path h)) (ρ : Map c' c) :
    (W.res (Stage.over h ρ)).res (c'.at (h.sub ρ.map) (hp.sub' ρ.map)) =
      (W.res (c.at h hp)).res ρ := by
  rw [res_res, res_res, Stage.over_at]

theorem over_at_sq (Z : Value (c.path h).sq) (ρ : Map c' c) :
    (Z.res (Stage.over h ρ).sq).res (c'.at (h.sub ρ.map) (hp.sub' ρ.map)).sq =
      (Z.res (c.at h hp).sq).res ρ.sq := by
  rw [res_res, res_res, ← Stage.sq_comp, ← Stage.sq_comp, Stage.over_at]

end Value

/-- The steps from the value `x` of `J C a s b q` to the value `y` of `t`. -/
structure IsSourceLink (D : Family c) (h : c.world.Has D.pt D.ty) {b q : Tm S}
    (hq : c.world.Has q (.id D.ty D.pt b)) (s t σ : Tm S) (z : Value c.sq) (y : Value c)
    (Y : Value (c.path h)) (κ : Value c.sq) (y₁ : Value c) (l v : Value c.sq)
    (W : Value (c.path h)) (m e : Value c.sq) (y' w : Value c) (l' : Value c.sq)
    (W' : Value (c.path h)) (m' e' r : Value c.sq) (Z : Value (c.path h).sq) : Prop where
  /-- The computation of `y'`. -/
  source : IsSource D h hq s t σ z y Y κ y₁ l v W m e y'
  /-- The value of path induction from `y'` over the path variable. -/
  over : InductionOver D h s y' Y κ e w l' W' m'
  /-- The value of path induction from `y'`. -/
  ext : Ext (D.along b q z) false (.J D.mot D.pt s b q) (W'.res (c.at h hq)) e'
  /-- The link between the values at the start. -/
  right : (((D.over h Y).res (c.base h)).res c.pr).Rt _ (.id _)
    (.J D.mot D.pt s D.pt (.refl D.pt)) r
  /-- Its start. -/
  start : r.res (c.side false) = w
  /-- Its end. -/
  «end» : r.res (c.side true) = W.res (c.base h)
  /-- It is `l'` before moving. -/
  move : (((D.over h Y).res (c.base h)).res c.pr).move (.J D.mot D.pt s D.pt (.refl D.pt)) s
    (.jBeta D.mot D.pt s) r = l'
  /-- The link between the values over the path variable. -/
  link : (D.over h Y |>.res (c.path h).pr).Rt _ (.id _) (jOver D.mot D.pt s) Z
  /-- Its start. -/
  linkStart : Z.res ((c.path h).side false) = W'
  /-- Its end. -/
  linkEnd : Z.res ((c.path h).side true) = W
  /-- Its restriction to the start of the path. -/
  linkBase : Z.res (c.base h).sq = ((D.over h Y).res (c.base h)).link
    (.J D.mot D.pt s D.pt (.refl D.pt)) m' r

namespace IsSourceLink

variable {D : Family c} {h : c.world.Has D.pt D.ty} {b q s t σ : Tm S}
  {hq : c.world.Has q (.id D.ty D.pt b)} {z : Value c.sq} {x y : Value c}

theorem sq_ty (hD : D.Good) {Y : Value (c.path h)} {κ : Value c.sq}
    (R : IsRefl h D.code D.val Y κ)
    (hs : c.world.Has s (D.mot.subst (inst₂ D.pt (.refl D.pt)))) :
    c.sq.world.Has (.jBeta D.mot D.pt s) (.id (((D.over h Y).res (c.base h)).res c.pr).ty
      (.J D.mot D.pt s D.pt (.refl D.pt)) s) := by
  rw [Code.ty_res, Stage.sub_pr, Exp.subst_var]; exact InductionOver.beta_ok hD R hs

/-- The composite of the two links over the start. -/
theorem base_right (hD : D.Good) {Y W : Value (c.path h)} {κ e l m r : Value c.sq} {w x : Value c}
    (H : InductionOver D h s x Y κ e w l W m)
    (hr : (((D.over h Y).res (c.base h)).res c.pr).Rt _ (.id _)
      (.J D.mot D.pt s D.pt (.refl D.pt)) r) (e' : r.res (c.side false) = w) :
    (((D.over h Y).res (c.base h)).res c.pr).Rt _ (.id _) (.J D.mot D.pt s D.pt (.refl D.pt))
      (((D.over h Y).res (c.base h)).link (.J D.mot D.pt s D.pt (.refl D.pt)) m r) := by
  have hm := H.lift.link
  rw [Code.atEnd, ← Code.res_res, jOver_inst₂] at hm
  exact ((hD.over_good H.refl).res _).link_right hm hr (H.lift.end.trans e'.symm)

theorem «exists» (hD : D.Good) (hz : (Code.id D.code D.pt b D.val x).Rt c (.id c) q (.path z))
    (hs : c.world.Has s (D.mot.subst (inst₂ D.pt (.refl D.pt))))
    {Y W : Value (c.path h)} {κ l v m e : Value c.sq} {y₁ y' : Value c}
    (H : IsSource D h hq s t σ z y Y κ y₁ l v W m e y') :
    ∃ w l' W' m' e' r Z,
      IsSourceLink D h hq s t σ z y Y κ y₁ l v W m e y' w l' W' m' e' r Z := by
  have hr := H.refl.path_right hD.ty
  have g := hD.along_good hz
  have g' := hD.along_good hr
  have gT := hD.over_good H.refl
  have gB := gT.res (c.base h)
  obtain ⟨e₂, w, l', W', m', I⟩ := InductionOver.exists hD H.refl hs (x := y')
    (((g'.res_var H.ext'.right (ρ := c.side true) rfl).cast' H.eq.symm (hD.along_end hr).symm))
  obtain rfl : e = e₂ := by
    refine Ext.unique g' (H.ext'.other true) ?_
    rw [H.eq]; exact I.ext
  have hβ := InductionOver.beta_ok hD H.refl hs
  have hW := H.lift_base hD
  have hW' := gT.res_right I.lift.rt (c.at h hq)
  rw [show (jOver D.mot D.pt s).subst (c.at h hq).sub = _ from jOver_inst₂ _ _ _ _ _] at hW'
  obtain ⟨e', E⟩ := Ext.exists g (hW'.cast (hD.along_start hz H.refl hq))
  obtain ⟨hw, rl, l₀, l₁⟩ := I.back.spec gB hβ
    ((g'.res_var H.ext'.right (ρ := c.side false) rfl).cast (InductionOver.start hD H.refl).symm)
  obtain ⟨r, rr, sr, mr⟩ := Code.Good.move_full (gB.res c.pr) (sq_ty hD H.refl hs)
    (x := fun i => bif i then W.res (c.base h) else w) (r := l') (by
      rintro (_ | _)
      · exact hw.cast (Code.pr_side _ _)
      · exact hW.cast (Code.pr_side _ _)) rl (by
      rintro (_ | _)
      · rw [Code.pr_side]; exact l₀
      · rw [Code.pr_side]; exact l₁.trans H.ext'.side)
  have cr := base_right hD I rr (sr false)
  have hm := I.lift.link
  rw [Code.atEnd, ← Code.res_res, jOver_inst₂] at hm
  have j := I.lift.end.trans (sr false).symm
  obtain ⟨Z, hZ, z₀, z₁, z₂⟩ := (gT.res (c.path h).pr).nice.full_link h
    (.refl h.regular.2 h) (W := W') (W' := W) (r := ((D.over h Y).res (c.base h)).link
      (.J D.mot D.pt s D.pt (.refl D.pt)) m' r) (I.lift.rt.cast (Code.pr_side _ _))
    (H.lift.rt.cast (Code.pr_side _ _)) (by
      rw [jOver_inst₂]
      exact cr.cast (by rw [Code.res_res, Stage.pr_at, ← Code.res_res]; rfl))
    ((gB.link_start hm rr j).trans I.lift.start) ((gB.link_end hm rr j).trans (sr true))
  exact ⟨w, l', W', m', e', r, Z, H, I, E, rr, sr false, sr true, mr, hZ, z₀, z₁, z₂⟩

variable {Y W W' : Value (c.path h)} {κ l v m e l' m' e' r : Value c.sq} {y₁ y' w : Value c}
  {Z : Value (c.path h).sq}

theorem unique (hD : D.Good) (hz : (Code.id D.code D.pt b D.val x).Rt c (.id c) q (.path z))
    (hs : c.world.Has s (D.mot.subst (inst₂ D.pt (.refl D.pt))))
    {Y₂ W₂ W₂' : Value (c.path h)} {κ₂ l₂ v₂ m₂ e₂ l₂' m₂' e₂' r₂ : Value c.sq}
    {y₂ y₂' w₂ : Value c} {Z₂ : Value (c.path h).sq}
    (H : IsSourceLink D h hq s t σ z y Y κ y₁ l v W m e y' w l' W' m' e' r Z)
    (H' : IsSourceLink D h hq s t σ z y Y₂ κ₂ y₂ l₂ v₂ W₂ m₂ e₂ y₂' w₂ l₂' W₂' m₂' e₂' r₂ Z₂) :
    l = l₂ ∧ v = v₂ ∧ m = m₂ ∧ y' = y₂' ∧ e' = e₂' ∧ Z = Z₂ := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := H.source.unique hD hz H'.source
  obtain ⟨-, -, -, rfl, rfl, rfl, rfl⟩ := H.over.unique hD H'.over
  obtain rfl := H.ext.unique (hD.along_good hz) H'.ext
  have gB := (hD.over_good H.source.refl).res (c.base h)
  obtain rfl : r = r₂ := by
    refine Code.Good.move_faithful (gB.res c.pr) (sq_ty hD H.source.refl hs) H.right H'.right ?_
      (H.move.trans H'.move.symm)
    rintro (_ | _)
    · exact H.start.trans H'.start.symm
    · exact H.end.trans H'.end.symm
  refine ⟨rfl, rfl, rfl, rfl, rfl, ((hD.over_good H.source.refl).res (c.path h).pr).nice.link_ext h
    (.refl h.regular.2 h) H.link H'.link (H.linkBase.trans H'.linkBase.symm) ?_⟩
  rintro (_ | _)
  · exact H.linkStart.trans H'.linkStart.symm
  · exact H.linkEnd.trans H'.linkEnd.symm

theorem res (hD : D.Good) (hz : (Code.id D.code D.pt b D.val x).Rt c (.id c) q (.path z))
    (hs : c.world.Has s (D.mot.subst (inst₂ D.pt (.refl D.pt))))
    (H : IsSourceLink D h hq s t σ z y Y κ y₁ l v W m e y' w l' W' m' e' r Z) (ρ : Map c' c) :
    IsSourceLink (D.res ρ) (h.sub ρ.map) (hq.sub' ρ.map) (s.subst ρ.sub) (t.subst ρ.sub)
      (σ.subst ρ.sub) (z.res ρ.sq) (y.res ρ) (Y.res (Stage.over h ρ)) (κ.res ρ.sq) (y₁.res ρ)
      (l.res ρ.sq) (v.res ρ.sq) (W.res (Stage.over h ρ)) (m.res ρ.sq) (e.res ρ.sq) (y'.res ρ)
      (w.res ρ) (l'.res ρ.sq) (W'.res (Stage.over h ρ)) (m'.res ρ.sq) (e'.res ρ.sq) (r.res ρ.sq)
      (Z.res (Stage.over h ρ).sq) := by
  have R := H.source.refl
  have gT := hD.over_good R
  have gB := gT.res (c.base h)
  have eB : (((D.over h Y).res (c.base h)).res c.pr).res ρ.sq =
      (((D.res ρ).over (h.sub ρ.map) (Y.res (Stage.over h ρ))).res
        (c'.base (h.sub ρ.map))).res c'.pr := by
    rw [Code.res_res, Stage.pr_comp, ← Code.res_res, InductionOver.start_res hD R]
  refine ⟨H.source.res hD hz hs ρ, H.over.res hD ρ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := H.ext.res (hD.along_good hz) ρ
    rw [Family.along_res hD hz, Value.res_res, ← Stage.over_at, ← Value.res_res] at this
    exact this
  · exact eB ▸ (gB.res c.pr).res_right H.right ρ.sq
  · exact (r.sq_side ρ _).trans (congrArg (Value.res · ρ) H.start)
  · exact (r.sq_side ρ _).trans ((congrArg (Value.res · ρ) H.end).trans
      (W.over_at h (.refl h.regular.2 h) ρ).symm)
  · have := (gB.res c.pr).move_res (sq_ty hD R hs) H.right ρ.sq
    rw [eB, H.move] at this
    exact this
  · have := (gT.res (c.path h).pr).res_right H.link (Stage.over h ρ).sq
    rw [Code.res_res, Stage.pr_comp, ← Code.res_res, Family.over_res hD R] at this
    rw [show (Stage.over h ρ).sq.sub = _ from Stage.over_sub h ρ, jOver_subst] at this
    exact this
  · exact (Z.sq_side (Stage.over h ρ) _).trans (congrArg (Value.res · _) H.linkStart)
  · exact (Z.sq_side (Stage.over h ρ) _).trans (congrArg (Value.res · _) H.linkEnd)
  · have hm := H.over.lift.link
    rw [Code.atEnd, ← Code.res_res, jOver_inst₂] at hm
    have := gB.link_res hm H.right (H.over.lift.end.trans H.start.symm) ρ
    rw [InductionOver.start_res hD R] at this
    exact (Z.over_at_sq h (.refl h.regular.2 h) ρ).trans ((congrArg (Value.res · ρ.sq)
      H.linkBase).trans this.symm)

end IsSourceLink

/-- The link from the value of `J C a s b q` to the value of `t`, for the path `σ`. -/
noncomputable def sourceLink (D : Family c) (h : c.world.Has D.pt D.ty) {b q : Tm S}
    (hq : c.world.Has q (.id D.ty D.pt b)) (s t σ : Tm S) (z l v m e' : Value c.sq)
    (Z : Value (c.path h).sq) : Value c.sq :=
  let j := Exp.J D.mot D.pt s b q
  let E := D.along b q z
  (E.res (c.side true)).link t (((E.res (c.side true)).res c.pr).move j t σ
    (E.compBits true false true j (E.compBits true false false j
      (E.compBits true false false j e'.flip (Z.res (c.at h hq).sq)) m) v)) l

/-- `y'` is the value of `s` that `y` gives, and `ζ` is the link that gives the value of `σ`. -/
def IsSourceBeta (D : Family c) (b q s t σ : Tm S) (z : Value c.sq) (y y' : Value c)
    (ζ : Value c.sq) : Prop :=
  ∃ (h : c.world.Has D.pt D.ty) (hq : c.world.Has q (.id D.ty D.pt b))
    (Y W W' : Value (c.path h)) (κ l v m e l' m' e' r : Value c.sq) (y₁ w : Value c)
    (Z : Value (c.path h).sq),
    IsSourceLink D h hq s t σ z y Y κ y₁ l v W m e y' w l' W' m' e' r Z ∧
      sourceLink D h hq s t σ z l v m e' Z = ζ

namespace IsSourceBeta

variable {D : Family c} {b q s t σ : Tm S} {z : Value c.sq} {x y y' : Value c} {ζ : Value c.sq}

theorem unique (hD : D.Good) (hz : (Code.id D.code D.pt b D.val x).Rt c (.id c) q (.path z))
    (hs : c.world.Has s (D.mot.subst (inst₂ D.pt (.refl D.pt)))) {y₂ : Value c} {ζ₂ : Value c.sq}
    (H : IsSourceBeta D b q s t σ z y y' ζ) (H' : IsSourceBeta D b q s t σ z y y₂ ζ₂) :
    y' = y₂ ∧ ζ = ζ₂ := by
  obtain ⟨h, hq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, H, rfl⟩ := H
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, H', rfl⟩ := H'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := H.unique hD hz hs H'
  exact ⟨rfl, rfl⟩

/-- What the links in the value of `σ` connect. -/
theorem links (hD : D.Good) (hz : (Code.id D.code D.pt b D.val x).Rt c (.id c) q (.path z))
    (hσ : c.world.Has σ (.id (D.mot.subst (inst₂ b q)) (.J D.mot D.pt s b q) t))
    (hy : (D.fam c (.id c) b q x (.path z)).Rt c (.id c) t y)
    {h : c.world.Has D.pt D.ty} {hq : c.world.Has q (.id D.ty D.pt b)}
    {Y W W' : Value (c.path h)} {κ l v m e l' m' e' r : Value c.sq} {y₁ w : Value c}
    {Z : Value (c.path h).sq}
    (H : IsSourceLink D h hq s t σ z y Y κ y₁ l v W m e y' w l' W' m' e' r Z) :
    let j := Exp.J D.mot D.pt s b q
    let T := (D.along b q z).res (c.side true)
    let r₂ := Z.res (c.at h hq).sq
    c.world.Has σ (.id T.ty j t) ∧ (D.along b q z).Rt _ (.id _) j e' ∧
      ((D.along b q z).res (c.bits false false)).Rt _ (.id _) j r₂ ∧
      ((D.along b q z).res (c.bits false false)).Rt _ (.id _) j m ∧
      ((D.along b q z).res (c.bits false true)).Rt _ (.id _) j v ∧
      (T.res c.pr).Rt _ (.id _) t l ∧
      (e'.flip.res (c.side true) = r₂.res (c.side false)) ∧
      r₂.res (c.side true) = m.res (c.side false) ∧
      m.res (c.side true) = v.res (c.side false) ∧
      l.res (c.side false) = T.move j t σ (v.res (c.side true)) ∧ l.res (c.side true) = y := by
  have g := hD.along_good hz
  have R := H.source.refl
  have gT := hD.over_good R
  have hσ' : c.world.Has σ (.id ((D.along b q z).res (c.side true)).ty
      (.J D.mot D.pt s b q) t) := by rwa [Code.side_ty, IsSource.along_ty hD hz]
  obtain ⟨-, hl, l₀, l₁⟩ := H.source.back.spec (g.res _).nice hσ' (hy.cast (hD.along_end hz))
  have eE : ((D.over h Y).res (c.at h hq)).res c.pr =
      (D.along b q z).res (c.bits false false) := by
    rw [Stage.bits_same, ← Code.res_res, hD.along_start hz R hq]
  refine ⟨hσ', H.ext.right, ?_, ?_, ?_, hl, ?_, ?_, H.source.lift.end, ?_, l₁⟩
  · have := (gT.res (c.path h).pr).res_right H.link (c.at h hq).sq
    rw [show (jOver D.mot D.pt s).subst (c.at h hq).sq.sub = _ from jOver_inst₂ _ _ _ _ _] at this
    refine this.cast ?_
    rw [← eE, Code.res_res, Code.res_res, Stage.pr_at]
  · have := H.source.lift.link
    rw [Code.atEnd, ← Code.res_res, jOver_inst₂] at this
    exact this.cast eE.symm
  · rw [Stage.bits_id, Code.res_id]; exact H.source.ext.right
  · rw [Value.flip_side]
    refine H.ext.side.trans ?_
    rw [← H.linkStart]; exact (Z.sq_side (c.at h hq) false).symm
  · refine (Z.sq_side (c.at h hq) true).trans ?_
    rw [H.linkEnd]; exact H.source.lift.start.symm
  · rw [H.source.ext.side]; exact l₀

/-- The links in the value of `σ` can be composed. -/
theorem steps (hD : D.Good) (hz : (Code.id D.code D.pt b D.val x).Rt c (.id c) q (.path z))
    (hσ : c.world.Has σ (.id (D.mot.subst (inst₂ b q)) (.J D.mot D.pt s b q) t))
    (hy : (D.fam c (.id c) b q x (.path z)).Rt c (.id c) t y)
    {h : c.world.Has D.pt D.ty} {hq : c.world.Has q (.id D.ty D.pt b)}
    {Y W W' : Value (c.path h)} {κ l v m e l' m' e' r : Value c.sq} {y₁ w : Value c}
    {Z : Value (c.path h).sq}
    (H : IsSourceLink D h hq s t σ z y Y κ y₁ l v W m e y' w l' W' m' e' r Z) :
    let j := Exp.J D.mot D.pt s b q
    let E := D.along b q z
    let f := E.compBits true false false j e'.flip (Z.res (c.at h hq).sq)
    let f₂ := E.compBits true false false j f m
    let f₃ := E.compBits true false true j f₂ v
    (E.res (c.bits true false)).Rt _ (.id _) j e'.flip ∧
      e'.flip.res (c.side true) = (Z.res (c.at h hq).sq).res (c.side false) ∧
      (E.res (c.bits true false)).Rt _ (.id _) j f ∧ f.res (c.side true) = m.res (c.side false) ∧
      (E.res (c.bits true false)).Rt _ (.id _) j f₂ ∧
      f₂.res (c.side true) = v.res (c.side false) ∧
      ((E.res (c.side true)).res c.pr).Rt _ (.id _) j f₃ ∧
      f₃.res (c.side false) = e'.res (c.side true) ∧
      (((E.res (c.side true)).res c.pr).move j t σ f₃).res (c.side true) = l.res
        (c.side false) := by
  have g := hD.along_good hz
  obtain ⟨hσ', r₁, r₂, r₃, r₄, r₅, s₁, s₂, s₃, s₄, s₅⟩ := links hD hz hσ hy H
  have t₁ := g.flip_right (i := false) (j := true) (r₁.cast (by rw [Stage.bits_id, Code.res_id]))
  have t₂ := g.compBits_right t₁ r₂ s₁
  have s₂' := (g.compBits_end t₁ r₂ s₁).trans s₂
  have t₃ := g.compBits_right t₂ r₃ s₂'
  have s₃' := (g.compBits_end t₂ r₃ s₂').trans s₃
  have t₄ := (g.compBits_right t₃ r₄ s₃').cast
    (T := ((D.along b q z).res (c.side true)).res c.pr) (by rw [Stage.bits_same, Code.res_res])
  exact ⟨t₁, s₁, t₂, s₂', t₃, s₃', t₄, (g.compBits_start t₃ r₄ s₃').trans
    ((g.compBits_start t₂ r₃ s₂').trans ((g.compBits_start t₁ r₂ s₁).trans (Value.flip_side _ _))),
    ((g.res (c.side true)).move_side hσ' t₄ true).trans
      ((congrArg _ (g.compBits_end t₃ r₄ s₃')).trans s₄.symm)⟩

/-- **The value of the path `σ`.**  It goes from the value of `J C a s b q` to that of `t`. -/
theorem «exists» (hD : D.Good) (hz : (Code.id D.code D.pt b D.val x).Rt c (.id c) q (.path z))
    (hs : c.world.Has s (D.mot.subst (inst₂ D.pt (.refl D.pt))))
    (hσ : c.world.Has σ (.id (D.mot.subst (inst₂ b q)) (.J D.mot D.pt s b q) t))
    (hy : (D.fam c (.id c) b q x (.path z)).Rt c (.id c) t y) :
    ∃ y' ζ, IsSourceBeta D b q s t σ z y y' ζ ∧
      (∀ {Y : Value (c.path hD.has)} {κ}, IsRefl hD.has D.code D.val Y κ →
        (D.fam c (.id c) D.pt (.refl D.pt) D.val (.path κ)).Rt c (.id c) s y') ∧
      ∀ {u}, IsInduction D s y' b q z u →
        (Code.id (D.fam c (.id c) b q x (.path z)) (.J D.mot D.pt s b q) t u y).Rt c (.id c) σ
          (.path ζ) := by
  have hq : c.world.Has q (.id D.ty D.pt b) := hD.ty ▸ (Code.right_id.1 hz).1
  obtain ⟨Y, κ, y₁, l, v, W, m, e, y', K, hy'⟩ := IsSource.exists (h := hD.has) (hq := hq)
    hD hz hs hσ hy
  obtain ⟨w, l', W', m', e', r, Z, H⟩ := IsSourceLink.exists hD hz hs K
  refine ⟨y', _, ⟨hD.has, hq, Y, W, W', κ, l, v, m, e, l', m', e', r, y₁, w, Z, H, rfl⟩,
    fun R => hy' R, fun {u} hu => ?_⟩
  have g := hD.along_good hz
  obtain ⟨hσ', r₁, r₂, r₃, r₄, r₅, s₁, s₂, s₃, s₄, s₅⟩ := links hD hz hσ hy H
  obtain rfl : e'.res (c.side true) = u := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, I, E, rfl⟩ := hu
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := H.over.unique hD I
    rw [H.ext.unique g E]
  obtain ⟨-, -, -, -, -, -, t₄, s₀, s₅'⟩ := steps hD hz hσ hy H
  have gE := g.res (c.side true)
  have hσ'' : c.sq.world.Has σ (.id (((D.along b q z).res (c.side true)).res c.pr).ty
      (.J D.mot D.pt s b q) t) := by rw [Code.ty_res, Stage.sub_pr, Exp.subst_var]; exact hσ'
  have t₅ := (gE.res c.pr).move_right hσ'' t₄
  have t₆ := gE.link_right t₅ r₅ s₅'
  rw [← hD.along_end hz]
  refine Code.right_id.2 ⟨hσ', _, rfl, t₆, (gE.link_end t₅ r₅ s₅').trans s₅, ?_⟩
  rw [show (sourceLink D hD.has hq s t σ z l v m e' Z).res (c.side false) = _ from
    gE.link_start t₅ r₅ s₅', gE.move_side hσ' t₄, s₀]
  exact gE.move_spec hσ' (g.res_var r₁ (ρ := c.side true) rfl)

theorem res (hD : D.Good) (hz : (Code.id D.code D.pt b D.val x).Rt c (.id c) q (.path z))
    (hs : c.world.Has s (D.mot.subst (inst₂ D.pt (.refl D.pt))))
    (hσ : c.world.Has σ (.id (D.mot.subst (inst₂ b q)) (.J D.mot D.pt s b q) t))
    (hy : (D.fam c (.id c) b q x (.path z)).Rt c (.id c) t y)
    (H : IsSourceBeta D b q s t σ z y y' ζ) (ρ : Map c' c) :
    IsSourceBeta (D.res ρ) (b.subst ρ.sub) (q.subst ρ.sub) (s.subst ρ.sub) (t.subst ρ.sub)
      (σ.subst ρ.sub) (z.res ρ.sq) (y.res ρ) (y'.res ρ) (ζ.res ρ.sq) := by
  obtain ⟨h, hq, Y, W, W', κ, l, v, m, e, l', m', e', r, y₁, w, Z, H, rfl⟩ := H
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, H.res hD hz hs ρ, ?_⟩
  have g := hD.along_good hz
  obtain ⟨hσ', -, r₂, r₃, r₄, r₅, -⟩ := links hD hz hσ hy H
  obtain ⟨t₁, s₁, t₂, s₂, t₃, s₃, t₄, -, s₅⟩ := steps hD hz hσ hy H
  have hσ'' : c.sq.world.Has σ (.id (((D.along b q z).res (c.side true)).res c.pr).ty
      (.J D.mot D.pt s b q) t) := by rw [Code.ty_res, Stage.sub_pr, Exp.subst_var]; exact hσ'
  have eE : (((D.along b q z).res (c.side true)).res c.pr).res ρ.sq =
      (((D.res ρ).along (b.subst ρ.sub) (q.subst ρ.sub) (z.res ρ.sq)).res (c'.side true)).res
        c'.pr := by
    rw [← Family.along_res hD hz, Code.res_res, Stage.pr_comp, Code.res_res, Code.res_res,
      Code.res_res, ← Map.assoc, ← Stage.side_comp, Map.assoc]
  have gE := g.res (c.side true)
  have k := (gE.res c.pr).move_res hσ'' t₄ ρ.sq
  rw [eE] at k
  have k' := gE.link_res ((gE.res c.pr).move_right hσ'' t₄) r₅ s₅ ρ
  rw [show ((D.along b q z).res (c.side true)).res ρ = ((D.res ρ).along (b.subst ρ.sub)
    (q.subst ρ.sub) (z.res ρ.sq)).res (c'.side true) by
      rw [← Family.along_res hD hz, Code.res_res, Code.res_res, Stage.side_comp]] at k'
  rw [sourceLink, ← k', ← k, ← g.compBits_res t₃ r₄ s₃, ← g.compBits_res t₂ r₃ s₂,
    ← g.compBits_res t₁ r₂ s₁, ← Value.flip_res, ← Value.over_at_sq h hq Z ρ,
    Family.along_res hD hz]
  rfl

end IsSourceBeta

end ComputationalPaths.DependentPath
