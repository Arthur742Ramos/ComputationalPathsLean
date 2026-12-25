/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.InductionValue

/-!
# The source of a path induction

Let `σ` be a path from `J C a s b q` to a term `t`.  A value `y` of `t` then gives a value `y'` of
`s` (`IsSource`): undo the steps of `IsInduction` one by one.  The result exists, is unique, and is
stable under restriction.  This gives the second component of a pair its value, because
`snd (pair a b)`, transported along `fstBeta`, computes to `b`.

The file starts with links: every link between moved values, or between values that were moved back,
comes from exactly one link between the given values (`Code.Good.move_full`, `IsBack.full`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

/-! ## Links between moved values -/

theorem Code.back_atEnd (T : Code c) {A : Ty S} {a b p : Tm S} (h : c.world.Has a A)
    (hp : c.world.Has p (.id A a b)) : (T.res (c.back h)).atEnd hp = T.res c.pr := by
  rw [Code.atEnd, ← Code.res_res, Code.back_at]

/-- Moving a value is carrying it to the other end of the path. -/
theorem Code.mv_iff_carry {T : Code c} {A : Ty S} (hA : T.ty = A) {a b q : Tm S} {x y : Value c}
    (h : c.world.Has a A) (hq : c.world.Has q (.id A a b)) :
    T.Mv a b q x y ↔ Carry h (.refl h.regular.2 h) hq (T.res (c.back h)) (.var 1) x y := by
  subst hA
  rw [Code.mv_iff]
  constructor
  · rintro ⟨h, hq, Y, κ, H, e⟩
    exact ⟨Y, κ, by rwa [Code.back_atEnd], e⟩
  · rintro ⟨Y, κ, H, e⟩
    exact ⟨h, hq, Y, κ, by rwa [Code.back_atEnd] at H, e⟩

/-- Moving a value back is carrying it to the start of the path. -/
theorem IsBack.carry {T : Code c} {A : Ty S} (hA : T.ty = A) {a b q : Tm S} {x y : Value c}
    {l : Value c.sq} (H : IsBack T a b q y x l) (h : c.world.Has a A)
    (hq : c.world.Has q (.id A a b)) :
    Carry h hq (.refl h.regular.2 h) (T.res (c.back h)) (.var 1) y x := by
  subst hA
  obtain ⟨h, hq, Y, Y', κ, κ', Z, H, -, e, -⟩ := H
  exact ⟨Y, κ, by rwa [Code.back_atEnd], e⟩

section Links

variable {E : Code c.sq} {a b q : Tm S} {r : Value c.sq}

theorem Code.back_side (E : Code c.sq) {A : Ty S} (h : c.world.Has a A) (i : Bool) :
    (E.res (c.back h).sq).res ((c.path h).side i) = (E.res (c.side i)).res (c.back h) := by
  rw [Code.res_res, Stage.side_comp, Code.res_res]

theorem Code.back_at_sq (E : Code c.sq) {A : Ty S} (h : c.world.Has a A)
    (hp : c.world.Has q (.id A a b)) : (E.res (c.back h).sq).res (c.at h hp).sq = E := by
  rw [Code.res_res, ← Stage.sq_comp, Stage.back_at, Stage.sq_id, Code.res_id]

theorem Code.side_ty (E : Code c.sq) (i : Bool) : (E.res (c.side i)).ty = E.ty := by
  rw [Code.ty_res, Stage.sub_side, Exp.subst_var]

variable (hE : E.Good)
include hE

/-- **Every link between moved values comes from a link.** -/
theorem Code.Good.move_full (hq : c.world.Has q (.id E.ty a b)) {x : Bool → Value c}
    (hx : ∀ i, (E.res (c.side i)).Rt _ (.id _) a (x i)) (hr : E.Rt _ (.id _) b r)
    (e : ∀ i, r.res (c.side i) = (E.res (c.side i)).move a b q (x i)) :
    ∃ z, E.Rt _ (.id _) a z ∧ (∀ i, z.res (c.side i) = x i) ∧ E.move a b q z = r := by
  have h : c.world.Has a E.ty := hq.regular.2.id_inv.2.1
  have H := fun i => (Code.mv_iff_carry (E.side_ty i) h hq).1 ((hE.res (c.side i)).move_spec
    (by rw [E.side_ty]; exact hq) (hx i))
  obtain ⟨z, C, hz, s⟩ := Carry.full (h := h) (E := E.res (c.back h).sq) (hE.res (c.back h).sq).nice
    (x := x)
    (fun i => by rw [Code.back_side]; exact H i)
    (Stage.end_ok (c := c.sq) h (T := E) rfl)
    (hr.cast (Code.back_at_sq _ _ _)) e
  exact ⟨z, hz.cast (Code.back_at_sq _ _ _).symm, s,
    ((Code.mv_iff_carry (c := c.sq) rfl h hq).2 C).eq hE⟩

/-- Links with the same sides and the same moved link are equal. -/
theorem Code.Good.move_faithful (hq : c.world.Has q (.id E.ty a b)) {z z' : Value c.sq}
    (hz : E.Rt _ (.id _) a z) (hz' : E.Rt _ (.id _) a z')
    (e : ∀ i, z.res (c.side i) = z'.res (c.side i)) (e' : E.move a b q z = E.move a b q z') :
    z = z' := by
  have h : c.world.Has a E.ty := hq.regular.2.id_inv.2.1
  have H := (Code.mv_iff_carry (c := c.sq) rfl h hq).1 (hE.move_spec hq hz)
  have H' := (Code.mv_iff_carry (c := c.sq) rfl h hq).1 (hE.move_spec hq hz')
  rw [← e'] at H'
  exact Carry.faithful (h := h) (E := E.res (c.back h).sq) (hE.res (c.back h).sq).nice H H' e

/-- **Every link between values that were moved back comes from a link.** -/
theorem IsBack.full (hq : c.world.Has q (.id E.ty a b)) {x y : Bool → Value c}
    {l : Bool → Value c.sq} (H : ∀ i, IsBack (E.res (c.side i)) a b q (y i) (x i) (l i))
    (hr : E.Rt _ (.id _) a r) (e : ∀ i, r.res (c.side i) = x i) :
    ∃ z L, IsBack E a b q z r L ∧ E.Rt _ (.id _) b z ∧ ∀ i, z.res (c.side i) = y i := by
  have h : c.world.Has a E.ty := hq.regular.2.id_inv.2.1
  obtain ⟨z, C, hz, s⟩ := Carry.full (h := h) (E := E.res (c.back h).sq) (hE.res (c.back h).sq).nice
    (x := y)
    (fun i => by rw [Code.back_side]; exact (H i).carry (E.side_ty i) h hq)
    (Stage.end_ok (c := c.sq) h (T := E) rfl)
    (hr.cast (Code.back_at_sq _ _ _)) e
  have hz := hz.cast (Code.back_at_sq _ _ _).symm
  obtain ⟨r', L, B, -⟩ := IsBack.exists hE hq hz
  obtain rfl := (B.carry rfl h hq).unique (c := c.sq) (hE.res (c.back h).sq).nice C
  exact ⟨z, L, B, hz, s⟩

/-- Links with the same sides and the same result of moving back are equal. -/
theorem IsBack.faithful (hq : c.world.Has q (.id E.ty a b)) {z z' : Value c.sq}
    {L L' : Value c.sq.sq} (H : IsBack E a b q z r L) (H' : IsBack E a b q z' r L')
    (e : ∀ i, z.res (c.side i) = z'.res (c.side i)) : z = z' := by
  have h : c.world.Has a E.ty := hq.regular.2.id_inv.2.1
  exact Carry.faithful (h := h) (E := E.res (c.back h).sq) (hE.res (c.back h).sq).nice
    (H.carry rfl h hq) (H'.carry rfl h hq) e

end Links

/-! ## The value at the start -/

/-- The value `y` of a term `t` over the value `z` of a path `q`, and a path `σ` from
`J C a s b q` to `t`, give the value `y'` of `s`.  The other values are the steps. -/
structure IsSource (D : Family c) (h : c.world.Has D.pt D.ty) {b q : Tm S}
    (hq : c.world.Has q (.id D.ty D.pt b)) (s t σ : Tm S) (z : Value c.sq) (y : Value c)
    (Y : Value (c.path h)) (κ : Value c.sq) (y₁ : Value c) (l v : Value c.sq)
    (W : Value (c.path h)) (m e : Value c.sq) (y' : Value c) : Prop where
  /-- The value of `refl a`. -/
  refl : IsRefl h D.code D.val Y κ
  /-- The value `y`, moved back along `σ`. -/
  back : IsBack ((D.along b q z).res (c.side true)) (.J D.mot D.pt s b q) t σ y y₁ l
  /-- The result, moved back along the value of `q`. -/
  ext : Ext (D.along b q z) true (.J D.mot D.pt s b q) y₁ v
  /-- Its lift to the path variable. -/
  lift : IsLift h hq (D.over h Y) ((D.over h Y).atEnd hq) (jOver D.mot D.pt s)
    (v.res (c.side false)) W m
  /-- The start of the lift, moved along `jBeta` and then along the value of `refl a`. -/
  ext' : Ext (D.along D.pt (.refl D.pt) κ) false s (((D.over h Y).res (c.base h)).move
    (.J D.mot D.pt s D.pt (.refl D.pt)) s (.jBeta D.mot D.pt s) (W.res (c.base h))) e
  /-- The value of `s`. -/
  eq : e.res (c.side true) = y'

namespace IsSource

variable {D : Family c} {h : c.world.Has D.pt D.ty} {b q s t σ : Tm S}
  {hq : c.world.Has q (.id D.ty D.pt b)} {z : Value c.sq} {x y : Value c}

theorem along_ty (hD : D.Good) (hz : (Code.id D.code D.pt b D.val x).Rt c (.id c) q (.path z)) :
    (D.along b q z).ty = D.mot.subst (inst₂ b q) := by
  rw [Family.along, hD.fam_ty (hD.at_along hz)]; rfl

theorem «exists» (hD : D.Good) (hz : (Code.id D.code D.pt b D.val x).Rt c (.id c) q (.path z))
    (hs : c.world.Has s (D.mot.subst (inst₂ D.pt (.refl D.pt))))
    (hσ : c.world.Has σ (.id (D.mot.subst (inst₂ b q)) (.J D.mot D.pt s b q) t))
    (hy : (D.fam c (.id c) b q x (.path z)).Rt c (.id c) t y) :
    ∃ Y κ y₁ l v W m e y', IsSource D h hq s t σ z y Y κ y₁ l v W m e y' ∧
      ∀ {Y κ}, IsRefl h D.code D.val Y κ →
        (D.fam c (.id c) D.pt (.refl D.pt) D.val (.path κ)).Rt c (.id c) s y' := by
  obtain ⟨Y, κ, R⟩ := IsRefl.exists (h := h) hD.code hD.ty hD.val
  have g := hD.along_good hz
  have hr := R.path_right hD.ty
  have g' := hD.along_good hr
  have gT := hD.over_good R
  have hσ' : c.world.Has σ (.id ((D.along b q z).res (c.side true)).ty
      (.J D.mot D.pt s b q) t) := by rwa [Code.side_ty, along_ty hD hz]
  obtain ⟨y₁, l, B, hy₁, -⟩ := IsBack.exists (g.res _).nice hσ' (hy.cast (hD.along_end hz))
  obtain ⟨v, V⟩ := Ext.exists g hy₁
  have hv := (g.res_var V.right (ρ := c.side false) rfl).cast (hD.along_start hz R hq).symm
  obtain ⟨W, m, L⟩ := gT.lift h hq (InductionOver.over_ok hD R hs) (x := v.res (c.side false))
    (by rw [jOver_inst₂]; exact hv)
  have hW := gT.res_right L.rt (c.base h)
  rw [show (jOver D.mot D.pt s).subst (c.base h).sub = _ from jOver_inst₂ _ _ _ _ _] at hW
  have hm := (gT.res (c.base h)).move_right (InductionOver.beta_ok hD R hs) hW
  obtain ⟨e, E⟩ := Ext.exists g' (hm.cast (InductionOver.start hD R))
  refine ⟨Y, κ, y₁, l, v, W, m, e, _, ⟨R, B, V, L, E, rfl⟩, fun R' => ?_⟩
  obtain ⟨rfl, rfl⟩ := R.unique hD.code R'
  exact (g'.res_var E.right (ρ := c.side true) rfl).cast (hD.along_end hr).symm

theorem unique (hD : D.Good) (hz : (Code.id D.code D.pt b D.val x).Rt c (.id c) q (.path z))
    {Y Y₂ W W₂ : Value (c.path h)} {κ κ₂ l l₂ v v₂ m m₂ e e₂ : Value c.sq}
    {y₁ y₂ y' y'' : Value c} (H : IsSource D h hq s t σ z y Y κ y₁ l v W m e y')
    (H' : IsSource D h hq s t σ z y Y₂ κ₂ y₂ l₂ v₂ W₂ m₂ e₂ y'') :
    Y = Y₂ ∧ κ = κ₂ ∧ y₁ = y₂ ∧ l = l₂ ∧ v = v₂ ∧ W = W₂ ∧ m = m₂ ∧ e = e₂ ∧ y' = y'' := by
  obtain ⟨H₁, H₂, H₃, H₄, H₅, rfl⟩ := H
  obtain ⟨H₁', H₂', H₃', H₄', H₅', rfl⟩ := H'
  have g := hD.along_good hz
  obtain ⟨rfl, rfl⟩ := H₁.unique hD.code H₁'
  obtain ⟨rfl, rfl⟩ := H₂.unique (g.res _).nice H₂'
  obtain rfl := H₃.unique g H₃'
  obtain ⟨rfl, rfl⟩ := H₄.unique (hD.over_good H₁) H₄'
  obtain rfl := H₅.unique (hD.along_good (H₁.path_right hD.ty)) H₅'
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lift_base (hD : D.Good) {Y W : Value (c.path h)} {κ l v m e : Value c.sq} {y₁ y' : Value c}
    (H : IsSource D h hq s t σ z y Y κ y₁ l v W m e y') :
    ((D.over h Y).res (c.base h)).Rt _ (.id _) (.J D.mot D.pt s D.pt (.refl D.pt))
      (W.res (c.base h)) := by
  have hW := (hD.over_good H.refl).res_right H.lift.rt (c.base h)
  rwa [show (jOver D.mot D.pt s).subst (c.base h).sub = _ from jOver_inst₂ _ _ _ _ _] at hW

theorem res (hD : D.Good) (hz : (Code.id D.code D.pt b D.val x).Rt c (.id c) q (.path z))
    (hs : c.world.Has s (D.mot.subst (inst₂ D.pt (.refl D.pt))))
    {Y W : Value (c.path h)} {κ l v m e : Value c.sq} {y₁ y' : Value c}
    (H : IsSource D h hq s t σ z y Y κ y₁ l v W m e y') (ρ : Map c' c) :
    IsSource (D.res ρ) (h.sub ρ.map) (hq.sub' ρ.map) (s.subst ρ.sub) (t.subst ρ.sub)
      (σ.subst ρ.sub) (z.res ρ.sq) (y.res ρ) (Y.res (Stage.over h ρ)) (κ.res ρ.sq) (y₁.res ρ)
      (l.res ρ.sq) (v.res ρ.sq) (W.res (Stage.over h ρ)) (m.res ρ.sq) (e.res ρ.sq) (y'.res ρ) := by
  have hW := H.lift_base hD
  obtain ⟨H₁, H₂, H₃, H₄, H₅, rfl⟩ := H
  have g := hD.along_good hz
  have hr := H₁.path_right hD.ty
  have gT := hD.over_good H₁
  refine ⟨H₁.res hD.code ρ, ?_, ?_, ?_, ?_, ?_⟩
  · have := H₂.res (g.res _).nice ρ
    rw [Code.res_res, ← Stage.side_comp, ← Code.res_res, Family.along_res hD hz] at this
    exact this
  · have := H₃.res g ρ
    rw [Family.along_res hD hz] at this
    exact this
  · have := H₄.res' gT ρ
    rw [Family.over_res hD H₁, jOver_subst, Value.res_res, ← Stage.side_comp, ← Value.res_res]
      at this
    exact this
  · have := H₅.res (hD.along_good hr) ρ
    rw [Family.along_res hD hr, ← (gT.res _).move_res (InductionOver.beta_ok hD H₁ hs) hW,
      InductionOver.start_res hD H₁, Value.res_res, ← Stage.over_base, ← Value.res_res] at this
    exact this
  · rw [Value.res_res, Stage.side_comp, ← Value.res_res]

theorem res_of (hD : D.Good) (hz : (Code.id D.code D.pt b D.val x).Rt c (.id c) q (.path z))
    (hs : c.world.Has s (D.mot.subst (inst₂ D.pt (.refl D.pt))))
    {Y W : Value (c.path h)} {κ l v m e : Value c.sq} {y₁ y' : Value c}
    (H : IsSource D h hq s t σ z y Y κ y₁ l v W m e y') (ρ : Map c' c) {D₁ : Family c'}
    {b₁ q₁ s₁ t₁ σ₁ : Tm S} (eD : D.res ρ = D₁) (eb : b.subst ρ.sub = b₁)
    (eq : q.subst ρ.sub = q₁) (es : s.subst ρ.sub = s₁) (et : t.subst ρ.sub = t₁)
    (eσ : σ.subst ρ.sub = σ₁) (h₁ : c'.world.Has D₁.pt D₁.ty)
    (hq₁ : c'.world.Has q₁ (.id D₁.ty D₁.pt b₁)) (n : Map (c'.path h₁) (c.path h))
    (hn : n.sub = DependentPath.lift (DependentPath.lift ρ.sub)) (hn' : n.fn = ρ.fn) :
    IsSource D₁ h₁ hq₁ s₁ t₁ σ₁ (z.res ρ.sq) (y.res ρ) (Y.res n) (κ.res ρ.sq) (y₁.res ρ)
      (l.res ρ.sq) (v.res ρ.sq) (W.res n) (m.res ρ.sq) (e.res ρ.sq) (y'.res ρ) := by
  subst eD eb eq es et eσ
  obtain rfl : n = Stage.over h ρ :=
    Map.ext (World.Hom.ext (hn.trans (Stage.over_sub h ρ).symm)) hn'
  exact H.res hD hz hs ρ

end IsSource

end ComputationalPaths.DependentPath
