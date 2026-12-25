/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.SourceValue

/-!
# Links between sources

`IsSource` is bijective on links: every link between two results comes from exactly one link between
the given values (`IsSource.full`, `IsSource.faithful`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

/-! ## Links between sources -/

namespace Family

variable (D : Family c.sq)

/-- One side of a family over two copies of the corners. -/
noncomputable def side (i : Bool) : Family c where
  ty := D.ty
  code := D.code.res (c.side i)
  pt := D.pt
  val := D.val.res (c.side i)
  mot := D.mot
  fam c'' τ := D.fam c'' ((c.side i).comp τ)

theorem res_side (i : Bool) : D.res (c.side i) = D.side i := by
  rw [res, side, Stage.sub_side, lift_var, lift_var, Exp.subst_var, Exp.subst_var, Exp.subst_var]

variable {D}

theorem Good.side (hD : D.Good) (i : Bool) : (D.side i).Good := D.res_side i ▸ hD.res (c.side i)

theorem along_side (hD : D.Good) {b q : Tm S} {y : Value c.sq} {z : Value c.sq.sq}
    (hz : (Code.id D.code D.pt b D.val y).Rt c.sq (.id _) q (.path z)) (i : Bool) :
    (D.along b q z).res (c.first i) = (D.side i).along b q (z.res (c.first i)) := by
  have := along_res hD hz (c.side i)
  rwa [res_side, Stage.sub_side, Exp.subst_var, Exp.subst_var] at this

theorem over_side (hD : D.Good) {h : c.world.Has D.pt D.ty} {Y : Value (c.path h).sq}
    {κ : Value c.sq.sq} (H : IsRefl (c := c.sq) h D.code D.val Y κ) (i : Bool) :
    (D.over (c := c.sq) h Y).res ((c.path h).side i) =
      (D.side i).over h (Y.res ((c.path h).side i)) := by
  refine (hD.fam_res (c'' := c.path h) (hD.at_over H) ((c.path h).side i)).symm.trans ?_
  refine congrArg (fun v => D.fam (c.path h) ((c.side i).comp (c.back h)) (.var 1) (.var 0)
    (Y.res ((c.path h).side i)) v) ((Value.res_path _ _).trans (congrArg Value.path ?_))
  exact (Value.res_res Y _ _).trans ((congrArg Y.res (Stage.pr_comp ((c.path h).side i))).trans
    (Value.res_res Y _ _).symm)

/-- The sides of a path are paths between the sides. -/
theorem Good.id_side (hD : D.Good) {b q : Tm S} {y : Value c.sq} {z : Value c.sq.sq}
    (hz : (Code.id D.code D.pt b D.val y).Rt c.sq (.id _) q (.path z)) (i : Bool) :
    (Code.id (D.side i).code (D.side i).pt b (D.side i).val (y.res (c.side i))).Rt c (.id c) q
      (.path (z.res (c.first i))) := by
  have hG : (Code.id D.code D.pt b D.val y).Good :=
    ⟨hD.code, hD.val, (hD.at_end hz).1.cast (Code.res_id _).symm⟩
  have := hG.res_var hz (ρ := c.side i) rfl
  simp only [Code.res, Stage.sub_side, Exp.subst_var] at this
  exact this

end Family

theorem IsLift.cast {A : Ty S} {a b p u : Tm S} {h : c.world.Has a A}
    {hp : c.world.Has p (.id A a b)} {T T' : Code (c.path h)} {Q Q' : Code c.sq} {x : Value c}
    {Y : Value (c.path h)} {κ : Value c.sq} (H : IsLift h hp T Q u x Y κ) (e : T = T')
    (e' : Q = Q') : IsLift h hp T' Q' u x Y κ := e ▸ e' ▸ H

theorem IsRefl.side {T : Code c.sq} (hT : T.Good) {A : Ty S} {a : Tm S} {h : c.world.Has a A}
    {x : Value c.sq} {Y : Value (c.path h).sq} {κ : Value c.sq.sq}
    (H : IsRefl (c := c.sq) h T x Y κ) (i : Bool) :
    IsRefl h (T.res (c.side i)) (x.res (c.side i)) (Y.res ((c.path h).side i))
      (κ.res (c.first i)) := by
  have H' := IsLift.side (E := T.res (c.back h).sq) (hT.res _).nice
    (IsLift.cast (c := c.sq) H rfl (Code.back_atEnd (c := c.sq) T h _).symm) i
  exact H'.cast (Code.back_side _ _ _)
    ((congrArg (fun T : Code (c.path h) => T.atEnd _) (Code.back_side _ _ _)).trans
      (Code.back_atEnd _ h _))

theorem Code.side_at_sq {A : Ty S} {a b p : Tm S} (h : c.world.Has a A)
    (hp : c.world.Has p (.id A a b)) (E : Code (c.path h).sq) (i : Bool) :
    (E.res (c.at h hp).sq).res (c.side i) = (E.res ((c.path h).side i)).res (c.at h hp) := by
  rw [Code.res_res, Code.res_res, Stage.side_comp]

theorem Code.side_side (E : Code c.sq.sq) (e i : Bool) :
    (E.res (c.sq.side e)).res (c.side i) = (E.res (c.first i)).res (c.side e) := by
  rw [Code.res_res, Code.res_res]
  exact congrArg E.res (Stage.side_comp (c.side i) e).symm

theorem Value.side_side (z : Value c.sq.sq) (e i : Bool) :
    (z.res (c.sq.side e)).res (c.side i) = (z.res (c.first i)).res (c.side e) := by
  rw [Value.res_res, Value.res_res]
  exact congrArg z.res (Stage.side_comp (c.side i) e).symm

namespace IsSource

section

variable {D : Family c.sq} {h : c.world.Has D.pt D.ty} {b q s t σ : Tm S}
  {hq : c.world.Has q (.id D.ty D.pt b)} {z : Value c.sq.sq}

/-- The sides of a source are the sources of the sides. -/
theorem side {x y : Value c.sq} (hD : D.Good)
    (hz : (Code.id D.code D.pt b D.val x).Rt c.sq (.id _) q (.path z))
    (hs : c.world.Has s (D.mot.subst (inst₂ D.pt (.refl D.pt))))
    {Y W : Value (c.path h).sq} {κ l v m e : Value c.sq.sq} {y₁ y' : Value c.sq}
    (H : IsSource (c := c.sq) D h hq s t σ z y Y κ y₁ l v W m e y') (i : Bool) :
    IsSource (D.side i) h hq s t σ (z.res (c.first i)) (y.res (c.side i))
      (Y.res ((c.path h).side i)) (κ.res (c.first i)) (y₁.res (c.side i)) (l.res (c.first i))
      (v.res (c.first i)) (W.res ((c.path h).side i)) (m.res (c.first i)) (e.res (c.first i))
      (y'.res (c.side i)) :=
  H.res_of (c := c.sq) hD hz hs (c.side i) (D.res_side i) (Exp.subst_var _) (Exp.subst_var _)
    (Exp.subst_var _) (Exp.subst_var _) (Exp.subst_var _) h hq ((c.path h).side i)
    (show .var = DependentPath.lift (DependentPath.lift .var) by rw [lift_var, lift_var]) rfl

/-- **Every link between sources comes from a link.** -/
theorem full {x : Value c.sq} (hD : D.Good)
    (hz : (Code.id D.code D.pt b D.val x).Rt c.sq (.id _) q (.path z))
    (hs : c.world.Has s (D.mot.subst (inst₂ D.pt (.refl D.pt))))
    (hσ : c.world.Has σ (.id (D.mot.subst (inst₂ b q)) (.J D.mot D.pt s b q) t))
    {Y W : Bool → Value (c.path h)} {κ l v m e : Bool → Value c.sq} {y y₁ y' : Bool → Value c}
    (H : ∀ i, IsSource (D.side i) h hq s t σ (z.res (c.first i)) (y i) (Y i) (κ i) (y₁ i) (l i)
      (v i) (W i) (m i) (e i) (y' i)) {r : Value c.sq}
    (hr : ∀ {Y κ}, IsRefl (c := c.sq) h D.code D.val Y κ →
      (D.fam c.sq (.id _) D.pt (.refl D.pt) D.val (.path κ)).Rt c.sq (.id _) s r)
    (er : ∀ i, r.res (c.side i) = y' i) :
    ∃ w Y κ y₁ l v W m e, IsSource (c := c.sq) D h hq s t σ z w Y κ y₁ l v W m e r ∧
      (D.fam c.sq (.id _) b q x (.path z)).Rt c.sq (.id _) t w ∧
        ∀ i, w.res (c.side i) = y i := by
  obtain ⟨Y', κ', R⟩ := IsRefl.exists (c := c.sq) (h := h) hD.code hD.ty hD.val
  have hR := R.path_right hD.ty
  have g := hD.along_good hz
  have g' := hD.along_good hR
  have gT := hD.over_good R
  have eR : ∀ i, Y i = Y'.res ((c.path h).side i) ∧ κ i = κ'.res (c.first i) := fun i =>
    (H i).refl.unique (hD.code.res _) (R.side hD.code i)
  obtain rfl : Y = fun i => Y'.res ((c.path h).side i) := funext fun i => (eR i).1
  obtain rfl : κ = fun i => κ'.res (c.first i) := funext fun i => (eR i).2
  have o := fun i => Family.over_side hD R i
  have oB : ∀ i, ((D.over (c := c.sq) h Y').res (c.base h).sq).res (c.side i) =
      ((D.side i).over h (Y'.res ((c.path h).side i))).res (c.base h) := fun i =>
    (Code.side_at_sq h _ _ i).trans (congrArg (Code.res · (c.base h)) (o i))
  have hβ := InductionOver.beta_ok (c := c.sq) hD R hs
  -- the lift over the path of `refl a`
  obtain ⟨w₀, E, HE, eE, -, s₀⟩ := Ext.full (e := false) (t := s) (r := r) g'
    (x := fun i => ((D.side i).over h (Y'.res ((c.path h).side i))).res (c.base h) |>.move
      (.J D.mot D.pt s D.pt (.refl D.pt)) s (.jBeta D.mot D.pt s) ((W i).res (c.base h))) (y := e)
    (fun i => by rw [Family.along_side hD hR]; exact (H i).ext')
    ((hr R).cast (hD.along_end hR)) (fun i => (er i).trans (H i).eq.symm)
  -- the start of the lift over the path variable
  obtain ⟨w₁, r₁, s₁, e₁⟩ := Code.Good.move_full (gT.res (c.base h).sq) hβ
    (x := fun i => (W i).res (c.base h)) (r := w₀)
    (fun i => ((H i).lift_base (hD.side i)).cast (oB i))
    ((g'.res_var HE.right (ρ := c.sq.side false) rfl).cast' HE.side.symm
      (InductionOver.start (c := c.sq) hD R).symm)
    (fun i => (s₀ i).trans (by rw [oB i]))
  -- the value at the end of the path
  obtain ⟨w₂, ⟨V, K, HL, eV⟩, r₂, s₂⟩ := Carry.full (h := h) (hp := hq)
    (hp' := .refl h.regular.2 h) gT.nice (u := jOver D.mot D.pt s)
    (x := fun i => (v i).res (c.side false)) (y := fun i => (W i).res (c.base h)) (r := w₁)
    (fun i => ⟨W i, m i, (H i).lift.cast (o i).symm (congrArg (Code.atEnd · hq) (o i).symm), rfl⟩)
    (InductionOver.over_ok (c := c.sq) hD R hs) (by rw [jOver_inst₂]; exact r₁) s₁
  rw [jOver_inst₂] at r₂
  -- the value along `z`
  have oz := fun i => Family.along_side hD hz i
  obtain ⟨w₃, G, HG, eG, -, s₃⟩ := Ext.full (e := true) (t := .J D.mot D.pt s b q) (r := w₂) g
    (x := y₁) (y := v) (fun i => by rw [oz]; exact (H i).ext)
    (r₂.cast (hD.along_start hz R hq)) (fun i => s₂ i)
  -- the value moved along `σ`
  have hσ' : c.world.Has σ (.id ((D.along b q z).res (c.sq.side true)).ty
      (.J D.mot D.pt s b q) t) := by rwa [Code.side_ty, along_ty hD hz]
  obtain ⟨w₄, L, B, r₄, s₄⟩ := IsBack.full (g.res (c.sq.side true)) hσ' (r := w₃)
    (x := y₁) (y := y) (l := l)
    (fun i => by rw [Code.side_side, oz]; exact (H i).back)
    ((g.res_var HG.right (ρ := c.sq.side true) rfl).cast' HG.side.symm rfl) s₃
  refine ⟨w₄, Y', κ', w₃, L, G, V, K, E, ⟨R, B, HG, ?_, ?_, eE⟩, r₄.cast (hD.along_end hz).symm, s₄⟩
  · rw [show G.res (c.sq.side false) = w₂ from eG]; exact HL
  · rw [show V.res (Stage.base c.sq h) = w₁ from eV]; exact e₁.symm ▸ HE

/-- **Links with the same sides and the same source are equal.** -/
theorem faithful {x : Value c.sq} (hD : D.Good)
    (hz : (Code.id D.code D.pt b D.val x).Rt c.sq (.id _) q (.path z))
    (hs : c.world.Has s (D.mot.subst (inst₂ D.pt (.refl D.pt))))
    (hσ : c.world.Has σ (.id (D.mot.subst (inst₂ b q)) (.J D.mot D.pt s b q) t))
    {Y W Y' W' : Value (c.path h).sq} {κ l v m e κ' l' v' m' e' : Value c.sq.sq}
    {y₁ y₂ y y' r : Value c.sq}
    (H : IsSource (c := c.sq) D h hq s t σ z y Y κ y₁ l v W m e r)
    (H' : IsSource (c := c.sq) D h hq s t σ z y' Y' κ' y₂ l' v' W' m' e' r)
    (hy : ∀ i, y.res (c.side i) = y'.res (c.side i)) : y = y' := by
  have g := hD.along_good hz
  have K := fun i => (H.side hD hz hs i).unique (hD.side i) (hD.id_side hz i)
    ((hy i).symm ▸ H'.side hD hz hs i)
  obtain ⟨rfl, rfl⟩ := H.refl.unique (c := c.sq) hD.code H'.refl
  have hR := H.refl.path_right hD.ty
  have g' := hD.along_good hR
  have gT := hD.over_good H.refl
  have hβ := InductionOver.beta_ok (c := c.sq) hD H.refl hs
  have e₀ : e = e' := by
    refine Ext.unique g' (H.ext'.other true) ?_
    rw [H.eq, ← H'.eq]; exact H'.ext'.other true
  subst e₀
  have e₁ : W.res (c.base h).sq = W'.res (c.base h).sq := by
    refine Code.Good.move_faithful (gT.res (c.base h).sq) hβ (H.lift_base hD) (H'.lift_base hD)
      (fun i => ?_) (H.ext'.side.symm.trans H'.ext'.side)
    rw [Value.res_res, Value.res_res, Stage.side_comp, ← Value.res_res, ← Value.res_res]
    exact congrArg (Value.res · (c.base h)) (K i).2.2.2.2.2.1
  have e₂ : v.res (c.sq.side false) = v'.res (c.sq.side false) := by
    refine Carry.faithful (h := h) (hp := hq) (hp' := .refl h.regular.2 h) gT.nice
      (r := W.res (c.base h).sq) ⟨W, m, H.lift, rfl⟩ ⟨W', m', H'.lift, e₁.symm⟩ fun i => ?_
    rw [Value.side_side, Value.side_side]
    exact congrArg (Value.res · (c.side false)) (K i).2.2.2.2.1
  obtain ⟨rfl, -⟩ := Ext.faithful g H.ext H'.ext e₂
  have hσ' : c.world.Has σ (.id ((D.along b q z).res (c.sq.side true)).ty
      (.J D.mot D.pt s b q) t) := by rwa [Code.side_ty, along_ty hD hz]
  exact IsBack.faithful (g.res (c.sq.side true)) hσ' H.back H'.back hy

end

end IsSource

end ComputationalPaths.DependentPath
