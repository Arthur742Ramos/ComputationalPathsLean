/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.SoundExtEta

/-!
# The law for the two value rules holds

* `ev_reflFam`, `ev_fnExt_reflFam`: the family of the trivial paths of a function, and the path that
  extensionality gives for it.
* `ev_fnExtBeta`: the value of the step `fnExtBeta`, without a twist.
* `ev_valueRuleRefl`: the value of the path that the simple value rule gives.  It is the value of
  the step `fnExtBeta` composed with two trivial paths, so the path `units` connects them.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open TypedPath
variable {K L M N : St} {G : Graph.{u}} {S : Families.{u} G} {I : Interp.{u, v} G}
variable {ρ : Env.{v + 1} K} {W : T.{v + 1} K} {X : T.{v + 1} K} {Y : TFam X}
variable {A B : Exp S .ty} {t t' : Tm S} {φ ψ : Sec (X.pi Y).fm.toPre}

/-- The path from the computed value, at a constant path. -/
theorem un_kon (c : Sec W.fm.toPre) :
    Dv.mk _ (un (kon c)) = strp (W.sub pr |>.path (c.sub pr) (c.sub pr))
      (kon (X := W.sub pr) (c.sub pr)) :=
  (un_dv _).symm.trans (strp_congr (conn_kon c))

/-- The computed value at a constant path. -/
theorem mv_kon (c : Sec W.fm.toPre) : Dv.mk _ (mv (kon c)) = ⟨_, tcon (kon c)⟩ :=
  (mv_dv _).symm.trans (str_congr
    (congrArg ((W.sub pr).path (c.sub pr)) (line_const (X := W.fm) c)) (conn_left (kon c)))

theorem ev_reflFam (hA : EvT I ρ A X) (hf : EvM I ρ t ⟨_, φ⟩) :
    EvM I ρ (Tm.reflFam A B t) ⟨_, skon φ⟩ := .lam hA fun f u =>
  EvM.cast (.refl (ev_appVar hf f u)) (dv_val (kon _)).symm

theorem ev_fnExt_reflFam (hF : I.tF = Tw.one _) (hA : EvT I ρ A X) (hB : EvF I ρ X B Y)
    (hf : EvM I ρ t ⟨_, φ⟩) : EvM I ρ (.fnExt A B t t (Tm.reflFam A B t)) ⟨_, kon φ⟩ := by
  obtain ⟨q, hq, e⟩ := ev_fnExt (A := A) hB hf hf (ev_reflFam hA hf)
  cases (e hF).trans (sext_skon φ)
  exact hq

theorem atp_skon (φ : Sec (X.pi Y).fm.toPre) (f : L → K) (u : X.el f) :
    atp (skon φ) f u = kon (atp φ f u) := (kon (atp φ f u)).sec_val id

/-- The value of the step `fnExtBeta`, without a twist. -/
theorem ev_fnExtBeta (hV : I.tV = Tw.one _) (hB : EvF I ρ X B Y) {h a : Tm S} (u : X.el id)
    (q : Sec ((Y.at' id u).path (atp φ id u) (atp ψ id u)).fm.toPre)
    (hq : EvM I ρ (.app h a) ⟨_, q⟩) :
    EvM I ρ (.fnExtBeta A B t t' h a) ⟨_, un q⟩ := by
  cases e : isB B with
  | false => exact EvM.cast (.fnExtBeta e hq) (un_dv _)
  | true =>
    obtain rfl := isB_eq e
    obtain rfl : Y = T.const _ (I.base K) := TFam.ext fun f u => Ev.uniq (k := .ty) (hB f u) .base
    refine EvM.cast (.fnExtBetaT hq (un_dv _)) (congrArg (Dv.mk _) (act_one _ ?_ _))
    intro L x r a; rw [hV]; rfl

section
variable (hF : I.tF = Tw.one _) (hA : EvT I ρ A X) (hB : EvF I ρ X B Y)
  (hf : EvM I ρ t ⟨_, φ⟩) {a : Tm S} {x : Sec X.fm.toPre} (ha : EvM I ρ a ⟨X, x⟩)
include hB hf ha

theorem ev_pathsAt : EvT I ρ (Ty.pathsAt B t t a)
    ((Y.at' id (x.val id)).path (atp φ id (x.val id)) (atp φ id (x.val id))) :=
  .id (Ev.inst (k := .ty) ha (hB.at x)) (.app hf ha) (.app hf ha)

/-- The value at an element of a path with the value `kon φ`. -/
theorem ev_valueAt_kon {p : Tm S} (hp : EvM I ρ p ⟨_, kon φ⟩) : EvM I ρ (Tm.valueAt B t t p a)
    ⟨_, mv (kon (atp φ id (x.val id)))⟩ :=
  EvM.cast (ev_valueAt' (t' := t) (η := skon φ) hB ha hf
    (EvM.cast hp (congrArg (Dv.mk _) (sext_skon φ).symm)))
      (congrArg (fun w => Dv.mk _ (mv (W := Y.at' id (x.val id)) w)) (atp_skon φ _ _))

theorem ev_valueAlong {q s : Tm S} (hq : EvM I ρ q ⟨_, kon φ⟩) (hs : EvM I ρ s ⟨_, kon (kon φ)⟩) :
    EvM I ρ (Tm.valueAlong B t a q s) ⟨_, mv (kon (mv (kon (atp φ id (x.val id)))))⟩ := by
  refine EvM.cast (ev_map (ev_pathsAt hB hf ha) hq hs
    (kon (mv (kon (atp φ id (x.val id))))) ?_) (mv_dv _)
  refine Ev.env (k := .tm) (EvM.cast (Ev.sub (k := .tm) (ev_valueAt_kon
    (ρ := cons ⟨_, kon (kon φ)⟩ (cons ⟨_, kon φ⟩ ρ)) (EvF.wk (EvF.wk hB _) _)
      (Ev.wk (k := .tm) _ (Ev.wk (k := .tm) _ hf)) (Ev.wk (k := .tm) _ (Ev.wk (k := .tm) _ ha))
        .var) pr) ?_) (extP_kon _ _).symm
  exact congrArg (Dv.mk _) (line_const (X := ((Y.at' id (x.val id)).path _ _).fm) _).symm

include hA

omit hB in
theorem ev_reflFam_app :
    EvM I ρ (.app (Tm.reflFam A B t) a) ⟨_, kon (atp φ id (x.val id))⟩ :=
  EvM.cast (.app (ev_reflFam hA hf) ha) (congrArg (Dv.mk _) (atp_skon φ _ _))

theorem ev_valueRefl : EvM I ρ (Tm.valueRefl A B t a) ⟨_, tr' (un (kon (atp φ id (x.val id))))
    (mv (kon (kon (atp φ id (x.val id)))))⟩ := by
  have hc : EvM I ρ (.app t a) ⟨_, atp φ id (x.val id)⟩ := .app hf ha
  have hr : EvM I ρ (.app (Tm.reflFam A B t) a) ⟨_, kon (atp φ id (x.val id))⟩ :=
    ev_reflFam_app hA hf ha
  have hP := ev_pathsAt hB hf ha
  refine ev_trans' hP (ev_valueAt_kon hB hf ha (.refl hf)) ?_ ?_
  · exact EvM.cast (.jBeta (.refl hc))
      (un_kon (W := Y.at' id (x.val id)) (atp φ id (x.val id))).symm
  · refine EvM.cast (ev_J_refl (.id (Ev.wk (k := .ty) _ (Ev.wk (k := .ty) _ hP)) .var
      (Ev.wk (k := .tm) _ (Ev.wk (k := .tm) _ hr))) ?_ (.refl hr)) (mv_kon _).symm
    refine .lamBeta ha (.refl ?_)
    exact Ev.env (k := .tm) (ev_appVar hf id (x.val id)) (ext_id _ _ _)

include hF

/-- **The value of the path that the simple value rule gives.** -/
theorem ev_valueRuleRefl : EvM I ρ (Tm.valueRuleRefl A B t a)
    ⟨_, tr' (mv (kon (mv (kon (atp φ id (x.val id))))))
      (tr' (un (kon (atp φ id (x.val id)))) (mv (kon (kon (atp φ id (x.val id))))))⟩ := by
  have hq := ev_fnExt_reflFam hF hA hB hf
  exact ev_trans' (ev_pathsAt hB hf ha) (ev_valueAt_kon hB hf ha hq)
    (ev_valueAlong hB hf ha hq (.fnExtRefl hf)) (ev_valueRefl hA hB hf ha)
end

end ComputationalPaths.DependentPath.Corner
