/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ValueRuleDiagonal

/-!
# Points with a family of paths to fixed points

Let `W z` be a point of `X` for each `z : Z`.  The type `Σ (x : X), Π (z : Z), x = W z`
(`Ty.cone`) consists of the points of `X` with a family of paths to the points `W z`.  This file
collects the laws of such points that do not use the value rule.

* `Connected.leg_natural`: a path between two such points respects the paths to `W z`.
* `Connected.leg_pair`: the paths of a pair are the given ones, after the beta step.
* `Connected.conePair`: two pairs whose paths to `W z` differ by a path between their points are
  connected.  Here extensionality is used for `Π (z : Z)`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World CategoryTheory
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' : World S R} {A B X Z : Ty S}
variable {a b c f g m m' p q r s t u v v' w w' W : Tm S}

/-- Connected terms stay connected in a longer context. -/
theorem Connected.weaken (e : Connected R Δ.ctx X s t) (hA : Derivable R (ty Δ.ctx A)) :
    Connected R (Δ.more hA).ctx X.wk s.wk t.wk := by
  have := Connected.sub e (Hom.drop hA)
  rwa [subst_drop, subst_drop, subst_drop] at this

/-- Terms under a binder that are connected at the start of a path are connected at its end. -/
theorem Connected.along_under (hF : S.Functions) (hp : Δ.Has p (.id X a b)) (ha : Δ.Has a X)
    (hA : Derivable R (ty (Δ.path ha).ctx A)) (hs : ((Δ.path ha).more hA).Has s B)
    (ht : ((Δ.path ha).more hA).Has t B)
    (e : Connected R (A.subst (inst₂ a (.refl a)) :: Δ.ctx) (B.subst (lift (inst₂ a (.refl a))))
      (s.subst (lift (inst₂ a (.refl a)))) (t.subst (lift (inst₂ a (.refl a))))) :
    Connected R (A.subst (inst₂ b p) :: Δ.ctx) (B.subst (lift (inst₂ b p)))
      (s.subst (lift (inst₂ b p))) (t.subst (lift (inst₂ b p))) := by
  have hB := hs.regular.2
  have at_ : ∀ {b p : Tm S} (_ : Δ.Has p (.id X a b)),
      Derivable R (ty Δ.ctx (A.subst (inst₂ b p))) ∧ ∀ {r : Tm S}, ((Δ.path ha).more hA).Has r B →
      Derivable R (tm (A.subst (inst₂ b p) :: Δ.ctx) (r.subst (lift (inst₂ b p)))
        (B.subst (lift (inst₂ b p)))) := fun {b p} hp => by
    have hA' := hA.subStable _ _ Δ.ok (Hom.at ha hp).ok
    exact ⟨hA', fun hr => hr.sub (Hom.under (Hom.at ha hp) hA hA')⟩
  obtain ⟨hA₀, k₀⟩ := at_ (.refl ha.regular.2 ha)
  obtain ⟨hA₁, k₁⟩ := at_ hp
  have hB₀ := (k₀ hs).regular.2
  have hB₁ := (k₁ hs).regular.2
  have := Connected.along hp ha (T := .pi A B) (.lam hF hA hB hs) (.lam hF hA hB ht)
    (.lam_congr hF Δ.ok hA₀ hB₀ (k₀ hs) (k₀ ht) e)
  have H := (connected_pi_iff hF Δ.ok hA₁ hB₁ this.has.1 this.has.2).1 this
  exact (Connected.flip (Δ := Δ.more hA₁) (.lam_app_var hF Δ.ok hA₁ hB₁ (k₁ hs))).then
    (Connected.then (Δ := Δ.more hA₁) H (.lam_app_var hF Δ.ok hA₁ hB₁ (k₁ ht)))

/-! ## Families of paths into fixed points -/

/-- For a family `W` of points of `X` over `Z`: the type of the families of paths from a new point
of `X` to the points `W z`. -/
def Ty.cone (Z X : Ty S) (W : Tm S) : Ty S :=
  .pi Z.wk (.id X.wk.wk (.var 1) (W.ren (liftRen Nat.succ)))

theorem Exp.ren_lift_inst {i : Kind} (t : Exp S i) (v : Tm S) :
    (t.ren (liftRen Nat.succ)).subst (lift (inst v)) = t := by
  rw [Exp.subst_ren]
  exact (Exp.subst_congr _ (by rintro (_ | i) <;> rfl)).trans (Exp.subst_var _)

theorem Ty.cone_inst (Z X : Ty S) (W v : Tm S) :
    (Ty.cone Z X W).subst (inst v) = .pi Z (.id X.wk v.wk W) := by
  simp only [Ty.cone, Exp.subst, wk_subst_lift, Exp.wk_inst, Exp.ren_lift_inst, lift_succ,
    inst_zero]

theorem Ty.cone_subst (Z X : Ty S) (W : Tm S) (σ : Nat → Tm S) :
    (Ty.cone Z X W).subst (lift σ) = Ty.cone (Z.subst σ) (X.subst σ) (W.subst (lift σ)) := by
  simp only [Ty.cone, Exp.subst, wk_subst_lift]
  congr 2
  rw [Exp.subst_ren, Exp.ren_subst]
  exact Exp.subst_congr _ (by
    rintro (_ | i)
    · rfl
    · exact ((Exp.ren_ren (σ i) Nat.succ Nat.succ).trans
        (Exp.ren_ren (σ i) Nat.succ (liftRen Nat.succ)).symm))

theorem Ty.cone_ok (hF : S.Functions) (hX : Derivable R (ty Δ.ctx X))
    (hZ : Derivable R (ty Δ.ctx Z)) (hW : (Δ.more hZ).Has W X.wk) :
    Derivable R (ty (Δ.more hX).ctx (Ty.cone Z X W)) := by
  have hc := (Δ.more hX).ok
  have hZ' := hZ.wk_ty hc
  have hc' := hc.cons hZ'
  refine .pi hF hZ' (.id ((hX.wk_ty hc).wk_ty hc') (.var hc' (.succ .zero)) ?_)
  have := hW.renStable _ _ hc' ((RenOk.wk Δ.ctx X).lift Z)
  rwa [show X.wk.ren (liftRen Nat.succ) = X.wk.wk by
    rw [Exp.wk, Exp.wk, Exp.ren_ren, Exp.ren_ren]; rfl] at this

/-- The path to `W z` in a point of `X` with a family of paths. -/
def Tm.leg (w : Tm S) : Tm S := .app (Exp.snd w).wk (.var 0)

theorem Tm.leg_subst (w : Tm S) (σ : Nat → Tm S) :
    (Tm.leg w).subst (lift σ) = Tm.leg (w.subst σ) := by
  change Exp.app ((Exp.snd w).wk.subst (lift σ)) (.var 0) = _
  rw [wk_subst_lift]; rfl

section Cones

variable (hF : S.Functions) (hX : Derivable R (ty Δ.ctx X)) (hZ : Derivable R (ty Δ.ctx Z))
  (hW : (Δ.more hZ).Has W X.wk)
include hF hX hZ hW

theorem Ty.cones_ok : Derivable R (ty Δ.ctx (.sig X (Ty.cone Z X W))) :=
  .sig hX (Ty.cone_ok hF hX hZ hW)

omit hF hX hW in
theorem World.Has.leg (hw : Δ.Has w (.sig X (Ty.cone Z X W))) :
    (Δ.more hZ).Has (Tm.leg w) (.id X.wk (Exp.fst w).wk W) := by
  have := World.Has.snd₂ hw
  rw [Ty.cone_inst] at this
  exact World.Has.app_var₁ this

theorem World.Has.conePair (ht : (Δ.more hZ).Has t (.id X.wk v.wk W)) (hv : Δ.Has v X) :
    Δ.Has (.pair (Ty.cone Z X W) v (.lam Z (.id X.wk v.wk W) t)) (.sig X (Ty.cone Z X W)) :=
  .pair hX (Ty.cone_ok hF hX hZ hW) hv (by
    rw [Ty.cone_inst]; exact .lam hF hZ ht.regular.2 ht)

/-- The paths to `W z` follow a path between points with families of paths. -/
theorem Connected.leg_natural (hm : Δ.Has m (.id (.sig X (Ty.cone Z X W)) w w')) :
    Connected R (Δ.more hZ).ctx (.id X.wk (Exp.fst w).wk W)
      (Tm.trans X.wk (Exp.fst w).wk (Exp.fst w').wk W (Tm.ap X (.fst (.var 0)) w w' m).wk
        (Tm.leg w')) (Tm.leg w) := by
  have hw : Δ.Has w _ := hm.regular.2.id_inv.2.1
  let D := Δ.path hw
  let β := Hom.back hw
  have hX' : Derivable R (ty D.ctx (X.subst β.sub)) := hX.subStable _ _ D.ok β.ok
  have hZ' : Derivable R (ty D.ctx (Z.subst β.sub)) := hZ.subStable _ _ D.ok β.ok
  have hW' : (D.more hZ').Has (W.subst (lift β.sub)) (X.subst β.sub).wk :=
    hW.sub' (Hom.under β hZ hZ') (wk_subst_lift _ _)
  have eN : (Exp.sig X (Ty.cone Z X W)).wk.wk = .sig (X.subst β.sub)
      (Ty.cone (Z.subst β.sub) (X.subst β.sub) (W.subst (lift β.sub))) := by
    rw [← Hom.subst_back _ hw, Exp.subst, Ty.cone_subst]
  have hp := Hom.path_ok hw
  rw [eN] at hp
  have hN' := Ty.cones_ok hF hX' hZ' hW'
  have hf : (D.more hN').Has (.fst (.var 0)) (X.subst β.sub).wk := by
    exact World.Has.fst₂ (B := (Ty.cone (Z.subst β.sub) (X.subst β.sub)
      (W.subst (lift β.sub))).ren (liftRen Nat.succ)) (more_var hN')
  have hw₀ := hp.regular.2.id_inv.2.1
  have hw₁ := hp.regular.2.id_inv.2.2
  have h₁ : (D.more hZ').Has (Tm.ap (X.subst β.sub) (.fst (.var 0)) w.wk.wk (.var 1) (.var 0)).wk
      (.id (X.subst β.sub).wk (Exp.fst w.wk.wk).wk (Exp.fst (.var 1)).wk) :=
    Has.more (World.Has.ap₁ (hY := hN') hX' hf hp) hZ'
  have h₂ := World.Has.leg hZ' hw₀
  have h₃ := World.Has.leg hZ' hw₁
  have h₄ := World.Has.trans₂ (Δ := D.more hZ') h₁ h₃
  have eT : ∀ {b p : Tm S}, (Exp.id (X.subst β.sub).wk (Exp.fst w.wk.wk).wk
      (W.subst (lift β.sub))).subst (lift (inst₂ b p)) = .id X.wk (Exp.fst w).wk W := by
    intro b p
    simp only [Exp.subst, wk_subst_lift, β, back_inst₂_lift, back_inst₂, Exp.wk_wk_inst₂]
  have eL : ∀ {b p : Tm S}, (Tm.trans (X.subst β.sub).wk (Exp.fst w.wk.wk).wk
      (Exp.fst (.var 1)).wk (W.subst (lift β.sub))
      (Tm.ap (X.subst β.sub) (.fst (.var 0)) w.wk.wk (.var 1) (.var 0)).wk
      (Tm.leg (.var 1))).subst (lift (inst₂ b p)) = Tm.trans X.wk (Exp.fst w).wk (Exp.fst b).wk W
        (Tm.ap X (.fst (.var 0)) w b p).wk (Tm.leg b) := fun {b p} => by
    simp only [Tm.trans_subst, Exp.subst, wk_subst_lift, β, back_inst₂_lift, back_inst₂,
      Tm.leg_subst, Tm.ap_subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero, lift_zero]
  have eR : ∀ {b p : Tm S}, (Tm.leg w.wk.wk).subst (lift (inst₂ b p)) = Tm.leg w := fun {b p} => by
    rw [Tm.leg_subst, Exp.wk_wk_inst₂]
  have eZ : ∀ {b p : Tm S}, (Z.subst β.sub).subst (inst₂ b p) = Z := back_inst₂ _ _ _ _
  have hf₀ : (Δ.more (Ty.cones_ok hF hX hZ hW)).Has (.fst (.var 0)) X.wk :=
    World.Has.fst₂ (B := (Ty.cone Z X W).ren (liftRen Nat.succ))
      (more_var (Ty.cones_ok hF hX hZ hW))
  have hl := World.Has.leg hZ hw
  have := Connected.along_under hF hm hw hZ' h₄ h₂ (by
    rw [eT, eL, eR, eZ]
    exact (Connected.trans₂ (Δ := Δ.more hZ) (Connected.weaken
      (Connected.ap_refl (hY := Ty.cones_ok hF hX hZ hW) hX hf₀ hw) hZ) (.self hl)).then
        (.refl_trans₂ hl))
  rwa [eT, eL, eR, eZ] at this

/-- Transport of a family of paths composes each path with the inverse. -/
theorem Connected.cone_transport (hc : Δ.Has c (.pi Z (.id X.wk v.wk W)))
    (hq : Δ.Has q (.id X v v')) : Connected R (Δ.more hZ).ctx (.id X.wk v'.wk W)
      (.app (Tm.transport (Ty.cone Z X W) v v' q c).wk (.var 0))
      (Tm.trans X.wk v'.wk v.wk W (Tm.symm X.wk v.wk v'.wk q.wk) (.app c.wk (.var 0))) := by
  have hv : Δ.Has v X := hq.regular.2.id_inv.2.1
  have hC := Ty.cone_ok hF hX hZ hW
  let D := Δ.path hv
  let β := Hom.back hv
  have hX' : Derivable R (ty D.ctx (X.subst β.sub)) := hX.subStable _ _ D.ok β.ok
  have hZ' : Derivable R (ty D.ctx (Z.subst β.sub)) := hZ.subStable _ _ D.ok β.ok
  have hW' : (D.more hZ').Has (W.subst (lift β.sub)) (X.subst β.sub).wk :=
    hW.sub' (Hom.under β hZ hZ') (wk_subst_lift _ _)
  have hC' := Ty.cone_ok hF hX' hZ' hW'
  have eX : X.subst β.sub = X.wk.wk := Hom.subst_back _ hv
  have hp : D.Has (.var 0) (.id (X.subst β.sub) v.wk.wk (.var 1)) := by
    rw [eX]; exact Hom.path_ok hv
  have h₀ := hp.regular.2.id_inv.2.1
  have h₁ := hp.regular.2.id_inv.2.2
  have hc' : D.Has c.wk.wk ((Ty.cone (Z.subst β.sub) (X.subst β.sub) (W.subst (lift β.sub))).subst
      (inst v.wk.wk)) := by
    have := World.Has.sub hc (Hom.back hv)
    rw [Hom.subst_back] at this
    rw [Ty.cone_inst]
    simp only [Exp.subst, wk_subst_lift, Hom.subst_back _ hv] at this
    simpa only [β, Hom.subst_back _ hv] using this
  have hT : D.Has (Tm.transport (Ty.cone (Z.subst β.sub) (X.subst β.sub) (W.subst (lift β.sub)))
      v.wk.wk (.var 1) (.var 0) c.wk.wk) _ := Derivable.transport D.ok hX' hC' h₀ h₁ hp hc'
  rw [Ty.cone_inst] at hT hc'
  have hl := World.Has.app_var₁ hT
  have hr := World.Has.trans₂ (Δ := D.more hZ') (Has.more hp hZ').symm₂ (World.Has.app_var₁ hc')
  have eT : ∀ {b p : Tm S}, (Exp.id (X.subst β.sub).wk (Exp.var 1).wk
      (W.subst (lift β.sub))).subst (lift (inst₂ b p)) = .id X.wk b.wk W := fun {b p} => by
    simp only [Exp.subst, wk_subst_lift, β, back_inst₂_lift, back_inst₂, inst₂_one]
  have eL : ∀ {b p : Tm S}, (Exp.app (Tm.transport (Ty.cone (Z.subst β.sub) (X.subst β.sub)
      (W.subst (lift β.sub))) v.wk.wk (.var 1) (.var 0) c.wk.wk).wk (.var 0)).subst
        (lift (inst₂ b p)) = .app (Tm.transport (Ty.cone Z X W) v b p c).wk (.var 0) :=
    fun {b p} => by
      rw [Exp.subst, wk_subst_lift, Tm.transport_subst, Ty.cone_subst]
      simp only [Exp.subst, β, back_inst₂_lift, back_inst₂, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero,
        lift_zero]
  have eR : ∀ {b p : Tm S}, (Tm.trans (X.subst β.sub).wk (Exp.var 1).wk v.wk.wk.wk
      (W.subst (lift β.sub)) (Tm.symm (X.subst β.sub).wk v.wk.wk.wk (Exp.var 1).wk (Exp.var 0).wk)
      (.app c.wk.wk.wk (.var 0))).subst (lift (inst₂ b p)) = Tm.trans X.wk b.wk v.wk W
        (Tm.symm X.wk v.wk b.wk p.wk) (.app c.wk (.var 0)) := fun {b p} => by
    simp only [Tm.trans_subst, Tm.symm_subst, Exp.subst, wk_subst_lift, β, back_inst₂_lift,
      back_inst₂, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero, lift_zero]
  have eZ : ∀ {b p : Tm S}, (Z.subst β.sub).subst (inst₂ b p) = Z := back_inst₂ _ _ _ _
  have := Connected.along_under hF hq hv hZ' hl hr (by
    rw [eT, eL, eR, eZ]
    have hc₀ := World.Has.app_var₁ hc
    have e₀ := transport_refl Δ.ok hX hC hv (x := c) (by rw [Ty.cone_inst]; exact hc)
    rw [Ty.cone_inst] at e₀
    have hv' := Has.more hv hZ
    exact ((connected_pi_iff hF Δ.ok hZ hc₀.regular.2 (Connected.has (Δ := Δ) e₀).1 hc).1 e₀).then
      ((Connected.trans₂ (Δ := Δ.more hZ) (.symm_refl₂ hv') (.self hc₀)).then
        (.refl_trans₂ hc₀)).flip)
  rwa [eT, eL, eR, eZ] at this

/-- The path to `W z` in a pair is the given one, up to the beta step for the first component. -/
theorem Connected.leg_pair (ht : (Δ.more hZ).Has t (.id X.wk v.wk W)) (hv : Δ.Has v X) :
    Connected R (Δ.more hZ).ctx
      (.id X.wk (Exp.fst (.pair (Ty.cone Z X W) v (.lam Z (.id X.wk v.wk W) t))).wk W)
      (Tm.leg (.pair (Ty.cone Z X W) v (.lam Z (.id X.wk v.wk W) t)))
      (Tm.trans X.wk (Exp.fst (.pair (Ty.cone Z X W) v (.lam Z (.id X.wk v.wk W) t))).wk v.wk W
        (Exp.fstBeta (Ty.cone Z X W) v (.lam Z (.id X.wk v.wk W) t)).wk t) := by
  have hP := World.Has.conePair hF hX hZ hW ht hv
  have hC := Ty.cone_ok hF hX hZ hW
  have hl : Δ.Has (.lam Z (.id X.wk v.wk W) t) (.pi Z (.id X.wk v.wk W)) :=
    .lam hF hZ ht.regular.2 ht
  have hl' : Δ.Has (.lam Z (.id X.wk v.wk W) t) ((Ty.cone Z X W).subst (inst v)) := by
    rwa [Ty.cone_inst]
  have hq : Δ.Has _ (.id X _ v) := .fstBeta hX hC hv hl'
  have hs := World.Has.snd₂ hP
  rw [Ty.cone_inst] at hs
  have e := (⟨_, .sndBeta hX hC hv hl'⟩ : Connected R Δ.ctx _ _ _)
  rw [Ty.cone_inst] at e
  have e₁ := (connected_pi_iff hF Δ.ok hZ ht.regular.2 (Connected.has (Δ := Δ) e).1 hl).1 e
  have e₂ := (Connected.cone_transport hF hX hZ hW hs hq).flip.then
    (Connected.then (Δ := Δ.more hZ) e₁ (.lam_app_var hF Δ.ok hZ ht.regular.2 ht))
  have hq' := Has.more hq hZ
  have hs' : (Δ.more hZ).Has (Tm.leg _) _ := World.Has.app_var₁ hs
  refine (cl_eq_iff hs' (World.Has.trans₂ (Δ := Δ.more hZ) hq' ht)).1 ?_
  have e₃ := (cl_eq_iff (World.Has.trans₂ (Δ := Δ.more hZ) (World.Has.symm₂ hq') hs') ht).2 e₂
  rw [cl_trans hq' ht, ← e₃, cl_trans (World.Has.symm₂ hq') hs', cl_symm hq']
  simp [Groupoid.inv_eq_inv]

/-- Pairs whose paths to `W z` differ by a path between their points are connected. -/
theorem Connected.conePair (ht : (Δ.more hZ).Has t (.id X.wk v.wk W))
    (hs : (Δ.more hZ).Has s (.id X.wk v'.wk W)) (hr : Δ.Has r (.id X v v'))
    (e : Connected R (Δ.more hZ).ctx (.id X.wk v.wk W) t
      (Tm.trans X.wk v.wk v'.wk W r.wk s)) :
    Connected R Δ.ctx (.sig X (Ty.cone Z X W))
      (.pair (Ty.cone Z X W) v (.lam Z (.id X.wk v.wk W) t))
      (.pair (Ty.cone Z X W) v' (.lam Z (.id X.wk v'.wk W) s)) := by
  have hv : Δ.Has v X := hr.regular.2.id_inv.2.1
  have hv' : Δ.Has v' X := hr.regular.2.id_inv.2.2
  have hC := Ty.cone_ok hF hX hZ hW
  let D := Δ.path hv
  let β := Hom.back hv
  have hX' : Derivable R (ty D.ctx (X.subst β.sub)) := hX.subStable _ _ D.ok β.ok
  have hZ' : Derivable R (ty D.ctx (Z.subst β.sub)) := hZ.subStable _ _ D.ok β.ok
  have hp : D.Has (.var 0) (.id (X.subst β.sub) v.wk.wk (.var 1)) := by
    rw [Hom.subst_back _ hv]; exact Hom.path_ok hv
  have ht' : (D.more hZ').Has (t.subst (lift β.sub)) (.id (X.subst β.sub).wk v.wk.wk.wk
      (W.subst (lift β.sub))) := by
    refine ht.sub' (Hom.under β hZ hZ') ?_
    change Exp.subst _ (lift β.sub) = _
    simp only [Exp.subst, wk_subst_lift, β, Hom.subst_back _ hv]
  have hr' := World.Has.trans₂ (Δ := D.more hZ') (Has.more hp hZ').symm₂ ht'
  have hl := Derivable.lam hF hZ' hr'.regular.2 hr'
  have := World.pair_over hC hr hv (c := .lam (Z.subst β.sub)
      (.id (X.subst β.sub).wk (Exp.var 1).wk (W.subst (lift β.sub)))
      (Tm.trans (X.subst β.sub).wk (Exp.var 1).wk v.wk.wk.wk (W.subst (lift β.sub))
        (Tm.symm (X.subst β.sub).wk v.wk.wk.wk (Exp.var 1).wk (Exp.var 0).wk)
        (t.subst (lift β.sub)))) (by
    rw [Ty.cone_subst, Ty.cone_inst]; exact hl)
  have eC : ∀ {b p : Tm S}, (Exp.lam (Z.subst β.sub)
      (.id (X.subst β.sub).wk (Exp.var 1).wk (W.subst (lift β.sub)))
      (Tm.trans (X.subst β.sub).wk (Exp.var 1).wk v.wk.wk.wk (W.subst (lift β.sub))
        (Tm.symm (X.subst β.sub).wk v.wk.wk.wk (Exp.var 1).wk (Exp.var 0).wk)
        (t.subst (lift β.sub)))).subst (inst₂ b p) = .lam Z (.id X.wk b.wk W)
          (Tm.trans X.wk b.wk v.wk W (Tm.symm X.wk v.wk b.wk p.wk) t) := fun {b p} => by
    simp only [Tm.trans_subst, Tm.symm_subst, Exp.subst, wk_subst_lift, β, back_inst₂_lift,
      back_inst₂, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero]
  rw [eC, eC] at this
  have hvZ := Has.more hv hZ
  have hrZ := Has.more hr hZ
  have hfl : (Δ.more hZ).Has (.refl v.wk) (.id X.wk v.wk v.wk) := .refl hvZ.regular.2 hvZ
  have h₀ := World.Has.trans₂ (Δ := Δ.more hZ) hfl.symm₂ ht
  have h₁ := World.Has.trans₂ (Δ := Δ.more hZ) hrZ.symm₂ ht
  have e₀ := World.pair_congr hC hv (b := .lam Z (.id X.wk v.wk W) t) (by
    rw [Ty.cone_inst]
    exact .lam_congr hF Δ.ok hZ ht.regular.2 ht h₀
      ((Connected.trans₂ (Δ := Δ.more hZ) (.symm_refl₂ hvZ) (.self ht)).then
        (.refl_trans₂ ht)).flip)
  have e₁ := World.pair_congr hC hv' (b' := .lam Z (.id X.wk v'.wk W) s) (by
    rw [Ty.cone_inst]
    refine .lam_congr hF Δ.ok hZ hs.regular.2 h₁ hs ((cl_eq_iff h₁ hs).1 ?_)
    have e' := (cl_eq_iff ht (World.Has.trans₂ (Δ := Δ.more hZ) hrZ hs)).2 e
    rw [cl_trans hrZ.symm₂ ht, e', cl_trans hrZ hs, cl_symm hrZ]
    simp [Groupoid.inv_eq_inv])
  exact (e₀.then this).then e₁

end Cones

end ComputationalPaths.DependentPath
