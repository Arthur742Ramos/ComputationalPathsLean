/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.SoundRules

/-!
# The rules for the expansion path hold

* `ev_values`: the family of the values of a path between functions.
* `EtaTwists`: the values of the expansion path and of the triangle law, with their twists.
* `ev_extEta`, `ev_extEtaBeta`: the values of the two sides of the triangle law.  The path `tri`
  connects them.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open TypedPath
variable {K L M N : St} {G : Graph.{u}} {S : Families.{u} G} {I : Interp.{u, v} G}

section
variable {ρ : Env.{v + 1} K} {W : T.{v + 1} K} {X : T.{v + 1} K} {Y : TFam X}

theorem EvF.wk {B : Exp S .ty} (hB : EvF I ρ X B Y) (x : Dv K) :
    EvF I (cons x ρ) X (B.ren (liftRen Nat.succ)) Y := fun f u =>
  Ev.ren (k := .ty) _ (Ev.env (k := .ty) (hB f u) (by funext i; cases i <;> rfl))

theorem line_mvl {a b : Sec W.fm.toPre} {w w' : Sec (W.path a b).fm.toPre}
    (U : Sec ((W.path a b).path w w').fm.toPre) : line (X := (W.path a b).fm) (mvl U) =
      mv (W := W.sub pr) (a := a.sub pr) (b := b.sub pr) (line (X := (W.path a b).fm) U) :=
  line_ofLine (X := (W.path a b).fm) _ _ _

theorem line_congr {W' : T.{v + 1} K} {a b : Sec W.fm.toPre} {a' b' : Sec W'.fm.toPre}
    {p : Sec (W.path a b).fm.toPre} {p' : Sec (W'.path a' b').fm.toPre}
    (h : Dv.mk _ p = ⟨_, p'⟩) : Dv.mk (W.sub pr) (line (X := W.fm) p) =
      ⟨W'.sub pr, line (X := W'.fm) p'⟩ := by
  obtain ⟨rfl, h₁, h₂, h₃⟩ := path_dv_inj h; cases h₁; cases h₂; cases h₃; rfl

theorem line_sext₂ {φ ψ : Sec (X.pi Y).fm.toPre} {η' η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre}
    (H : Sec (X.pi (pathFam (pathFam Y φ ψ) η' η)).fm.toPre) :
    line (X := ((X.pi Y).path φ ψ).fm) (sext₂ H) = sext (X := X.sub pr) (Y := Y.sub pr)
      (φ := φ.sub pr) (ψ := ψ.sub pr) (line (X := (X.pi (pathFam Y φ ψ)).fm) (sext H)) :=
  line_ofLine (X := ((X.pi Y).path φ ψ).fm) (a := sext η') (b := sext η)
    (sext (X := X.sub pr) (Y := Y.sub pr) (φ := φ.sub pr) (ψ := ψ.sub pr)
      (line (X := (X.pi (pathFam Y φ ψ)).fm) (sext H)))
    (congrArg sext (line_left (X := (X.pi (pathFam Y φ ψ)).fm) (sext H)))
    (congrArg sext (line_right (X := (X.pi (pathFam Y φ ψ)).fm) (sext H)))

theorem isB_eq : ∀ {A : Exp S .ty}, isB A = true → A = .base
  | .base, _ => rfl

/-- The value of `Tm.trans`. -/
theorem ev_trans' {A : Exp S .ty} {a b t p q : Tm S} (hA : EvT I ρ A W) {c d e : Sec W.fm.toPre}
    (ha : EvM I ρ a ⟨W, c⟩) {q' : Sec (W.path c d).fm.toPre} (hq : EvM I ρ q ⟨_, q'⟩)
    {p' : Sec (W.path d e).fm.toPre} (hp : EvM I ρ p ⟨_, p'⟩) :
    EvM I ρ (Tm.trans A a b t q p) ⟨_, tr' q' p'⟩ := by
  refine EvM.cast (.J (Z := (W.sub pr).path (c.sub pr) (line (X := W.fm) p')) (C := .id A.wk.wk
    a.wk.wk (.var 1)) hp (.id hA.wk₂ (Ev.wk₂ (k := .tm) ha) .var) (EvM.cast hq
      (recast_dv (W := W) (a := c) rfl (line_left (X := W.fm) p').symm q').symm)) ?_
  exact (recast_dv (W := W) (a := c) rfl (line_right (X := W.fm) p') _).symm

variable {B : Exp S .ty} {A : Exp S .ty} {t t' p : Tm S} {φ ψ : Sec (X.pi Y).fm.toPre}

/-- The value of a path between functions at an element. -/
theorem ev_valueAt' {a : Tm S} {x : Sec X.fm.toPre} {η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre}
    (hB : EvF I ρ X B Y) (ha : EvM I ρ a ⟨X, x⟩) (hf : EvM I ρ t ⟨_, φ⟩)
    (hp : EvM I ρ p ⟨_, sext η⟩) : EvM I ρ (Tm.valueAt B t t' p a)
      ⟨_, mv (W := Y.at' id (x.val id)) (atp η id (x.val id))⟩ := by
  have hZ := Ev.inst (k := .ty) ha (hB.at x)
  refine EvM.cast (ev_map hZ hf hp (atp η id (x.val id)) ?_)
    (mv_dv (W := Y.at' id (x.val id)) (atp η id (x.val id)))
  refine EvM.cast (.app (X := X.sub pr) (Y := Y.sub pr) (φ := line (X := (X.pi Y).fm) (sext η))
    (a' := x.sub pr) .var (Ev.wk₂ (k := .tm) ha)) ?_
  refine Eq.trans ?_ (atp_line_up η id (x.val id))
  exact congrArg (fun u => Dv.mk _ (atp (Y := Y.sub pr) (line (X := (X.pi Y).fm) (sext η)) id u))
    (x.res pr id).symm

theorem ev_valueVar {η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre}
    (hB : EvF I ρ X B Y) (hf : EvM I ρ t ⟨_, φ⟩) (hp : EvM I ρ p ⟨_, sext η⟩) (f : L → K)
    (u : X.el f) : EvM I (Corner.ext ρ X f u) (Tm.valueVar B t t' p)
      ⟨_, mv (W := Y.at' f u) (atp η f u)⟩ := by
  refine EvM.cast (ev_valueAt' (X := X.sub f) (Y := Y.sub f) (φ := φ.sub f) (ψ := ψ.sub f)
    (η := η.sub f) (EvF.wk (EvF.sub hB f) _) .var (Ev.wk (k := .tm) _ (Ev.sub (k := .tm) hf f))
      (Ev.wk (k := .tm) _ (Ev.sub (k := .tm) hp f))) ?_
  exact congrArg (fun v => Dv.mk _ (mv (W := Y.at' f v) (atp η f v))) (X.fm.res_id u)

/-- The values of a path between functions, as a function. -/
theorem ev_values {η' η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre} (hA : EvT I ρ A X)
    (hB : EvF I ρ X B Y) (hf : EvM I ρ t ⟨_, φ⟩) (hp : EvM I ρ p ⟨_, sext η⟩)
    (h : ∀ {L : St} (f : L → K) (u : X.el f), atp η' f u = mv (W := Y.at' f u) (atp η f u)) :
    EvM I ρ (Tm.values A B t t' p) ⟨_, η'⟩ :=
  .lam hA fun f u => EvM.cast (ev_valueVar hB hf hp f u) (congrArg (Dv.mk _) (h f u).symm)

/-- The twists of the steps `fnExtEta` and `fnExtTriangle`, and of the step `fnExtBeta` if `tV` and
`tE` are the same. -/
structure EtaTwists (I : Interp.{u, v} G) (B : Exp S .ty) (φ ψ : Sec (X.pi Y).fm.toPre) where
  t : Twists (pathFam Y φ ψ)
  eta : ∀ {ρ : Env.{v + 1} K} {A : Exp S .ty} {f f' p : Tm S}
    {η' η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre}
    {H : Sec (X.pi (pathFam (pathFam Y φ ψ) η' η)).fm.toPre}, EvM I ρ p ⟨_, sext η⟩ →
      IsUn t H → EvM I ρ (.fnExtEta A B f f' p) ⟨_, sext₂ H⟩
  triangle : ∀ {ρ : Env.{v + 1} K} {A : Exp S .ty} {f f' p a : Tm S}
    {η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre} {x : Sec X.fm.toPre}, EvM I ρ p ⟨_, sext η⟩ →
      EvM I ρ a ⟨X, x⟩ → EvM I ρ (.fnExtTriangle A B f f' p a)
        ⟨_, tri (W := Y.at' id (x.val id)) (t.at' id (x.val id)) (atp η id (x.val id))⟩
  beta : I.tE = I.tV → ∀ {ρ : Env.{v + 1} K} {A : Exp S .ty} {f f' h a : Tm S} (u : X.el id)
    (q : Sec ((Y.at' id u).path (atp φ id u) (atp ψ id u)).fm.toPre), EvM I ρ (.app h a) ⟨_, q⟩ →
      EvM I ρ (.fnExtBeta A B f f' h a) ⟨_, unT (W := Y.at' id u) (t.at' id u) q⟩

theorem exists_etaTwists {ρ : Env.{v + 1} K} {B : Exp S .ty} (hB : EvF I ρ X B Y)
    (φ ψ : Sec (X.pi Y).fm.toPre) : Nonempty (EtaTwists I B φ ψ) := by
  cases e : isB B with
  | false =>
    exact ⟨⟨.one _, .fnExtEta e, .fnExtTriangle e, fun _ => fun u q h =>
      EvM.cast (.fnExtBeta e h) (un_dv _)⟩⟩
  | true =>
    obtain rfl := isB_eq e
    obtain rfl : Y = T.const _ (I.base K) := TFam.ext fun f u => Ev.uniq (k := .ty) (hB f u) .base
    refine ⟨⟨(I.bt I.tE K).twists φ ψ, .fnExtEtaT, .fnExtTriangleT, fun k => fun u q h => ?_⟩⟩
    refine EvM.cast (.fnExtBetaT h (un_dv _)) ?_
    rw [← k]; rfl

variable {T : Twists (pathFam Y φ ψ)}

/-- The value at an element of the expansion path. -/
theorem ev_extEta {a : Tm S} {x : Sec X.fm.toPre} (hB : EvF I ρ X B Y) (ha : EvM I ρ a ⟨X, x⟩)
    (hf : EvM I ρ t ⟨_, φ⟩) (hf' : EvM I ρ t' ⟨_, ψ⟩)
    {η' η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre}
    {H : Sec (X.pi (pathFam (pathFam Y φ ψ) η' η)).fm.toPre} (h : IsUn T H)
    (hv : EvM I ρ (.fnExt A B t t' (Tm.values A B t t' p)) ⟨_, sext η'⟩)
    (hq : EvM I ρ (.fnExtEta A B t t' p) ⟨_, sext₂ H⟩) : EvM I ρ (Tm.extEta A B t t' p a)
      ⟨_, mv (mvl (unT (W := Y.at' id (x.val id)) (T.at' id (x.val id))
        (atp η id (x.val id))))⟩ := by
  have hZ := Ev.inst (k := .ty) ha (hB.at x)
  let w := atp η id (x.val id)
  refine EvM.cast (ev_map (.id hZ (.app hf ha) (.app hf' ha)) hv hq
    (mvl (unT (T.at' id (x.val id)) w)) ?_) (mv_dv _)
  have hp' : EvM I (extP ρ (sext₂ H)) (.var 1 : Tm S) ⟨_, sext (X := X.sub pr) (Y := Y.sub pr)
      (φ := φ.sub pr) (ψ := ψ.sub pr) (line (X := (X.pi (pathFam Y φ ψ)).fm) (sext H))⟩ :=
    EvM.cast .var (congrArg (Dv.mk _) (line_sext₂ H))
  refine EvM.cast (ev_valueAt' (X := X.sub pr) (Y := Y.sub pr) (EvF.wk (EvF.wk (EvF.sub hB pr) _) _)
    (Ev.wk₂ (k := .tm) ha) (Ev.wk₂ (k := .tm) hf) hp') ?_
  refine Eq.trans ?_ (congrArg (Dv.mk _) (line_mvl (unT (T.at' id (x.val id)) w)).symm)
  refine mv_congr (W := (Y.sub pr).at' id ((x.sub pr).val id))
    (a := atp (Y := Y.sub pr) (φ.sub pr) id ((x.sub pr).val id))
    (b := atp (Y := Y.sub pr) (ψ.sub pr) id ((x.sub pr).val id))
    (W' := (Y.at' id (x.val id)).sub pr) (a' := (atp φ id (x.val id)).sub pr)
    (b' := (atp ψ id (x.val id)).sub pr) ?_
  refine Eq.trans ?_ (line_congr (h id (x.val id)))
  refine Eq.trans ?_ (atp_line_up H id (x.val id))
  exact congrArg (fun u => Dv.mk _ (atp (Y := (pathFam Y φ ψ).sub pr)
    (line (X := (X.pi (pathFam Y φ ψ)).fm) (sext H)) id u)) (x.res pr id).symm

/-- The value of the path with the same ends. -/
theorem ev_extEtaBeta {a : Tm S} {x : Sec X.fm.toPre} (hA : EvT I ρ A X) (hB : EvF I ρ X B Y)
    (ha : EvM I ρ a ⟨X, x⟩) (hf : EvM I ρ t ⟨_, φ⟩) (hf' : EvM I ρ t' ⟨_, ψ⟩)
    {η' η : Sec (X.pi (pathFam Y φ ψ)).fm.toPre} (hp : EvM I ρ p ⟨_, sext η⟩)
    (h : ∀ {L : St} (f : L → K) (u : X.el f), atp η' f u = mv (W := Y.at' f u) (atp η f u))
    (hv : EvM I ρ (.fnExt A B t t' (Tm.values A B t t' p)) ⟨_, sext η'⟩)
    (hu : ∀ {h : Tm S} (q : Sec ((Y.at' id (x.val id)).path (atp φ id (x.val id))
      (atp ψ id (x.val id))).fm.toPre), EvM I ρ (.app h a) ⟨_, q⟩ →
        EvM I ρ (.fnExtBeta A B t t' h a) ⟨_, unT (T.at' id (x.val id)) q⟩) :
    EvM I ρ (Tm.extEtaBeta A B t t' p a)
      ⟨_, tr' (unT (T.at' id (x.val id)) (mv (W := Y.at' id (x.val id)) (atp η id (x.val id))))
        (kon (mv _))⟩ := by
  have hZ := Ev.inst (k := .ty) ha (hB.at x)
  have hv' := EvM.cast (ev_valueAt' (t' := t') hB ha hf hv) (congrArg (fun w => Dv.mk _
    (mv (W := Y.at' id (x.val id)) w)) (h id (x.val id)))
  refine ev_trans' (.id hZ (.app hf ha) (.app hf' ha)) hv' ?_ (.lamBeta ha ?_)
  · refine hu _ ?_
    exact EvM.cast (.app (ev_values hA hB hf hp h) ha) (congrArg (Dv.mk _) (h id (x.val id)))
  · refine Ev.env (k := .tm) (ev_valueVar hB hf hp id (x.val id)) (ext_id _ _ _)
end

end ComputationalPaths.DependentPath.Corner
