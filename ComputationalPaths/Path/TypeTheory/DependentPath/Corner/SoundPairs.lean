/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.SoundPaths

/-!
# The triangle rule for pairs

The two sides of the triangle rule for pairs have values (`ev_obsBeta`), and there is a path
between them when the eta step is not twisted (`ev_triangle`).
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open TypedPath
variable {K L M N : St} {G : Graph.{u}} {S : Families.{u} G} {I : Interp.{u, v} G}

section
variable {ρ : Env.{v + 1} K} {X : T.{v + 1} K} {Y : TFam X} {B : Exp S .ty}

/-- The values of a family of types. -/
@[reducible] def EvF (I : Interp.{u, v} G) (ρ : Env.{v + 1} K) (X : T.{v + 1} K) (B : Exp S .ty)
    (Y : TFam X) : Prop :=
  ∀ {L : St} (f : L → K) (u : X.el f), EvT I (ext ρ X f u) B (Y.at' f u)

theorem EvF.sub (h : EvF I ρ X B Y) (f : L → K) : EvF I (ρ.sub f) (X.sub f) B (Y.sub f) :=
  fun g u => h (f ∘ g) u

theorem EvF.at (h : EvF I ρ X B Y) (a : Sec X.fm.toPre) :
    EvT I (cons ⟨X, a⟩ ρ) B (Y.at' id (a.val id)) := by
  have := h id (a.val id)
  rwa [ext_id] at this

theorem ev_pairVars (hB : EvF I ρ X B Y) (x : Sec X.fm.toPre)
    (y : Sec (Y.at' id (x.val id)).fm.toPre) :
    EvM I (cons ⟨_, y⟩ (cons ⟨X, x⟩ ρ)) (Tm.pairVars B) ⟨_, spair Y x y⟩ := by
  refine .pair .var (fun f u => ?_) .var
  refine Ev.ren _ (Ev.ren _ (Ev.env (hB f u) ?_))
  funext i; cases i <;> rfl

theorem ev_onSnd (hB : EvF I ρ X B Y) {a : Tm S} {x : Sec X.fm.toPre} (ha : EvM I ρ a ⟨X, x⟩)
    (y : Sec (Y.at' id (x.val id)).fm.toPre) (q : Dv K) :
    EvM I (cons q (cons ⟨_, y⟩ ρ)) (Tm.onSnd (Tm.pairVars B) a) ⟨_, spair Y x y⟩ := by
  refine Ev.subst (k := .tm) (fun i => ?_) (ev_pairVars hB x y)
  rcases i with _ | _ | i
  · exact .var
  · exact (Ev.wk (k := .tm) _ ha).wk _
  · exact .var

theorem ev_eta (hB : EvF I ρ X B Y) {s : Tm S} {s' : Sec (X.sig Y).fm.toPre}
    (hs : EvM I ρ s ⟨_, s'⟩) : EvM I ρ (Tm.eta B s) ⟨_, s'⟩ := by
  obtain ⟨b, hb, e⟩ := spair_eta s'
  exact EvM.cast (.pair (.fst hs) hB (EvM.cast (.snd hs) hb)) (congrArg (Dv.mk _) e)

theorem ev_onPair (hB : EvF I ρ X B Y) (s' : Sec (X.sig Y).fm.toPre) (q : Dv K) :
    EvM I (cons q (cons ⟨_, s'⟩ ρ)) (Tm.onPair (Tm.pairVars B)) ⟨_, s'⟩ := by
  obtain ⟨b, hb, e⟩ := spair_eta s'
  refine EvM.cast (Ev.subst (k := .tm) (fun i => ?_) (ev_pairVars hB (sfst s') b))
    (congrArg (Dv.mk _) e)
  rcases i with _ | _ | i
  · exact EvM.cast (.snd .var) hb
  · exact .fst .var
  · exact .var

/-- The path from the transport along a constant path. -/
noncomputable def tcon {Z : T.{u} K} (b : Sec Z.fm.toPre) : Sec Z.fm.toPre :=
  (Z.sub pr).fm.tr (K := K) b

/-- A term at the second component, along a path of second components. -/
theorem ev_mapSnd {A : Exp S .ty} (hA : EvT I ρ A X) (hB : EvF I ρ X B Y) {a z z' q : Tm S}
    {x : Sec X.fm.toPre} (ha : EvM I ρ a ⟨X, x⟩) {y y' : Sec (Y.at' id (x.val id)).fm.toPre}
    (hz : EvM I ρ z ⟨_, y⟩) {q' : Sec ((Y.at' id (x.val id)).path y y').fm.toPre}
    (hq : EvM I ρ q ⟨_, q'⟩) : ∃ r : Sec ((X.sig Y).path (spair Y x y) (spair Y x y')).fm.toPre,
      EvM I ρ (Tm.map (.sig A B) (Tm.onSnd (Tm.pairVars B) a) z z' q) ⟨_, r⟩ := by
  have e : (Y.at' id (x.val id)).sub pr = (Y.sub pr).at' id ((x.sub pr).val id) :=
    (Y.nat pr id (x.val id)).symm.trans (congrArg (Y.at' pr) (x.res pr id))
  obtain ⟨l, hl⟩ := Dv.of_ty (x := ⟨_, line (X := (Y.at' id (x.val id)).fm) q'⟩) e
  have h := ev_onSnd (EvF.sub hB pr) (Ev.sub (k := .tm) ha pr) l ⟨_, conn q'⟩
  have h' : EvM I (extP ρ q') (Tm.onSnd (Tm.pairVars B) a) _ :=
    Ev.env (k := .tm) h (by unfold extP; rw [← hl])
  refine ev_map' (.sig hA hB) hz hq h' rfl ?_ ?_
  · have k := Ev.sub (k := .tm) h' (side false id)
    rw [extP_left] at k
    exact Ev.uniq k (ev_onSnd hB ha y _)
  · have k := Ev.sub (k := .tm) h' (side true id)
    rw [extP_right] at k
    exact Ev.uniq k (ev_onSnd hB ha y' _)

/-- **The computation by the beta steps has a value.** -/
theorem ev_obsBeta {A : Exp S .ty} (hA : EvT I ρ A X) (hB : EvF I ρ X B Y) {s : Tm S}
    {s' : Sec (X.sig Y).fm.toPre} (hs : EvM I ρ s ⟨_, s'⟩) :
    ∃ q : Sec ((X.sig Y).path s' s').fm.toPre,
      EvM I ρ (Tm.obsBeta (.sig A B) B (Tm.pairVars B) s) ⟨_, q⟩ := by
  obtain ⟨b, hb, e⟩ := spair_eta s'
  have hf : EvM I ρ (.fst s) ⟨X, sfst s'⟩ := .fst hs
  have hd : EvM I ρ (.snd s) ⟨_, b⟩ := EvM.cast (.snd hs) hb
  have hη := ev_eta hB hs
  have hf' : EvM I ρ (.fst (Tm.eta B s)) ⟨X, sfst s'⟩ := .fst hη
  have hd' : EvM I ρ (.snd (Tm.eta B s)) ⟨_, b⟩ := EvM.cast (.snd hη) hb
  have hZ := hB.at (sfst s')
  have hZ' : EvT I (cons ⟨X.sub pr, line (X := X.fm) (kon (sfst s'))⟩ (ρ.sub pr)) B
      ((Y.at' id ((sfst s').val id)).sub pr) := by
    have := Ev.sub (k := .ty) hZ pr
    refine Ev.env (k := .ty) this ?_
    exact (cons_sub _ _ _).trans
      (congrArg (cons · _) (congrArg (Dv.mk (X.sub pr)) (line_const (X := X.fm) _).symm))
  have tr : ∀ {c d p z : Tm S}, EvM I ρ p ⟨_, kon (sfst s')⟩ → EvM I ρ z ⟨_, b⟩ →
      EvM I ρ (Tm.transport B c d p z) ⟨_, tcon b⟩ := fun hp hz => ev_transport hp hZ' hz
  have ha₂ : ∀ {c z : Tm S} {y}, EvM I ρ c ⟨X, sfst s'⟩ → EvM I ρ z ⟨_, y⟩ →
      EvM I ρ (Tm.at₂ (Tm.pairVars B) c z) ⟨_, spair Y (sfst s') y⟩ := fun hc hz =>
    Ev.inst₂ (k := .tm) hc hz (ev_pairVars hB _ _)
  have hS : EvT I ρ (.sig A B) (X.sig Y) := .sig hA hB
  let a := Exp.fst (Tm.eta B s)
  let z := Exp.snd (Tm.eta B s)
  have k₀ : EvM I ρ (Tm.transport B a a (.refl a) z) ⟨_, tcon b⟩ := tr (.refl hf') hd'
  have k₁ : EvM I ρ (Tm.transport B a (.fst s) (.fstBeta B (.fst s) (.snd s)) z) ⟨_, tcon b⟩ :=
    tr (.fstBeta hf) hd'
  obtain ⟨q₁, h₁⟩ := ev_mapSnd (z' := z) hA hB hf' k₀ (.jBeta (C := B.wk) (a := a) hd')
  obtain ⟨q₂, h₂⟩ := ev_symm (b := Tm.at₂ (Tm.pairVars B) a z) hS (ha₂ hf' k₀) h₁
  obtain ⟨q₃, h₃⟩ := ev_mapSnd (z' := .snd s) hA hB hf k₁
    (.sndBeta (B := B) (a := .fst s) hd)
  -- along the step for the first component, the term is constant
  have h₄ : EvM I (extP ρ (kon (sfst s'))) (Tm.onFst B (Tm.pairVars B) a z)
      (Dv.sub ⟨_, spair Y (sfst s') (tcon b)⟩ pr) := by
    refine Ev.env (Ev.sub (k := .tm) (ρ := cons ⟨_, kon (sfst s')⟩ (cons ⟨X, sfst s'⟩ ρ)) ?_ pr)
      (extP_kon _ _).symm
    refine Ev.subst (k := .tm) (fun i => ?_) (ev_pairVars hB (sfst s') (tcon b))
    rcases i with _ | _ | i
    · refine ev_transport (W := X) (p' := kon (sfst s')) (Z := (Y.at' id ((sfst s').val id)).sub pr)
        (x' := b) .var ?_ (Ev.wk (k := .tm) _ (Ev.wk (k := .tm) _ hd'))
      refine Ev.ren _ (Ev.ren _ (Ev.env hZ' ?_))
      funext i; cases i <;> rfl
    · exact .var
    · exact .var
  obtain ⟨q₅, h₅⟩ := ev_map' (b := .fst s) (p := .fstBeta B (.fst s) (.snd s)) hS hf' (.fstBeta hf)
    h₄ rfl rfl rfl
  obtain ⟨q₆, h₆⟩ := ev_trans (b := Tm.at₂ (Tm.pairVars B) (.fst s)
    (Tm.transport B a (.fst s) (.fstBeta B (.fst s) (.snd s)) z))
    (t := Tm.at₂ (Tm.pairVars B) (.fst s) (.snd s)) hS (ha₂ hf' k₀) h₅ h₃
  obtain ⟨q₇, h₇⟩ := ev_trans (b := Tm.at₂ (Tm.pairVars B) a (Tm.transport B a a (.refl a) z))
    (t := Tm.at₂ (Tm.pairVars B) (.fst s) (.snd s)) hS (ha₂ hf' hd') h₂ h₆
  have e' : ∀ {s₁ : Sec (X.sig Y).fm.toPre} (_ : s₁ = s') (q : Sec ((X.sig Y).path s₁ s₁).fm.toPre),
      ∃ q' : Sec ((X.sig Y).path s' s').fm.toPre, Dv.mk _ q = ⟨_, q'⟩ := by
    rintro _ rfl q; exact ⟨q, rfl⟩
  obtain ⟨q, hq⟩ := e' e q₇
  exact ⟨q, EvM.cast h₇ hq⟩

/-- **The triangle for pairs holds** when the eta step has the value of the beta steps. -/
theorem ev_triangle {A : Exp S .ty} (hA : EvT I ρ A X) (hB : EvF I ρ X B Y) {s : Tm S}
    {s' : Sec (X.sig Y).fm.toPre} (hs : EvM I ρ s ⟨_, s'⟩)
    {q : Sec ((X.sig Y).path s' s').fm.toPre} (hq : EvM I ρ (.pairEta A B s) ⟨_, q⟩) :
    ∃ r : Sec ((X.sig Y).path s' s').fm.toPre,
      EvM I ρ (Tm.obsEta A (.sig A B) B (Tm.pairVars B) s) ⟨_, r⟩ ∧
      (unm q).ty = ((X.sig Y).path s' s').path r q := by
  obtain ⟨r, hr⟩ := str_path q
  exact ⟨r, EvM.cast (ev_map (.sig hA hB) (ev_eta hB hs) hq q
    (ev_onPair (EvF.sub hB pr) (line (X := (X.sig Y).fm) q) _)) hr, unm_ty q hr⟩

end

end ComputationalPaths.DependentPath.Corner
