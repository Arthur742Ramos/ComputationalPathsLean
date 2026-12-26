/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.EtaSound
import ComputationalPaths.Path.TypeTheory.DependentPath.FunctionValue
import ComputationalPaths.Path.TypeTheory.DependentPath.SplitTyping

/-!
# The elimination rule of pairs respects the values

* `pairRules`: the rules for paths and pairs respect the values, so the derived elimination rule
  does too (`PairRules.lean`).
* `TmSound.split`: the elimination rule respects the values.  Its value is that of the derived rule,
  moved back along the path between the two.
* `TmSound.splitBeta`: its computation respects the values.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph}

namespace Values

variable {E : EdgeVals S} {Γ : Ctx S} {A B C D : Ty S} {a b h s : Tm S}

theorem SubSound.wk {Δ : Ctx S} {τ : Nat → Tm S}
    (h : SubSound E Γ Δ τ) (hP : TySound E Δ D) :
    SubSound E Γ (D :: Δ) (fun i => (τ i).wk) where
  typed i T l := by
    have := (h.typed i T l).wk_tm (hP.ctx.cons hP.1)
    rwa [Exp.wk, Exp.wk, Exp.ren_subst] at this
  ok c e f := by
    obtain ⟨n, g⟩ := h.ok f.1
    refine ⟨fun i _ ρ => ?_, ?_⟩
    · simp only [val, code, Exp.wk, sem_ren]; exact n i ρ
    · have : e.sub E (fun i => (τ i).wk) = (e.ren Nat.succ).sub E τ :=
        Asg.ext (funext fun i => Exp.subst_ren _ _ _)
          (funext fun i => congrArg Prod.fst (sem_ren E _ _ _))
          (funext fun i => congrArg Prod.snd (sem_ren E _ _ _))
      rw [this]; exact g

/-- The rules for paths and pairs respect the values. -/
theorem pairRules (hS : S.Triangle) :
    PairRules X.rel (TySound E) (TmSound E) (SubSound E) where
  ty_ok h := h.typed
  ty h := h.ty
  ty_id := .id
  ty_sig := .sig
  ty_subst := .subst
  subst := .subst
  sub_id := .id
  sub_cons := .cons
  sub_wk := .wk
  var_zero := .var_zero
  refl := .refl
  J := .J
  jBeta := .jBeta
  pair := .pair
  fst := .fst
  snd := .snd
  fstBeta := .fstBeta
  sndBeta := .sndBeta
  pairEta hA hB hs := .pairEta hA hB hs hS

section Split

variable (hP : S.Split) (hS : S.Triangle) (hA : TySound E Γ A) (hB : TySound E (A :: Γ) B)
  (hC : TySound E (.sig A B :: Γ) C) (hh : TmSound E (B :: A :: Γ) h (C.atPair B))
include hP hS hA hB hC hh

section Val

variable (hs : TmSound E Γ s (.sig A B))
include hs

theorem semSplit_back {c : Stage S} {e : Asg c} (f : Fits E Γ e) :
    IsBack (code E (Tm.splitVal A B C h s) e) ((Exp.split A B C h s).subst e.tm)
      ((Tm.splitVal A B C h s).subst e.tm) ((Tm.splitPath A B C h s).subst e.tm)
      (val E (Tm.splitVal A B C h s) e) (semSplit E A B C h s e).1 (semSplit E A B C h s e).2 := by
  have hV := (pairRules hS).splitVal hA hB hC hh hs
  have t := hV.ok f
  have hq := (Derivable.splitPath hP hA.typed hB.typed hC.typed hh.typed hs.typed).subStable _ _
    c.world.ok f.subOk
  refine RecursionVals.theLink_back (by rw [t.code_eq]; exact t.ty.good) ?_ ?_
  · rw [t.code_eq, t.ty.ty]; exact hq
  · rw [t.code_eq]; exact t.right

theorem semSplit_spec {c : Stage S} {e : Asg c} (f : Fits E Γ e) :
    let T := code E (C.subst (inst s)) e
    T.Good ∧ T.ty = (C.subst (inst s)).subst e.tm ∧ code E (Tm.splitVal A B C h s) e = T ∧
      T.Rt c (.id c) ((Exp.split A B C h s).subst e.tm) (semSplit E A B C h s e).1 ∧
      (splitCode E A B C h s e).Rt c (.id c) ((Tm.splitPath A B C h s).subst e.tm)
        (.path (semSplit E A B C h s e).2) := by
  have hV := (pairRules hS).splitVal hA hB hC hh hs
  have t := hV.ok f
  have hq := (Derivable.splitPath hP hA.typed hB.typed hC.typed hh.typed hs.typed).subStable _ _
    c.world.ok f.subOk
  have H := semSplit_back hP hS hA hB hC hh hs f
  have r := t.right
  rw [splitCode]
  rw [t.code_eq] at H ⊢
  rw [Exp.subst, ← t.ty.ty] at hq
  exact ⟨t.ty.good, t.ty.ty, rfl, (H.spec t.ty.good.nice hq r).1, IsBack.id_right t.ty.good hq r H⟩

theorem semSplit_res {c c' : Stage S} {e : Asg c} (f : Fits E Γ e) (ρ : Map c' c) :
    (semSplit E A B C h s (e.res ρ)).1 = (semSplit E A B C h s e).1.res ρ ∧
      (semSplit E A B C h s (e.res ρ)).2 = (semSplit E A B C h s e).2.res ρ.sq := by
  have hV := (pairRules hS).splitVal hA hB hC hh hs
  have t := hV.ok f
  have t' := hV.ok (f.at_res ρ)
  have H := (semSplit_back hP hS hA hB hC hh hs f).res (by rw [t.code_eq]; exact t.ty.good.nice) ρ
  have H' := semSplit_back hP hS hA hB hC hh hs (f.at_res ρ)
  rw [← tm_res, ← tm_res, ← tm_res, ← t.val_res, t.code_eq, ← t.ty.res, ← t'.code_eq] at H
  exact H'.unique (by rw [t'.code_eq]; exact t'.ty.good.nice) H

/-- **The elimination rule respects the values.** -/
theorem TmSound.split : TmSound E Γ (.split A B C h s) (C.subst (inst s)) := by
  have hV := (pairRules hS).splitVal hA hB hC hh hs
  refine ⟨.split hP hA.typed hB.typed hC.typed hh.typed hs.typed, .mk hV.ty.ok fun c e f => ?_⟩
  obtain ⟨-, -, e₁, r, -⟩ := semSplit_spec hP hS hA hB hC hh hs f
  simp only [val, code, sem_split]
  exact ⟨r, e₁, fun c' ρ => (semSplit_res hP hS hA hB hC hh hs f ρ).1⟩

theorem splitAsg_res {c c' : Stage S} {e : Asg c} (f : Fits E Γ e) (ρ : Map c' c) :
    splitAsg E A B C h s (e.res ρ) = (splitAsg E A B C h s e).res ρ := by
  have hV := (pairRules hS).splitVal hA hB hC hh hs
  have t := hV.ok f
  have t' := hV.ok (f.at_res ρ)
  obtain ⟨e₁, e₂⟩ := semSplit_res hP hS hA hB hC hh hs f ρ
  have e₃ : code E (Tm.splitVal A B C h s) (e.res ρ) = (code E (Tm.splitVal A B C h s) e).res ρ :=
    t'.code_eq.trans ((t.ty.res ρ).trans (congrArg (Code.res · ρ) t.code_eq.symm))
  rw [splitAsg, splitAsg, Asg.res_cons, Asg.res_cons, splitCode, splitCode, e₁, e₂, e₃, tm_res,
    tm_res, tm_res, t.val_res]
  rfl

/-- The context of `Tm.splitMid`. -/
abbrev splitCtx (Γ : Ctx S) (A B C : Ty S) (h s : Tm S) : Ctx S :=
  .id (C.subst (inst s)).wk (.var 0) (Tm.splitVal A B C h s).wk :: C.subst (inst s) :: Γ

theorem splitAsg_fits {c : Stage S} {e : Asg c} (f : Fits E Γ e) :
    Fits E (splitCtx Γ A B C h s) (splitAsg E A B C h s e) := by
  have M := pairRules (E := E) (X := X) hS
  have hV := M.splitVal hA hB hC hh hs
  obtain ⟨-, -, e₁, r, r'⟩ := semSplit_spec hP hS hA hB hC hh hs f
  have f₁ := f.cons (hV.ty.ok f) r
  have hI := M.ty_id (M.var_zero hV.ty) (M.wk hV hV.ty)
  have e₂ : code E (.id (C.subst (inst s)).wk (.var 0) (Tm.splitVal A B C h s).wk)
      (e.cons ((Exp.split A B C h s).subst e.tm) (semSplit E A B C h s e).1
        (code E (C.subst (inst s)) e)) = splitCode E A B C h s e := by
    rw [code_id, splitCode, e₁]
    simp only [code, val, sem_wk, sem_var]
    exact congrArg (fun t => Code.id _ _ t _ _) (wk_subst_cons _ _ _)
  have := f₁.cons (hI.ok f₁) (by rw [e₂]; exact r')
  rw [e₂] at this
  rw [splitAsg, e₁]
  exact this

end Val

/-- **The computation of the elimination rule respects the values.** -/
theorem TmSound.splitBeta (ha : TmSound E Γ a A) (hb : TmSound E Γ b (B.subst (inst a))) :
    TmSound E Γ (.splitBeta A B C h a b) (.id (C.subst (inst (.pair B a b)))
      (.split A B C h (.pair B a b)) (Tm.at₂ h a b)) := by
  have M := pairRules (E := E) (X := X) hS
  have hp := M.pair hB ha hb
  have hV := M.splitVal hA hB hC hh hp
  have hW := M.splitBetaVal hA hB hC hh ha hb
  have hx := TmSound.split hP hS hA hB hC hh hp
  have hz : TmSound E Γ (Tm.at₂ h a b) (C.subst (inst (.pair B a b))) := by
    have := hh.subst (((SubSound.id ha.ctx).cons hA (by rwa [A.subst_var])).cons hB hb) ha.ctx
    rwa [C.atPair_inst₂] at this
  have hI := M.ty_id hx hz
  have hT := hV.ty
  have hY := M.ty_id (M.var_zero hT) (M.wk hV hT)
  have hm : TmSound E (splitCtx Γ A B C h (.pair B a b)) (Tm.splitMid A B C h a b)
      (.id (C.subst (inst (.pair B a b))).wk.wk (.var 1) (Tm.at₂ h a b).wk.wk) :=
    M.trans (M.wk (M.var_zero hT) hY) (M.wk (M.wk hV hT) hY) (M.wk (M.wk hz hT) hY)
      (M.var_zero hY) (M.wk (M.wk hW hT) hY)
  refine ⟨.splitBeta hP hA.typed hB.typed hC.typed hh.typed ha.typed hb.typed,
    .mk hI.ok fun c e f => ?_⟩
  have i := hI.ok f
  have k := hm.ok (splitAsg_fits hP hS hA hB hC hh hp f)
  obtain ⟨-, -, e₁, r, -⟩ := semSplit_spec hP hS hA hB hC hh hp f
  have hq := (Derivable.splitStep hP hA.typed hB.typed hC.typed hh.typed ha.typed
    hb.typed).subStable _ _ c.world.ok f.subOk
  have e₂ : code E (.id (C.subst (inst (.pair B a b))) (.split A B C h (.pair B a b))
      (Tm.at₂ h a b)) e = splitBetaCode E A B C h a b e := by
    rw [code_id, splitBetaCode, e₁]; simp only [val, sem_split]
  have hr : (splitBetaCode E A B C h a b e).Rt c (.id c) ((Tm.splitRound A B C h a b).subst e.tm)
      (val E (Tm.splitMid A B C h a b) (splitAsg E A B C h (.pair B a b) e)) := by
    have r' := k.right
    have e₃ : (Tm.splitMid A B C h a b).subst (splitAsg E A B C h (.pair B a b) e).tm =
        (Tm.splitRound A B C h a b).subst e.tm := by
      rw [← Tm.splitMid_inst₂, Exp.subst_subst]
      exact Exp.subst_congr _ (by rintro (_ | _ | i) <;> rfl)
    have e₄ : code E (.id (C.subst (inst (.pair B a b))).wk.wk (.var 1) (Tm.at₂ h a b).wk.wk)
        (splitAsg E A B C h (.pair B a b) e) = splitBetaCode E A B C h a b e := by
      rw [code_id, splitBetaCode, e₁, splitAsg]
      simp only [code, val, sem_wk, sem_var]
      exact congrArg (fun t => Code.id _ _ t _ _)
        ((wk_subst_cons _ _ _).trans (wk_subst_cons _ _ _))
    rwa [e₃, e₄] at r'
  have hg : (splitBetaCode E A B C h a b e).Good := e₂ ▸ i.good
  have hq' : c.world.Has ((Tm.splitStep A B C h a b).subst e.tm)
      (.id (splitBetaCode E A B C h a b e).ty ((Tm.splitRound A B C h a b).subst e.tm)
        ((Exp.splitBeta A B C h a b).subst e.tm)) := by
    rw [← e₂, i.ty]; exact hq
  rw [e₂]
  simp only [val, code, sem_splitBeta]
  refine ⟨hg.move_right hq' hr, trivial, fun c' ρ => ?_⟩
  have e₅ : splitBetaCode E A B C h a b (e.res ρ) = (splitBetaCode E A B C h a b e).res ρ := by
    obtain ⟨-, -, e₁', -⟩ := semSplit_spec hP hS hA hB hC hh hp (f.at_res ρ)
    rw [← e₂, ← i.res, code_id, splitBetaCode, e₁']; simp only [val, sem_split]
  rw [e₅, splitAsg_res hP hS hA hB hC hh hp f, tm_res, tm_res, tm_res, ← hg.move_res hq' hr]
  exact congrArg _ (k.val_res ρ)

end Split

end Values

end ComputationalPaths.DependentPath
