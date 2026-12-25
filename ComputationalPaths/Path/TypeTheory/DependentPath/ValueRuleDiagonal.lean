/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.RealisedFamilies

/-!
# Loops at a function that depend on the argument

Two families of paths that lift to a path between functions.

* `World.Lifts.loop`: the function on the loops at `e` that is constantly `e` has a loop whose value
  at the argument `q` is `q` itself.
* `World.Lifts.diagonal`: if `r x` is a loop at the function `e` for each argument `x`, then the
  values of `r x` at `x` are realised by one loop at `e`.

The second statement follows from the first.  The map that sends `s`, a function from loops at `e`
to functions, to the function `λ x. s (r x) x` takes the loop of the first statement to the
diagonal, up to beta steps.  These steps are natural in the function, and are cancelled with a path
that extensionality gives.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World CategoryTheory
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' : World S R} {A B E P X Y : Ty S} {a b c e f g k m m' p q r s t u v : Tm S}

/-! ## Lifts under substitution and along a path -/

theorem World.Realised.sub (H : Δ.Realised A B f g m) (θ : Hom Δ' Δ) :
    Δ'.Realised (A.subst θ.sub) (B.subst (lift θ.sub)) (f.subst θ.sub) (g.subst θ.sub)
      (m.subst (lift θ.sub)) := by
  obtain ⟨p, hp, e⟩ := H
  have hA := hp.regular.2.id_inv.1.pi_inv.2.1
  have hA' := hA.subStable _ _ Δ'.ok θ.ok
  refine ⟨p.subst θ.sub, hp.sub θ, ?_⟩
  have := Connected.sub (Δ := Δ.more hA) (Δ₁ := Δ'.more hA') e (Hom.under θ hA hA')
  change Connected R _ ((Ty.valuePath B f g).subst (lift θ.sub))
    ((Tm.valueVar B f g p).subst (lift θ.sub)) (m.subst (lift θ.sub)) at this
  rwa [Ty.valuePath_subst, Tm.valueVar_subst] at this

theorem World.Lifts.sub (H : Δ.Lifts A B s t m) (θ : Hom Δ' Δ) :
    Δ'.Lifts (A.subst θ.sub) (B.subst (lift θ.sub)) (s.subst (lift θ.sub)) (t.subst (lift θ.sub))
      (m.subst (lift θ.sub)) := by
  have := Realised.sub H θ
  simpa only [World.Lifts, Exp.subst, Tm.around_subst] using this

/-- Put a term for the newest variable. -/
def World.Hom.put {hX : Derivable R (ty Δ.ctx X)} (ha : Δ.Has a X) : Hom Δ (Δ.more hX) :=
  ⟨inst a, (Hom.id Δ).ok.cons (by
    rw [show X.subst (Hom.id Δ).sub = X from Exp.subst_var X]; exact ha)⟩

theorem wk₂_wk_lift_inst₂ {i : Kind} (t : Exp S i) (b p : Tm S) :
    t.wk.wk.wk.subst (lift (inst₂ b p)) = t.wk := by
  rw [wk_subst_lift, Exp.wk_wk_inst₂]

/-- A term in two variables, `s` of type `P` and `x` of type `A`, sends a path `a` in `P` to a
family over `A` that lifts. -/
theorem World.Lifts.map (hF : S.Functions) (hA : Derivable R (ty Δ.ctx A))
    (hB : Derivable R (ty (Δ.more hA).ctx B))
    {hP : Derivable R (ty (Δ.more hA).ctx P.wk)}
    (hk : ((Δ.more hA).more hP).Has k B.wk) (ha : Δ.Has a (.id P u v)) :
    Δ.Lifts A B (k.subst (inst u.wk)) (k.subst (inst v.wk)) (Tm.ap B k u.wk v.wk a.wk) := by
  have hu : Δ.Has u P := ha.regular.2.id_inv.2.1
  let D := Δ.path hu
  let β := Hom.back hu
  have hA' : Derivable R (ty D.ctx (A.subst β.sub)) := hA.subStable _ _ D.ok β.ok
  let θ : Hom (D.more hA') (Δ.more hA) := Hom.under β hA hA'
  have hB' : Derivable R (ty (D.more hA').ctx (B.subst θ.sub)) :=
    hB.subStable _ _ (D.more hA').ok θ.ok
  have hP' := hP.subStable _ _ (D.more hA').ok θ.ok
  have hk' : ((D.more hA').more hP').Has (k.subst (lift θ.sub)) (B.subst θ.sub).wk :=
    hk.sub' (Hom.under θ hP hP') (wk_subst_lift _ _)
  have hq := Has.more (Hom.path_ok hu) hA'
  have eP : P.wk.subst θ.sub = P.wk.wk.wk := by
    change P.wk.subst (lift β.sub) = _
    rw [wk_subst_lift, Hom.subst_back]
  have hq' : (D.more hA').Has (.var 1) (.id (P.wk.subst θ.sub) u.wk.wk.wk (.var 2)) := by
    rw [eP]; exact hq
  have hm := World.Has.ap₁ (hY := hP') hB' hk' hq'
  have key : ∀ {b p : Tm S}, (Tm.ap (B.subst θ.sub) (k.subst (lift θ.sub)) u.wk.wk.wk (.var 2)
      (.var 1)).subst (lift (inst₂ b p)) = Tm.ap B k u.wk b.wk p.wk := fun {b p} => by
    change (Tm.ap (B.subst (lift β.sub)) (k.subst (lift (lift β.sub))) _ _ _).subst _ = _
    rw [Tm.ap_subst, back_inst₂_lift, back_inst₂_lift₂, wk₂_wk_lift_inst₂]; rfl
  have key' : ∀ (x : Tm S) {b p : Tm S}, ((k.subst (lift θ.sub)).subst (inst x)).subst
      (lift (inst₂ b p)) = k.subst (inst (x.subst (lift (inst₂ b p)))) := fun x b p => by
    change ((k.subst (lift (lift β.sub))).subst _).subst _ = _
    rw [inst_subst₁, back_inst₂_lift₂]
  have eA : ∀ {b p : Tm S}, (A.subst β.sub).subst (inst₂ b p) = A := back_inst₂ _ _ _ _
  have eB : ∀ {b p : Tm S}, (B.subst θ.sub).subst (lift (inst₂ b p)) = B := back_inst₂_lift _ _ _ _
  have hu' := Has.more hu hA
  have := World.Lifts.along hF hu hA' hm ha (by
    rw [key, key', key', eA, eB, wk₂_wk_lift_inst₂]
    exact (World.Lifts.refl hF hA (hk.at₁ hu')).congr hF hA (Connected.ap_refl hB hk hu').flip)
  rw [key, key', key', eA, eB, wk₂_wk_lift_inst₂] at this
  exact this

/-- A path gives a path between constant families. -/
theorem World.Lifts.const (hF : S.Functions) (hA : Derivable R (ty Δ.ctx A))
    (ha : Δ.Has a (.id P u v)) : Δ.Lifts A P.wk u.wk v.wk a.wk := by
  have hP := ha.regular.2.id_inv.1
  have hP' := hP.wk_ty (Δ.more hA).ok
  exact (World.Lifts.map hF hA hP' (hP := hP') (more_var hP') ha).congr hF hA
    (Connected.ap_id (Δ := Δ.more hA) (Has.more ha hA))

/-! ## The generic loop at a constant function -/

/-- **The function on the loops at `e` that is constantly `e` has a loop whose values are the
arguments.** -/
theorem World.Lifts.loop (hF : S.Functions) (he : Δ.Has e E) :
    Δ.Lifts (.id E e e) E.wk e.wk e.wk (.var 0) := by
  have hE := he.regular.2
  let Θ := Δ.more hE
  have hV : Derivable R (ty Θ.ctx (.id E.wk e.wk (.var 0))) :=
    .id (hE.wk_ty Θ.ok) (Has.more he hE) (more_var hE)
  have hq : (Θ.more hV).Has (.var 0) (.id E.wk.wk e.wk.wk (.var 1)) := Hom.path_ok he
  obtain ⟨m, hm, H⟩ := World.Lifts.exists_lift hF hV hq
  -- the correction is constant
  have hc : Δ.Has (m.subst (inst₂ e (.refl e))) (.id E e e) := by
    have := World.Has.sub (Δ := Δ.path he) hm (Hom.base he)
    change Δ.Has _ ((Exp.id E.wk.wk e.wk.wk (.var 1)).subst (inst₂ e (.refl e))) at this
    simp only [Exp.subst, Exp.wk_wk_inst₂, inst₂_one] at this
    exact this
  set c := m.subst (inst₂ e (.refl e)) with ec
  have e₁ : Connected R (Δ.path he).ctx (.id E.wk.wk e.wk.wk (.var 1)) m
      (Tm.trans E.wk.wk e.wk.wk e.wk.wk (.var 1) c.wk.wk (.var 0)) := by
    refine connected_of_base he hm ((World.Has.wk₂ hc he).trans₂ (Hom.path_ok he)) ?_
    change Connected R _ (Exp.subst _ (inst₂ e (.refl e))) (m.subst (inst₂ e (.refl e)))
      ((Tm.trans _ _ _ _ _ _).subst (inst₂ e (.refl e)))
    simp only [Tm.trans_subst, Exp.subst, Exp.wk_wk_inst₂, inst₂_one, inst₂_zero, ← ec]
    exact (Connected.trans_refl₂ hc).flip
  have H' := (H.congr hF hV e₁).sub (Hom.put (hX := hE) he)
  change Δ.Lifts (Exp.subst _ (inst e)) (Exp.subst _ (lift (inst e))) (Exp.subst _ (lift (inst e)))
    (Exp.subst _ (lift (inst e))) (Exp.subst _ (lift (inst e))) at H'
  simp only [Tm.trans_subst, Exp.subst, wk_subst_lift, Exp.wk_inst, inst_zero] at H'
  have hI : Derivable R (ty Δ.ctx (.id E e e)) := .id hE he he
  have hc' : (Δ.more hI).Has c.wk (.id E.wk e.wk e.wk) := Has.more hc hI
  have hv : (Δ.more hI).Has (.var 0) (.id E.wk e.wk e.wk) := more_var hI
  have hs : (Δ.more hI).Has (Tm.symm E.wk e.wk e.wk c.wk) (.id E.wk e.wk e.wk) := hc'.symm₂
  have hcv := hc'.trans₂ hv
  have H₀ := World.Lifts.const hF hI hc.symm₂
  rw [Tm.symm_wk] at H₀
  refine (World.Lifts.trans hF hI hs hcv H₀ H').congr hF hI
    ((cl_eq_iff (hs.trans₂ hcv) hv).1 ?_)
  rw [cl_trans hs hcv, cl_trans hc' hv, cl_symm hc']
  simp [Groupoid.inv_eq_inv]

/-! ## Loops that depend on the argument -/

/-- The value at the newest variable, as a term with one more variable for the function. -/
abbrev Tm.evalVar : Tm S := .app (.var 0) (.var 1)

/-- Exchange the two newest variables. -/
def swapVars : Nat → Tm S := cons (.var 1) (cons (.var 0) fun i => .var (i + 2))

theorem swapVars_lift_inst {i : Kind} (t : Exp S i) (e : Tm S) :
    (t.subst swapVars).subst (lift (inst e)) = t.subst (inst e.wk) := by
  rw [Exp.subst_subst]
  exact Exp.subst_congr _ (by rintro (_ | _ | i) <;> rfl)

theorem swapVars_inst {i : Kind} (t : Exp S i) (e : Tm S) :
    (t.subst swapVars).subst (inst e.wk) = t.subst (lift (inst e)) := by
  rw [Exp.subst_subst]
  exact Exp.subst_congr _ (by rintro (_ | _ | i) <;> rfl)

theorem swapVars_swapVars {i : Kind} (t : Exp S i) : (t.subst swapVars).subst swapVars = t := by
  rw [Exp.subst_subst]
  exact (Exp.subst_congr _ (by rintro (_ | _ | i) <;> rfl)).trans (Exp.subst_var _)

theorem wk_swapVars {i : Kind} (t : Exp S i) : t.wk.subst swapVars = t.ren (liftRen Nat.succ) := by
  rw [Exp.wk, Exp.subst_ren, Exp.ren_eq_subst]
  exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)

theorem wk_wk_swapVars {i : Kind} (t : Exp S i) : t.wk.wk.subst swapVars = t.wk.wk := by
  rw [Exp.wk, Exp.wk, Exp.ren_ren, Exp.subst_ren, Exp.ren_eq_subst]
  exact Exp.subst_congr _ (fun _ => rfl)

/-- The map that exchanges the two newest variables, if they do not depend on each other. -/
def World.Hom.swap (hA : Derivable R (ty Δ.ctx A)) (hY : Derivable R (ty Δ.ctx Y))
    (hY' : Derivable R (ty (Δ.more hA).ctx Y.wk)) (hA' : Derivable R (ty (Δ.more hY).ctx A.wk)) :
    Hom ((Δ.more hY).more hA') ((Δ.more hA).more hY') where
  sub := swapVars
  ok i T l := by
    have hc := ((Δ.more hY).more hA').ok
    rcases l with _ | l
    · rw [wk_swapVars, show Y.wk.ren (liftRen Nat.succ) = Y.wk.wk by
        rw [Exp.wk, Exp.wk, Exp.ren_ren, Exp.ren_ren]; rfl]
      exact .var hc (.succ .zero)
    · rcases l with _ | l
      · rw [wk_wk_swapVars]
        exact .var hc .zero
      · rw [wk_wk_swapVars]
        exact .var hc (.succ (.succ l))

/-- **The diagonal of a family of loops lifts.**  Let `r x` be a loop at the function `e` for each
argument `x`.  Then the family of the values of `r x` at `x` lifts. -/
theorem World.Lifts.diagonal (he : Δ.Has e (.pi A B))
    (hr : Derivable R (tm (A :: Δ.ctx) r (.id (Exp.pi A B).wk e.wk e.wk))) :
    Δ.Lifts A B (.app e.wk (.var 0)) (.app e.wk (.var 0)) (Tm.ap B Tm.evalVar e.wk e.wk r) := by
  obtain ⟨hF, hA, hB⟩ := he.regular.2.pi_inv
  have hE := he.regular.2
  let E : Ty S := .pi A B
  let Θ := Δ.more hA
  have hr : Θ.Has r (.id E.wk e.wk e.wk) := hr
  have he' : Θ.Has e.wk E.wk := Has.more he hA
  have hE' := he'.regular.2
  have hV : Derivable R (ty Δ.ctx (.id (.pi A B) e e)) := .id hE he he
  let V : Ty S := .id E e e
  have hev : (Θ.more hE').Has Tm.evalVar B.wk := World.Has.evalVar he hA hE'
  -- the loop on the constant function
  have H := World.Lifts.loop hF he
  let c : Tm S := .lam V E.wk e.wk
  have hc : Δ.Has c (.pi V E.wk) := .lam hF hV (Has.more he hV).regular.2 (Has.more he hV)
  obtain ⟨a, ha, H⟩ := H
  have ha : Δ.Has a (.id (.pi V E.wk) c c) := ha
  have hP := hc.regular.2
  have hP' := hP.wk_ty Θ.ok
  -- its value at `r x`
  have hr' : Θ.Has r V.wk := hr
  let f : Tm S := .app (.var 0) r.wk
  have hf : (Θ.more hP').Has f E.wk.wk := by
    have hv : (Θ.more hP').Has (.var 0) (Ty.arr V E).wk.wk := more_var hP'
    rw [Ty.arr_wk₂] at hv
    exact World.Has.arr_app hv (Has.more hr' hP')
  let bt : Tm S := .lamBeta e.wk.wk r
  let τ : Hom Θ (Δ.more hV) := ⟨cons r fun i => .var (i + 1), (Hom.drop hA).ok.cons (by
    rw [show V.subst (Hom.drop hA).sub = V.wk from subst_drop V hA]; exact hr')⟩
  have wτ : ∀ {i : Kind} (t : Exp S i), t.wk.subst τ.sub = t.wk := fun t => by
    rw [Exp.wk, Exp.subst_ren, Exp.ren_eq_subst]; rfl
  have ebt : (e.wk.ren (liftRen Nat.succ)).subst (lift τ.sub) = e.wk.wk := by
    rw [Exp.wk, Exp.wk, Exp.ren_ren, Exp.ren_ren, Exp.subst_ren, Exp.ren_eq_subst]; rfl
  have hbt : Θ.Has bt (.id E.wk (.app c.wk r) e.wk) := by
    have := (World.Has.betaVar hF hV (Has.more he hV)).sub τ
    change Θ.Has (.lamBeta ((e.wk.ren (liftRen Nat.succ)).subst (lift τ.sub)) r)
      (.id (E.wk.subst τ.sub) (.app (c.wk.subst τ.sub) r) (e.wk.subst τ.sub)) at this
    rw [wτ, wτ, wτ, ebt] at this
    exact this
  have v₁ : Connected R Θ.ctx (.id E.wk (.app c.wk r) (.app c.wk r))
      (Tm.ap E.wk f c.wk c.wk a.wk)
      (Tm.trans E.wk (.app c.wk r) e.wk (.app c.wk r) bt (Tm.trans E.wk e.wk e.wk (.app c.wk r) r
        (Tm.symm E.wk (.app c.wk r) e.wk bt))) := by
    have := Connected.sub (Δ := Δ.more hV) H τ
    rw [Tm.valueVar_eq_ap, Tm.ap_subst, wτ, wτ, wτ] at this
    change Connected R _ (.id (E.wk.subst τ.sub) (.app (c.wk.subst τ.sub) r)
      (.app (c.wk.subst τ.sub) r)) _ (Exp.subst _ _) at this
    simp only [Tm.around, Tm.trans_subst, Tm.symm_subst] at this
    change Connected R _ _ _ (Tm.trans (E.wk.subst τ.sub) (.app (c.wk.subst τ.sub) r)
      (e.wk.subst τ.sub) (.app (c.wk.subst τ.sub) r)
      (.lamBeta ((e.wk.ren (liftRen Nat.succ)).subst (lift τ.sub)) r)
      (Tm.trans (E.wk.subst τ.sub) (e.wk.subst τ.sub) (e.wk.subst τ.sub)
        (.app (c.wk.subst τ.sub) r) r (Tm.symm (E.wk.subst τ.sub) (.app (c.wk.subst τ.sub) r)
          (e.wk.subst τ.sub)
          (.lamBeta ((e.wk.ren (liftRen Nat.succ)).subst (lift τ.sub)) r)))) at this
    rw [wτ, wτ, wτ, ebt] at this
    exact this
  -- the same loop at a variable function
  let cg : Tm S := .lam V.wk.wk E.wk.wk.wk (.var 1)
  let f' : Tm S := .app cg r.wk
  have hV₂ : Derivable R (ty (Θ.more hE').ctx V.wk.wk) := (hV.wk_ty Θ.ok).wk_ty (Θ.more hE').ok
  have hg : (Θ.more hE').Has (.var 0) E.wk.wk := more_var hE'
  have hg' : ((Θ.more hE').more hV₂).Has (.var 1) E.wk.wk.wk := Has.more hg hV₂
  have hcg : (Θ.more hE').Has cg (Ty.arr V.wk.wk E.wk.wk) := .lam hF hV₂ hg'.regular.2 hg'
  have hf' : (Θ.more hE').Has f' E.wk.wk := World.Has.arr_app hcg (Has.more hr' hE')
  have hb : (Θ.more hE').Has (.lamBeta (.var 1) r.wk) (.id E.wk.wk f' (.var 0)) := by
    have := Derivable.lamBeta hF hV₂ hg'.regular.2 hg' (Has.more hr' hE')
    rwa [Exp.wk_inst] at this
  let κ : Tm S := .app f (.var 1)
  let k₁ : Tm S := .app f' (.var 1)
  have hκ : (Θ.more hP').Has κ B.wk := World.Has.after hf hev
  have hk₁ : (Θ.more hE').Has k₁ B.wk := World.Has.after hf' hev
  have ecw : c.wk = .lam V.wk E.wk.wk e.wk.wk := by
    have h : ∀ {i : Kind} (t : Exp S i), t.wk.ren (liftRen Nat.succ) = t.wk.wk := fun t => by
      rw [Exp.wk, Exp.wk, Exp.ren_ren, Exp.ren_ren]; rfl
    rw [Exp.wk, Exp.ren, h, h]
  have ec : κ.subst (inst c.wk) = k₁.subst (inst e.wk) := by
    change Exp.app (.app c.wk (r.wk.subst (inst c.wk))) (.var 0) =
      .app (.app (.lam (V.wk.wk.subst (inst e.wk)) (E.wk.wk.wk.subst (lift (inst e.wk))) e.wk.wk)
        (r.wk.subst (inst e.wk))) (.var 0)
    simp only [wk_subst_lift, Exp.wk_inst]
    rw [ecw]
  have M := World.Lifts.map hF hA hB hκ ha
  have v₂ : Connected R Θ.ctx (.id B (k₁.subst (inst e.wk)) (k₁.subst (inst e.wk)))
      (Tm.ap B κ c.wk c.wk a.wk) (Tm.ap B k₁ e.wk e.wk r) := by
    have ef : f.subst (inst c.wk) = .app c.wk r := by
      change Exp.app c.wk (r.wk.subst (inst c.wk)) = _
      rw [Exp.wk_inst]
    have ef' : f'.subst (inst e.wk) = .app c.wk r := by
      change Exp.app
        (.lam (V.wk.wk.subst (inst e.wk)) (E.wk.wk.wk.subst (lift (inst e.wk))) e.wk.wk)
        (r.wk.subst (inst e.wk)) = _
      simp only [wk_subst_lift, Exp.wk_inst]
      rw [ecw]
    have w₁ := Connected.ap_comp (hY := hP') (hZ := hE') hB hev hf (Has.more ha hA)
    have w₂ := Connected.ap_comp (hY := hE') (hZ := hE') hB hev hf' hr
    have w₃ := Connected.natural (hY := hE') hE' hf' (more_var hE') hb hr
    rw [ef] at w₁
    rw [ef'] at w₂ w₃
    have hbe : Exp.subst (.lamBeta (.var 1) r.wk) (inst e.wk) = bt := by
      change Exp.lamBeta e.wk.wk (r.wk.subst (inst e.wk)) = _
      rw [Exp.wk_inst]
    rw [hbe] at w₃
    have h₀ : Θ.Has (Tm.ap E.wk f' e.wk e.wk r) (.id E.wk (.app c.wk r) (.app c.wk r)) := by
      have := World.Has.ap₁ (hY := hE') hE' hf' hr
      rwa [ef'] at this
    have h₁ : Θ.Has (Tm.ap E.wk (.var 0) e.wk e.wk r) (.id E.wk e.wk e.wk) :=
      World.Has.ap₁ (hY := hE') hE' (more_var hE') hr
    have w₃ : Connected R Θ.ctx (.id E.wk (.app c.wk r) e.wk)
        (Tm.trans E.wk (.app c.wk r) (.app c.wk r) e.wk (Tm.ap E.wk f' e.wk e.wk r) bt)
        (Tm.trans E.wk (.app c.wk r) e.wk e.wk bt (Tm.ap E.wk (.var 0) e.wk e.wk r)) := w₃
    have w₄ := (cl_eq_iff (h₀.trans₂ hbt) (hbt.trans₂ h₁)).2 w₃
    have w₅ : cl h₁ = cl hr := (Connected.ap_id (Δ := Θ) hr).cl_eq
    rw [cl_trans h₀ hbt, cl_trans hbt h₁, w₅] at w₄
    have w₆ : Connected R Θ.ctx (.id E.wk (.app c.wk r) (.app c.wk r))
        (Tm.ap E.wk f c.wk c.wk a.wk) (Tm.ap E.wk f' e.wk e.wk r) :=
      v₁.then ((cl_eq_iff (hbt.trans₂ (hr.trans₂ hbt.symm₂)) h₀).1 (by
        rw [cl_trans hbt (hr.trans₂ hbt.symm₂), cl_trans hr hbt.symm₂, cl_symm hbt,
          ← Category.assoc, ← w₄]
        simp [Groupoid.inv_eq_inv]))
    rw [show k₁.subst (inst e.wk) = .app (.app c.wk r) (.var 0) from
      congrArg (fun z => Exp.app z (.var 0)) ef']
    exact w₁.flip.then ((Connected.ap_congr (hY := hE') hB hev w₆).then w₂)
  -- from `k₁` to the value at `x`
  have hE₂ := hE.wk_ty (Δ.more hE).ok
  have hAE : Derivable R (ty (Δ.more hE).ctx A.wk) := hA.wk_ty (Δ.more hE).ok
  let σ := Hom.swap hA hE hE' hAE
  let σ' : Hom (Θ.more hE') ((Δ.more hE).more hAE) := Hom.swap hE hA hAE hE'
  have : ∃ n, (Θ.more hE').Has n (.id B.wk k₁ Tm.evalVar) ∧
      Δ.Lifts A B (k₁.subst (inst e.wk)) (.app e.wk (.var 0)) (n.subst (inst e.wk)) := by
    obtain ⟨m₀, hm₀⟩ : Connected R (Θ.more hE').ctx B.wk k₁ Tm.evalVar := by
      have := Connected.fn_app (A := A.wk.wk) (X := B.wkUnder.wkUnder)
        (⟨_, hb⟩ : Connected R _ E.wk.wk f' (.var 0))
        (Has.more (more_var hA) hE')
      have e : B.wkUnder.wkUnder.subst (inst (.var 1)) = B.wk := by
        rw [Exp.wkUnder, Exp.wkUnder, Exp.ren_ren, Exp.subst_ren, Exp.wk, Exp.ren_eq_subst]
        exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
      rwa [show Exp.subst B.wkUnder.wkUnder (inst (Exp.var 0).wk) = B.wk from e] at this
    have hm₁ := World.Has.sub (Δ := Θ.more hE') hm₀ σ
    obtain ⟨m, hm, M'⟩ := World.Lifts.exists_lift hF hAE hm₁
    have hn := World.Has.sub (Δ := (Δ.more hE).more hAE) hm σ'
    refine ⟨_, by
      change World.Has _ _ (.id ((B.wk.subst swapVars).subst swapVars)
        ((k₁.subst swapVars).subst swapVars) ((Tm.evalVar.subst swapVars).subst swapVars)) at hn
      rwa [swapVars_swapVars, swapVars_swapVars, swapVars_swapVars] at hn, ?_⟩
    have N := M'.sub (Hom.put (hX := hE) he)
    change Δ.Lifts (A.wk.subst (inst e)) ((B.wk.subst swapVars).subst (lift (inst e)))
      ((k₁.subst swapVars).subst (lift (inst e)))
      ((Tm.evalVar.subst swapVars).subst (lift (inst e))) (m.subst (lift (inst e))) at N
    rw [swapVars_lift_inst, swapVars_lift_inst, swapVars_lift_inst, Exp.wk_inst, Exp.wk_inst,
      ← swapVars_inst m] at N
    exact N
  obtain ⟨n, hn, N⟩ := this
  have hn₀ : Θ.Has (n.subst (inst e.wk)) (.id B (k₁.subst (inst e.wk)) (.app e.wk (.var 0))) := by
    have := hn.sub (Hom.put he')
    change Θ.Has _ ((Exp.id B.wk k₁ Tm.evalVar).subst (inst e.wk)) at this
    simp only [Exp.subst, Exp.wk_inst, inst_zero] at this
    exact this
  have hk₀ := World.Has.ap₁ (hY := hE') hB hk₁ hr
  have hk₂ : Θ.Has (Tm.ap B Tm.evalVar e.wk e.wk r)
      (.id B (.app e.wk (.var 0)) (.app e.wk (.var 0))) := World.Has.ap₁ (hY := hE') hB hev hr
  have nat := Connected.natural (hY := hE') hB hk₁ hev hn hr
  rw [ec] at M
  have M' := M.congr hF hA v₂
  refine ((N.symm hF hA hn₀).trans hF hA hn₀.symm₂ (hk₀.trans₂ hn₀)
    (M'.trans hF hA hk₀ hn₀ N)).congr hF hA
    ((cl_eq_iff (hn₀.symm₂.trans₂ (hk₀.trans₂ hn₀)) hk₂).1 ?_)
  have nat' := (cl_eq_iff (hk₀.trans₂ hn₀) (hn₀.trans₂ hk₂)).2 nat
  rw [cl_trans hn₀.symm₂ (hk₀.trans₂ hn₀), nat', cl_trans hn₀ hk₂, cl_symm hn₀]
  simp [Groupoid.inv_eq_inv]

end ComputationalPaths.DependentPath
