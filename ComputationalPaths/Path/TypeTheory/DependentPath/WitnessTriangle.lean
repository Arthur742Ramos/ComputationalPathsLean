/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessRules
import ComputationalPaths.Path.TypeTheory.DependentPath.Triangle

/-!
# The triangle rule moves witnesses
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' Δ'' : World S R} {Γ : Ctx S} {A B C X : Ty S} {a a' b c d f h p q s t z z' : Tm S}
variable {σ τ : Nat → Tm S} {w : Nat → W Δ} {x x₀ x₁ xa xa' xz xz' y : W Δ}

/-! ## Composition and inverses -/

/-- Moving along a composite. -/
theorem Moves.trans {z : W Δ} (hp : Δ.Has p (.id A a b)) (hx : Is (form A) a x)
    (H : Moves Δ (.var 1) a b p x y) (H' : Moves Δ (.var 1) b c q y z) :
    Moves Δ (.var 1) a c (Tm.trans A a b c p q) x z := by
  obtain ⟨A', T, hb, hq, hv, Y, hY, rfl, rfl⟩ := H'
  obtain rfl := hp.regular.2.id_inv.2.2.unique hb
  obtain rfl := (Hom.end_ok hb).unique hv
  obtain ⟨hA, ha, _⟩ := hp.regular.2.id_inv
  have e₀ : (Exp.id A.wk.wk a.wk.wk (.var 1)).subst (Hom.base hb).sub = .id A a b := by
    simp only [Exp.subst, Hom.wk_base]; rfl
  obtain ⟨hr, e⟩ := jOver_spec hb (B := .id A.wk.wk a.wk.wk (.var 1)) (d := p)
    (.id (.wk₂_ty Δ.ok hA hb hA) (.wk₂_tm Δ.ok hA hb ha) (Hom.end_ok hb)) (by rwa [e₀])
  rw [e₀] at e
  have := (Moves.of_start hb hr (x := x.res (Hom.back hb)) (by
    rw [form_ren, form_ren]; exact hx.back hb) hY (by
      rw [W.res_back_base, Hom.wk_base]; exact H.congr e.flip hx)).res (Hom.at hb hq)
  rw [W.res_back_at, Hom.wk_at] at this
  rw [Tm.trans, ← jOver_inst₂]
  exact this

/-- Moving along an inverse. -/
theorem Moves.symm (H : Moves Δ (.var 1) a b p x y) (hp : Δ.Has p (.id A a b)) :
    Moves Δ (.var 1) b a (Tm.symm A a b p) y x := by
  obtain ⟨A', T, ha, hp', hv, Y, hY, rfl, rfl⟩ := H
  obtain rfl := hp.regular.2.id_inv.2.1.unique ha
  obtain rfl := (Hom.end_ok ha).unique hv
  have hA := ha.regular.2
  have hr₀ : Δ.Has (.refl a) (.id A a a) := .refl hA ha
  have e₀ : (Exp.id A.wk.wk (.var 1) a.wk.wk).subst (Hom.base ha).sub = .id A a a := by
    simp only [Exp.subst, Hom.wk_base]; rfl
  obtain ⟨hr, e⟩ := jOver_spec ha (B := .id A.wk.wk (.var 1) a.wk.wk) (d := .refl a)
    (.id (.wk₂_ty Δ.ok hA ha hA) (Hom.end_ok ha) (.wk₂_tm Δ.ok hA ha ha)) (by rwa [e₀])
  rw [e₀] at e
  have hY₀ : Is (form A) a (Y.res (Hom.base ha)) := by
    have := hY.res (Hom.base ha); rwa [form_ren, form_ren] at this
  have := (Moves.of_start ha hr hY (y := (Y.res (Hom.base ha)).res (Hom.back ha)) (by
    rw [form_ren, form_ren]; exact hY₀.back ha) (by
      rw [W.res_back_base, Hom.wk_base]; exact Moves.of_refl e hY₀)).res (Hom.at ha hp)
  rw [W.res_back_at, Hom.wk_at] at this
  rw [Tm.symm, ← jOver_inst₂]
  exact this

/-! ## Terms over a path -/

/-- **A term in an environment over a path** moves its witness at the one end to that at the
other. -/
theorem TmOk.moves (ht : TmOk R Γ t X) (tt : Derivable R (.tm Γ t X)) (h : Δ.Has a A)
    (hp : Δ.Has p (.id A a b)) {ω : Nat → W (Δ.path h)} (e : Env Γ (Δ.path h) τ ω) :
    Moves Δ (t.subst τ) a b p
      (wit t Δ (thenSub τ (Hom.base h).sub) (resAll ω (Hom.base h)))
      (wit t Δ (thenSub τ (Hom.at h hp).sub) (resAll ω (Hom.at h hp))) :=
  ⟨A, X.subst τ, h, hp, e.tm tt, wit t _ τ ω, by rw [form_subst]; exact ht.is e,
    (ht.natural e _).symm, (ht.natural e _).symm⟩

theorem Point.pair_fst (H : Point (.sig A B) Δ σ w t x) (hA : Derivable R (.ty Γ A))
    (hB : Derivable R (.ty (A :: Γ) B)) (e : Env Γ Δ σ w) : Point A Δ σ w (.fst t) x.fst :=
  ⟨.fst (e.ty hA) (e.under hA hB) H.has, H.is.fst, H.fits.1⟩

theorem Point.pair_snd (H : Point (.sig A B) Δ σ w t x) (hA : Derivable R (.ty Γ A))
    (hB : Derivable R (.ty (A :: Γ) B)) (e : Env Γ Δ σ w) :
    Point B Δ (cons (.fst t) σ) (cons x.fst w) (.snd t) x.snd :=
  ⟨by rw [← lift_inst]; exact .snd (e.ty hA) (e.under hA hB) H.has, H.is.snd, H.fits.2⟩

/-- The premises for a term that depends on the components of a pair. -/
structure CompData (R : Relations G) (Γ : Ctx S) (A B X : Ty S) (h : Tm S) : Prop where
  /-- The type of the first component. -/
  okA : TyOk R Γ A
  /-- It is typed. -/
  tA : Derivable R (.ty Γ A)
  /-- The type of the second component. -/
  okB : TyOk R (A :: Γ) B
  /-- It is typed. -/
  tB : Derivable R (.ty (A :: Γ) B)
  /-- The term. -/
  okh : TmOk R (B :: A :: Γ) h X.wk.wk
  /-- It is typed. -/
  th : Derivable R (.tm (B :: A :: Γ) h X.wk.wk)

section Comp

variable (H : CompData R Γ A B X h) (e : Env Γ Δ σ w)
include H e

theorem CompData.subst_wk₂ (hz : Δ.Has z C) (a b : Tm S) :
    X.wk.wk.subst (cons b (cons a (thenSub σ (Hom.back hz).sub))) = (X.subst σ).wk.wk := by
  rw [wk_subst_cons, wk_subst_cons, subst_back_env]

/-- The first component moves. -/
theorem CompData.moves_onSnd (ha : Point A Δ σ w a xa)
    (hz : Point B Δ (cons a σ) (cons xa w) z xz)
    (hq : Δ.Has q (.id (B.subst (cons a σ)) z z')) (M : Moves Δ (.var 1) z z' q xz xz') :
    Moves Δ (.var 1) (h.subst (cons z (cons a σ))) (h.subst (cons z' (cons a σ)))
      (Tm.map (X.subst σ) (Tm.onSnd (h.subst (lift (lift σ))) a) z z' q)
      (wit h Δ (cons z (cons a σ)) (cons xz (cons xa w)))
      (wit h Δ (cons z' (cons a σ)) (cons xz' (cons xa w))) := by
  have ea : Env (A :: Γ) Δ _ _ := Env.cons e H.okA ha
  obtain ⟨Y, hY, E, eY⟩ := exists_endEnv H.okB ea hz.has hz.is hz.fits
  have mY : Moves Δ (.var 1) _ _ _ _ (Y.res (Hom.at hz.has hq)) :=
    ⟨_, _, hz.has, hq, Hom.end_ok hz.has, Y, by rwa [form_ren, form_ren, form_subst], E, rfl⟩
  have K := TmOk.moves H.okh H.th hz.has hq eY
  rw [Hom.base, endEnv_at, endEnv_at, endEnv_wit_at, endEnv_wit_at, ← Hom.base, E,
    mY.right_unique M] at K
  have e₁ : h.subst (cons (.var 1) (thenSub (cons a σ) (Hom.back hz.has).sub)) =
      Tm.onSnd (h.subst (lift (lift σ))) a := by
    rw [Tm.onSnd, subst_thenSub]
    refine Exp.subst_congr _ ?_
    rintro (_ | _ | i)
    · rfl
    · exact Hom.subst_back _ _
    · change (σ i).subst _ = ((σ i).wk.wk).subst _
      rw [wk_subst_cons, wk_subst_cons]; rfl
  have hu := eY.tm H.th
  rw [thenSub_cons, H.subst_wk₂ e hz.has] at hu
  rw [thenSub_cons] at K e₁
  rw [e₁] at K hu
  have := K.map hz.has hq hu
  rw [Tm.onSnd_inst₂, Tm.onSnd_inst₂] at this
  sorry

end Comp

end ComputationalPaths.DependentPath
