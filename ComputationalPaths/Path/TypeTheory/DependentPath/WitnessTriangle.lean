/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.TriangleAll
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessRules

/-!
# The eta step for pairs respects witnesses

* `Moves.trans`, `Moves.symm`: moving along a composite and along an inverse.
* `TmOk.moves`: a term over a path moves its witness at the one end to that at the other.
* `CompData.moves_map₂`: a term that depends on the two components of a pair moves its
  witness along the two beta steps.
* `TmOk.pairEta`: **with the triangle rule the eta step respects witnesses.**  The rule says
  that the pair of the components of `s` computes in the same way by the eta step and by the
  beta steps.  The beta steps move the witness as expected, and a pair of witnesses
  determines its components (`witPair_inj`).

The triangle rule is needed: without it there is a closed loop that no base path accounts
for (`etaLoop_not_connected`).
-/

namespace ComputationalPaths.DependentPath

attribute [local irreducible] World.path

open TypedPath Judgement LiveWorld
open World hiding Hom
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' Δ'' : LiveWorld S R} {Γ : Ctx S} {A B C X : Ty S}
  {a a' b c d f h p q s t z z' : Tm S}
variable {σ τ : Nat → Tm S} {w : Nat → W Δ} {x x₀ x₁ xa xa' xz xz' y : W Δ}

/-! ## Composition and inverses -/

/-- Moving along a composite. -/
theorem Moves.trans {z : W Δ} (h₀ : Δ.Has a A) (hx : Is (form A) a x)
    (H : Moves Δ (.var 1) a b p x y) (H' : Moves Δ (.var 1) b c q y z) :
    Moves Δ (.var 1) a c (Tm.trans A a b c p q) x z := by
  have hp : Δ.Has p (.id A a b) := by
    obtain ⟨A', _, ha', hp, _⟩ := H; obtain rfl := h₀.unique ha'; exact hp
  obtain ⟨A', T, hb, hq, hv, Y, hY, rfl, rfl⟩ := H'
  obtain rfl := hp.regular.2.id_inv.2.2.unique hb
  obtain rfl := (Hom.end_ok hb).unique hv
  obtain ⟨hA, ha, _⟩ := hp.regular.2.id_inv
  have e₀ : (Exp.id A.wk.wk a.wk.wk (.var 1)).subst (Hom.base hb).sub = .id A a b := by
    simp only [Exp.subst, Hom.wk_base]; rfl
  have ha₂ : (Δ.path hb).Has a.wk.wk A.wk.wk := World.Has.wk₂ ha hb
  have hB : Derivable R (.ty (Δ.path hb).ctx (.id A.wk.wk a.wk.wk (.var 1))) :=
    .id ha₂.regular.2 ha₂ (Hom.end_ok hb)
  obtain ⟨hr, e⟩ := jOver_spec hb hB (d := p) (by rw [e₀]; exact hp)
  rw [e₀] at e
  have := (Moves.of_start hb hr (x := x.res (Hom.back hb)) (by
    rw [form_ren, form_ren]; exact hx.back hb) hY (by
      rw [W.res_back_base, Hom.wk_base]; exact H.congr e.flip hx)).res (Hom.at hb hq)
  rw [W.res_back_at, Hom.wk_at] at this
  rw [Tm.trans, ← jOver_inst₂]
  exact this

/-- Moving along an inverse. -/
theorem Moves.symm (H : Moves Δ (.var 1) a b p x y) (h₀ : Δ.Has a A) :
    Moves Δ (.var 1) b a (Tm.symm A a b p) y x := by
  obtain ⟨A', T, ha, hp, hv, Y, hY, rfl, rfl⟩ := H
  obtain rfl := h₀.unique ha
  obtain rfl := (Hom.end_ok ha).unique hv
  have hA := ha.regular.2
  have hr₀ : Δ.Has (.refl a) (.id A a a) := .refl hA ha
  have e₀ : (Exp.id A.wk.wk (.var 1) a.wk.wk).subst (Hom.base ha).sub = .id A a a := by
    simp only [Exp.subst, Hom.wk_base]; rfl
  obtain ⟨hr, e⟩ := jOver_spec ha (B := .id A.wk.wk (.var 1) a.wk.wk) (d := .refl a)
    (.id (ha.wk₂ ha).regular.2 (Hom.end_ok ha) (ha.wk₂ ha)) (by rwa [e₀])
  rw [e₀] at e
  have hY₀ : Is (form A) a (Y.res (Hom.base ha)) := by
    have := hY.res (Hom.base ha); rwa [form_ren, form_ren] at this
  have := (Moves.of_start ha hr hY (y := (Y.res (Hom.base ha)).res (Hom.back ha)) (by
    rw [form_ren, form_ren]; exact hY₀.back ha) (by
      rw [W.res_back_base, Hom.wk_base]; exact Moves.of_refl e hY₀)).res (Hom.at ha hp)
  rw [W.res_back_at, Hom.wk_at] at this
  rw [Tm.symm, ← jOver_inst₂]
  exact this

theorem Moves.is_left (H : Moves Δ (.var 1) a b p x y) (h₀ : Δ.Has a A) (hy : Is (form A) b y) :
    Is (form A) a x := by
  have hp : Δ.Has p (.id A a b) := by
    obtain ⟨A', _, ha', hp, _⟩ := H; obtain rfl := h₀.unique ha'; exact hp
  obtain ⟨x', H', hx⟩ := exists_bwd hp hy
  rwa [H.left_unique H']

/-! ## Terms over a path -/

/-- **A term in an environment over a path** moves its witness at the one end to that at the
other. -/
theorem TmOk.moves (ht : TmOk R Γ t X) (tt : Derivable R (.tm Γ t X)) (h : Δ.Has a A)
    (hp : Δ.Has p (.id A a b)) {ω : Nat → W (Δ.path h)} (e : WEnv Γ (Δ.path h) τ ω) :
    Moves Δ (t.subst τ) a b p
      (wit t Δ (thenSub τ (Hom.base h).sub) (resAll ω (Hom.base h)))
      (wit t Δ (thenSub τ (Hom.at h hp).sub) (resAll ω (Hom.at h hp))) :=
  ⟨A, X.subst τ, h, hp, e.tm tt, wit t _ τ ω, by rw [form_subst]; exact ht.is e,
    (ht.natural e _).symm, (ht.natural e _).symm⟩

theorem Point.pair_fst (H : Point (.sig A B) Δ σ w t x) (hA : Derivable R (.ty Γ A))
    (hB : Derivable R (.ty (A :: Γ) B)) (e : WEnv Γ Δ σ w) : Point A Δ σ w (.fst t) x.fst :=
  ⟨.fst (e.ty hA) (e.under hA hB) H.has, H.is.fst, H.fits.1⟩

theorem Point.pair_snd (H : Point (.sig A B) Δ σ w t x) (hA : Derivable R (.ty Γ A))
    (hB : Derivable R (.ty (A :: Γ) B)) (e : WEnv Γ Δ σ w) :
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

theorem at₂_lift (h a z : Tm S) (σ : Nat → Tm S) :
    Tm.at₂ (h.subst (lift (lift σ))) a z = h.subst (cons z (cons a σ)) := by
  rw [Tm.at₂, subst_thenSub]
  refine Exp.subst_congr _ ?_
  rintro (_ | _ | i)
  · rfl
  · rfl
  · exact Exp.wk_wk_inst₂ _ _ _

theorem endEnv₂_at (h : Δ.Has s A) (hp : Δ.Has p (.id A s t)) (v : Tm S) (σ : Nat → Tm S) :
    thenSub (cons v (cons (.var 1) (thenSub σ (Hom.back h).sub))) (Hom.at h hp).sub =
      cons (v.subst (inst₂ t p)) (cons t σ) := by
  rw [thenSub_cons, endEnv_at]; rfl

theorem endEnv₂_wit_at (h : Δ.Has s A) (hp : Δ.Has p (.id A s t)) (Z Y : W (Δ.path h))
    (w : Nat → W Δ) : resAll (cons Z (cons Y (resAll w (Hom.back h)))) (Hom.at h hp) =
      cons (Z.res (Hom.at h hp)) (cons (Y.res (Hom.at h hp)) w) := by
  rw [resAll_cons, endEnv_wit_at]

theorem subst_wk₂_back (hz : Δ.Has z C) (a b : Tm S) :
    X.wk.wk.subst (cons b (cons a (thenSub σ (Hom.back hz).sub))) = (X.subst σ).wk.wk := by
  rw [wk_subst_cons, wk_subst_cons, subst_back_env]

section Comp

variable (H : CompData R Γ A B X h) (e : WEnv Γ Δ σ w)
include H e

/-- The second component moves. -/
theorem CompData.moves_onSnd (ha : Point A Δ σ w a xa)
    (hz : Point B Δ (cons a σ) (cons xa w) z xz)
    (hq : Δ.Has q (.id (B.subst (cons a σ)) z z')) (M : Moves Δ (.var 1) z z' q xz xz') :
    Moves Δ (.var 1) (h.subst (cons z (cons a σ))) (h.subst (cons z' (cons a σ)))
      (Tm.map (X.subst σ) (Tm.onSnd (h.subst (lift (lift σ))) a) z z' q)
      (wit h Δ (cons z (cons a σ)) (cons xz (cons xa w)))
      (wit h Δ (cons z' (cons a σ)) (cons xz' (cons xa w))) := by
  have ea : WEnv (A :: Γ) Δ _ _ := WEnv.cons e H.okA ha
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
  rw [thenSub_cons, subst_wk₂_back hz.has] at hu
  rw [thenSub_cons] at K e₁
  rw [e₁] at K hu
  have := K.map hz.has hu
  rwa [Tm.onSnd_inst₂, Tm.onSnd_inst₂, at₂_lift, at₂_lift] at this

omit H e in
theorem jOver_wk (B : Ty S) (a z : Tm S) : jOver B.wk a z =
    Tm.transport ((B.ren (liftRen Nat.succ)).ren (liftRen Nat.succ)) a.wk.wk (.var 1) (.var 0)
      z.wk.wk := by
  rw [jOver, Tm.transport]
  congr 1
  simp only [Exp.wkOver, Exp.wk, Exp.ren_ren]
  exact congrArg (fun ρ => B.ren ρ) (funext fun i => by cases i <;> rfl)

/-- The first component moves, and the second is transported. -/
theorem CompData.moves_onFst (ha : Point A Δ σ w a xa)
    (hz : Δ.Has z ((B.subst (lift σ)).subst (inst a)))
    (h₀ : Fits B Δ (cons a σ) (cons xa w)
      (Tm.transport (B.subst (lift σ)) a a (.refl a) z) x₀)
    (hp : Δ.Has p (.id (A.subst σ) a a')) (M : Moves Δ (.var 1) a a' p xa xa')
    (M' : Moves Δ (jOver (B.subst (lift σ)).wk a z) a a' p x₀ x₁) :
    Moves Δ (.var 1)
      (h.subst (cons (Tm.transport (B.subst (lift σ)) a a (.refl a) z) (cons a σ)))
      (h.subst (cons (Tm.transport (B.subst (lift σ)) a a' p z) (cons a' σ)))
      (Tm.map (X.subst σ) (Tm.onFst (B.subst (lift σ)) (h.subst (lift (lift σ))) a z) a a' p)
      (wit h Δ (cons (Tm.transport (B.subst (lift σ)) a a (.refl a) z) (cons a σ))
        (cons x₀ (cons xa w)))
      (wit h Δ (cons (Tm.transport (B.subst (lift σ)) a a' p z) (cons a' σ))
        (cons x₁ (cons xa' w))) := by
  have hB := e.under H.tA H.tB
  obtain ⟨Y, hY, E, eY⟩ := exists_endEnv H.okA e ha.has ha.is ha.fits
  have mY : Moves Δ (.var 1) _ _ _ _ (Y.res (Hom.at ha.has hp)) :=
    ⟨_, _, ha.has, hp, Hom.end_ok ha.has, Y, by rwa [form_ren, form_ren, form_subst], E, rfl⟩
  have hv := (jOver_spec ha.has (LiveWorld.wk_ty ha.has hB) (d := z) (by
    change Δ.Has z (Exp.subst _ (inst₂ a (.refl a))); rwa [Exp.wk_inst₂])).1
  obtain ⟨A', T, h', hp', hv', Z, hZ, E₀, E₁⟩ := M'
  obtain rfl := ha.has.unique h'
  obtain rfl := hv.unique hv'
  have hv₂ : (Δ.path ha.has).Has (jOver (B.subst (lift σ)).wk a z)
      (B.subst (cons (.var 1) (thenSub σ (Hom.back ha.has).sub))) := by rwa [subst_endEnv]
  rw [form_ren, form_subst] at hZ
  have eZ : WEnv (B :: A :: Γ) (Δ.path ha.has) _ _ := WEnv.cons eY H.okB (x := Z)
    ⟨hv₂, hZ, H.okB.start ha.has eY hv₂ hZ (by
      rw [Hom.base, endEnv_at, endEnv_wit_at, ← Hom.base, E, E₀]
      change Fits B Δ _ _ ((jOver _ a z).subst (inst₂ a (.refl a))) x₀
      rw [jOver_inst₂]; exact h₀)⟩
  have K := TmOk.moves H.okh H.th ha.has hp eZ
  rw [Hom.base, endEnv₂_at, endEnv₂_at, endEnv₂_wit_at, endEnv₂_wit_at, ← Hom.base, E₀, E₁, E,
    mY.right_unique M, jOver_inst₂, jOver_inst₂] at K
  have e₁ : h.subst (cons (jOver (B.subst (lift σ)).wk a z)
      (cons (.var 1) (thenSub σ (Hom.back ha.has).sub))) =
      Tm.onFst (B.subst (lift σ)) (h.subst (lift (lift σ))) a z := by
    rw [Tm.onFst, subst_thenSub, jOver_wk]
    refine Exp.subst_congr _ ?_
    rintro (_ | _ | i)
    · rfl
    · rfl
    · change (σ i).subst _ = ((σ i).wk.wk).subst _
      rw [wk_subst_cons, wk_subst_cons]; rfl
  have hu := eZ.tm H.th
  rw [subst_wk₂_back ha.has] at hu
  rw [e₁] at K hu
  have := K.map ha.has hu
  rwa [Tm.onFst_inst₂, Tm.onFst_inst₂, at₂_lift, at₂_lift] at this

/-- The term at a point of the pair type. -/
theorem CompData.point (ha : Point A Δ σ w a xa) (hz : Point B Δ (cons a σ) (cons xa w) z xz) :
    Δ.Has (h.subst (cons z (cons a σ))) (X.subst σ) ∧
      Is (form X) (h.subst (cons z (cons a σ)))
        (wit h Δ (cons z (cons a σ)) (cons xz (cons xa w))) := by
  have ea : WEnv (A :: Γ) Δ _ _ := WEnv.cons e H.okA ha
  have ez : WEnv (B :: A :: Γ) Δ _ _ := WEnv.cons ea H.okB hz
  have t := ez.tm H.th
  have i := H.okh.is ez
  rw [wk_subst_cons, wk_subst_cons] at t
  rw [form_ren, form_ren] at i
  exact ⟨t, i⟩

/-- **Both components move**, by the beta steps. -/
theorem CompData.moves_map₂ (ha : Point A Δ σ w a xa) (ha' : Point A Δ σ w a' xa')
    (hz : Point B Δ (cons a σ) (cons xa w) z xz) (hz' : Point B Δ (cons a' σ) (cons xa' w) z' xz')
    (hp : Δ.Has p (.id (A.subst σ) a a')) (M : Moves Δ (.var 1) a a' p xa xa')
    (M₀ : Moves Δ (.var 1) (Tm.transport (B.subst (lift σ)) a a (.refl a) z) z
      (.jBeta (B.subst (lift σ)).wk a z) x₀ xz)
    (M₁ : Moves Δ (jOver (B.subst (lift σ)).wk a z) a a' p x₀ x₁)
    (hq : Δ.Has q (.id ((B.subst (lift σ)).subst (inst a'))
      (Tm.transport (B.subst (lift σ)) a a' p z) z'))
    (M₂ : Moves Δ (.var 1) (Tm.transport (B.subst (lift σ)) a a' p z) z' q x₁ xz') :
    Moves Δ (.var 1) (h.subst (cons z (cons a σ))) (h.subst (cons z' (cons a' σ)))
      (Tm.map₂ (X.subst σ) (B.subst (lift σ)) (h.subst (lift (lift σ))) a a' p z z' q)
      (wit h Δ (cons z (cons a σ)) (cons xz (cons xa w)))
      (wit h Δ (cons z' (cons a' σ)) (cons xz' (cons xa' w))) := by
  have hB := e.under H.tA H.tB
  have ea : WEnv (A :: Γ) Δ _ _ := WEnv.cons e H.okA ha
  have ea' : WEnv (A :: Γ) Δ _ _ := WEnv.cons e H.okA ha'
  have tz := hz.has
  rw [← lift_inst] at tz
  have hj : Δ.Has (.jBeta (B.subst (lift σ)).wk a z) (.id ((B.subst (lift σ)).subst (inst a))
      (Tm.transport (B.subst (lift σ)) a a (.refl a) z) z) := by
    have := LiveWorld.jBeta_ok ha.has (LiveWorld.wk_ty ha.has hB) (d := z)
      (by rwa [Exp.wk_inst₂])
    rwa [Exp.wk_inst₂] at this
  rw [lift_inst] at hj hq
  have h₀ := (M₀.fits_iff' H.okB ea hj).2 hz.fits
  have t₀ := hj.regular.2.id_inv.2.1
  have i₀ := M₀.is_left t₀ (by rw [form_subst]; exact hz.is)
  have h₁ := (M₂.fits_iff' H.okB ea' hq).2 hz'.fits
  have t₁ := hq.regular.2.id_inv.2.1
  have i₁ := M₂.is_left t₁ (by rw [form_subst]; exact hz'.is)
  rw [form_subst] at i₀ i₁
  have m₁ := H.moves_onSnd e ha ⟨t₀, i₀, h₀⟩ hj M₀
  have m₂ := H.moves_onFst e ha tz h₀ hp M M₁
  have m₃ := H.moves_onSnd e ha' ⟨t₁, i₁, h₁⟩ hq M₂
  obtain ⟨u₀, j₀⟩ := H.point e ha ⟨t₀, i₀, h₀⟩
  obtain ⟨u, j⟩ := H.point e ha hz
  have := (m₁.symm u₀).trans u (by rwa [form_subst]) (m₂.trans u₀ (by rwa [form_subst]) m₃)
  rwa [Tm.map₂, at₂_lift, at₂_lift, at₂_lift, at₂_lift]

end Comp

/-! ## The pair of the components -/

/-- The witness of a pair determines those of its components. -/
theorem witPair_inj {x' y' : W Δ} (hB : Derivable R (.ty (A :: Δ.ctx) B)) (ha : Δ.Has a A)
    (hb : Δ.Has b (B.subst (inst a))) (hx : Is (form A) a x) (hx' : Is (form A) a x')
    (hy : Is (form B) b y) (hy' : Is (form B) b y')
    (E : witPair Δ B a b x y = witPair Δ B a b x' y') : x = x' ∧ y = y' := by
  have E₁ := congrArg W.fst E
  have E₂ := congrArg W.snd E
  obtain ⟨y₁, y₂, H₁, H₂, H₃, _⟩ := witSnd_spec hB ha hb hy
  obtain ⟨y₁', y₂', H₁', H₂', H₃', _⟩ := witSnd_spec hB ha hb hy'
  constructor
  · have m := (witFst_spec hB ha hb hx).1
    have m' := (witFst_spec hB ha hb hx').1
    change bwd Δ _ _ _ x = bwd Δ _ _ _ x' at E₁
    rw [E₁] at m
    exact m.right_unique m'
  · change witSnd Δ B a b y = witSnd Δ B a b y' at E₂
    rw [E₂] at H₃
    obtain rfl := H₃.left_unique H₃'
    obtain rfl := H₂.right_unique H₂'
    exact H₁.right_unique H₁'

/-- Environments under a binder. -/
theorem SubstOk.lift {Γ' : Ctx S} (hτ : SubstOk R Γ Γ' τ) (hA : TyOk R Γ' A) :
    SubstOk R (A.subst τ :: Γ) (A :: Γ') (DependentPath.lift τ) := by
  have hw := SubstOk.wk (R := R) (Γ := Γ) (A.subst τ)
  constructor
  · intro Δ σ w e
    have e' : WEnv Γ Δ _ _ := hw.env e
    have pt := e.point .zero
    have eτ : WEnv Γ' Δ _ _ := hτ.env e'
    have : WEnv (A :: Γ') Δ _ _ := WEnv.cons eτ hA (t := σ 0) (x := w 0) ⟨by
        have := pt.has
        rwa [Exp.wk, Exp.subst_ren, subst_thenSub] at this, by
        have := pt.is
        rwa [form_ren, form_subst] at this, by
        have := pt.fits
        rw [Exp.wk, Exp.ren_eq_subst] at this
        exact (fits_subst hτ e').1 ((fits_subst hw e).1 this)⟩
    have e₁ : thenSub (DependentPath.lift τ) σ =
        cons (σ 0) (thenSub τ (thenSub (fun i => .var (i + 1)) σ)) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact Exp.subst_ren _ _ _
    have e₂ : (fun i => wit (DependentPath.lift τ i) Δ σ w) =
        cons (w 0) fun i => wit (τ i) Δ (thenSub (fun i => .var (i + 1)) σ)
          fun i => wit (.var (i + 1)) Δ σ w := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact sem_ren _ _ _ _ _
    rw [e₁, e₂]; exact @this
  · intro Δ σ w e i
    cases i with
    | zero => exact fun _ => rfl
    | succ i =>
      intro Δ' θ
      change wit (τ i).wk _ _ _ = (wit (τ i).wk _ _ _).res θ
      rw [wit, wit, Exp.wk, sem_ren, sem_ren]
      exact hτ.natural (hw.env e) i θ

/-- `B` under one more variable. -/
theorem TyOk.wkUnder (hB : TyOk R (A :: Γ) B) (hA : TyOk R Γ A) (C : Ty S) :
    TyOk R (A.wk :: C :: Γ) B.wkUnder := by
  have := hB.subst ((SubstOk.wk (Γ := Γ) C).lift hA)
  rw [Exp.wkUnder, Exp.wk, Exp.ren_eq_subst, Exp.ren_eq_subst]
  rwa [show (fun i => Exp.var (liftRen Nat.succ i)) = DependentPath.lift (S := S)
    fun i => .var (i + 1) by funext i; cases i <;> rfl]

/-- The pair of the last two variables. -/
theorem CompData.pairVars (hΓ : Derivable R (.ctx Γ)) (hA : TyOk R Γ A) (tA : Derivable R (.ty Γ A))
    (hB : TyOk R (A :: Γ) B) (tB : Derivable R (.ty (A :: Γ) B)) :
    CompData R Γ A B (.sig A B) (.pair B.wkUnder.wkUnder (.var 1) (.var 0)) := by
  have c₁ := hΓ.cons tA
  have c := c₁.cons tB
  have hA₁ := tA.wk_ty c₁
  have hA₂ := hA₁.wk_ty c
  have hB₂ := Derivable.wkUnder c hA₁ (Derivable.wkUnder c₁ tA tB)
  have l₁ : Lookup (B :: A :: Γ) 1 A.wk.wk := .succ .zero
  have l₀ : Lookup (B :: A :: Γ) 0 (B.wkUnder.wkUnder.subst (inst (.var 1))) := by
    rw [← subst_cons_shift₂]
    rw [show B.subst (cons (.var 1) fun i => .var (i + 2)) = B.wk by
      rw [Exp.wk, Exp.ren_eq_subst]
      exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)]
    exact .zero
  exact ⟨hA, tA, hB, tB, TmOk.pair ⟨(hA.wk A).wk B, (hB.wkUnder hA A).wkUnder (hA.wk A) B, hB₂,
    .var l₁, .var c l₁, .var l₀, .var c l₀⟩, .pair hA₂ hB₂ (.var c l₁) (.var c l₀)⟩

theorem wkUnder_cons (B : Ty S) (a : Tm S) (σ : Nat → Tm S) :
    B.wkUnder.subst (lift (cons a σ)) = B.subst (lift σ) := by
  rw [Exp.wkUnder, Exp.subst_ren]
  exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)

/-- The witness of the pair of the last two variables. -/
theorem wit_pairVars (B : Ty S) (a z : Tm S) (σ : Nat → Tm S) (xz xa : W Δ) (w : Nat → W Δ) :
    wit (.pair B.wkUnder.wkUnder (.var 1) (.var 0)) Δ (cons z (cons a σ)) (cons xz (cons xa w)) =
      witPair Δ (B.subst (lift σ)) a z xa xz := by
  change witPair Δ (B.wkUnder.wkUnder.subst (lift (cons z (cons a σ)))) a z xa xz = _
  rw [wkUnder_cons, wkUnder_cons]

theorem subst_pairVars (B : Ty S) (a z : Tm S) (σ : Nat → Tm S) :
    (Exp.pair B.wkUnder.wkUnder (.var 1) (.var 0)).subst (cons z (cons a σ)) =
      .pair (B.subst (lift σ)) a z := by
  change Exp.pair (B.wkUnder.wkUnder.subst (lift (cons z (cons a σ)))) a z = _
  rw [wkUnder_cons, wkUnder_cons]

theorem TmOk.pairEta (hS : S.Triangle) (hA : TyOk R Γ A) (tA : Derivable R (.ty Γ A))
    (hB : TyOk R (A :: Γ) B) (tB : Derivable R (.ty (A :: Γ) B)) (hs : TmOk R Γ s (.sig A B))
    (ts : Derivable R (.tm Γ s (.sig A B))) :
    TmOk R Γ (.pairEta A B s) (.id (.sig A B) (Tm.eta B s) s) := by
  have hΓ := ts.regular.1
  have tf := Derivable.fst tA tB ts
  have tn := Derivable.snd tA tB ts
  have P : PairData R Γ A B (.fst s) (.snd s) := ⟨hA, hB, tB, hs.fst, tf, hs.snd hA tf, tn⟩
  have H := CompData.pairVars hΓ hA tA hB tB
  refine .path (fun _ _ _ => rfl) fun {Δ σ w} e => ?_
  obtain ⟨tB', ha, hb, ia, ib⟩ := P.at e
  have tη : Derivable R (.tm Γ (Tm.eta B s) (.sig A B)) := .pair tA tB tf tn
  have pη := (TmOk.pair P).point tη e
  have ps := hs.point ts e
  have hq : Δ.Has (.pairEta (A.subst σ) (B.subst (lift σ)) (s.subst σ))
      (.id ((Exp.sig A B).subst σ) ((Tm.eta B s).subst σ) (s.subst σ)) := e.tm (.pairEta tA tB ts)
  obtain ⟨y, M, iy⟩ := exists_fwd hq (x := wit (Tm.eta B s) Δ σ w) (by
    rw [form_subst]; exact pη.is)
  rw [form_subst] at iy
  suffices E : y = wit s Δ σ w by rw [← E]; exact M
  have py : Point (.sig A B) Δ σ w (s.subst σ) y :=
    ⟨ps.has, iy, (M.fits_iff' (hA.sig hB) e hq).1 pη.fits⟩
  -- the eta step
  have tA' := e.ty tA
  obtain ⟨Y, hY, E₀, eY⟩ := exists_endEnv (hA.sig hB) e pη.has pη.is pη.fits
  have mY : Moves Δ (.var 1) _ _ _ _ (Y.res (Hom.at pη.has hq)) :=
    ⟨_, _, pη.has, hq, Hom.end_ok pη.has, Y, by rwa [form_ren, form_ren, form_subst], E₀, rfl⟩
  have cs := hΓ.cons (.sig tA tB)
  have hv : TmOk R (.sig A B :: Γ) (.var 0) (.sig A.wk B.wkUnder) :=
    .var (A := .wk (.sig A B)) .zero
  have tv : Derivable R (.tm (.sig A B :: Γ) (.var 0) (.sig A.wk B.wkUnder)) :=
    .var (A := .wk (.sig A B)) cs .zero
  have tA₁ := tA.wk_ty cs
  have tB₁ := Derivable.wkUnder cs tA tB
  have tf₁ := Derivable.fst tA₁ tB₁ tv
  have tn₁ := Derivable.snd tA₁ tB₁ tv
  have K := TmOk.moves (.pair ⟨hA.wk _, hB.wkUnder hA _, tB₁, hv.fst, tf₁,
    hv.snd (hA.wk _) tf₁, tn₁⟩) (.pair tA₁ tB₁ tf₁ tn₁) pη.has hq eY
  rw [Hom.base, endEnv_at, endEnv_at, endEnv_wit_at, endEnv_wit_at, ← Hom.base, E₀,
    mY.right_unique M] at K
  have hu := eY.tm (.pair tA₁ tB₁ tf₁ tn₁)
  rw [show Exp.sig A.wk B.wkUnder = (Exp.sig A B).wk from rfl, wk_subst_cons,
    subst_back_env] at hu
  have e₁ : (Exp.pair B.wkUnder (.fst (.var 0)) (.snd (.var 0))).subst
      (cons (.var 1) (thenSub σ (Hom.back pη.has).sub)) =
      Tm.onPair ((Exp.pair B.wkUnder.wkUnder (.var 1) (.var 0)).subst (lift (lift σ))) := by
    rw [Tm.onPair, subst_thenSub, show thenSub (lift (lift σ)) (cons (.snd (.var 1))
      (cons (.fst (.var 1)) fun i => .var (i + 2))) = cons (.snd (.var 1)) (cons (.fst (.var 1))
      (thenSub σ (Hom.back pη.has).sub)) by
        funext i
        rcases i with _ | _ | i
        · rfl
        · rfl
        · change ((σ i).wk.wk).subst _ = _
          rw [wk_subst_cons, wk_subst_cons]; rfl, subst_pairVars]
    change Exp.pair (B.wkUnder.subst (lift _)) _ _ = _
    rw [wkUnder_cons]; rfl
  have e₂ : ∀ t (x : W Δ), wit (.pair B.wkUnder (.fst (.var 0)) (.snd (.var 0))) Δ (cons t σ)
      (cons x w) = witPair Δ (B.subst (lift σ)) (.fst t) (.snd t) x.fst x.snd := fun t x => by
    change witPair Δ (B.wkUnder.subst (lift (cons t σ))) _ _ _ _ = _
    rw [wkUnder_cons]; rfl
  rw [e₁] at K hu
  rw [e₂, e₂] at K
  have K₁ := K.map pη.has hu
  -- the beta steps
  obtain ⟨y₁, y₂, H₁, H₂, H₃, _⟩ := witSnd_spec tB' ha hb ib
  have m := (witFst_spec tB' ha hb ia).1
  have K₂ := H.moves_map₂ e (pη.pair_fst tA tB e) (ps.pair_fst tA tB e) (pη.pair_snd tA tB e)
    (ps.pair_snd tA tB e) (fstBeta_ok tB' ha hb) m H₃ H₂ (sndBeta_ok tB' ha hb) H₁
  rw [wit_pairVars, wit_pairVars] at K₂
  -- the triangle rule
  have hh := H.th.subStable _ _ (((Δ.ok.cons tA').cons tB')) ((e.sub.lift (Δ.ok.cons tA')).lift
    ((Δ.ok.cons tA').cons tB'))
  change Derivable R (.tm _ _ ((Exp.sig A B).wk.wk.subst (lift (lift σ)))) at hh
  rw [wk_subst_lift, wk_subst_lift] at hh
  have T := Connected.triangle Δ.ok tA' tB' hh (e.ty (.sig tA tB)) hS ps.has
  rw [Tm.onPair_inst₂, Tm.onPair_inst₂] at K₁
  have K₃ := K₁.congr T (by
    have := (H.point e (pη.pair_fst tA tB e) (pη.pair_snd tA tB e)).2
    rwa [at₂_lift, form_subst, ← wit_pairVars B])
  rw [at₂_lift, at₂_lift] at K₃
  have E := K₃.right_unique K₂
  obtain ⟨E₁, E₂⟩ := witPair_inj tB' ha hb (by rw [form_subst]; exact iy.fst) ia
    (by rw [form_subst]; exact iy.snd) ib E
  rw [iy.eta, ps.is.eta, E₁, E₂]; rfl

end ComputationalPaths.DependentPath
