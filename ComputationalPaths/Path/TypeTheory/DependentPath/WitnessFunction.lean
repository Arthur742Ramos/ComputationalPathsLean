/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessTriangle

/-!
# The function rules respect witnesses
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' Δ'' : World S R} {Γ : Ctx S} {A B C X T : Ty S} {a a' b c d f f' h p q s t : Tm S}
variable {σ τ : Nat → Tm S} {w : Nat → W Δ} {x x' y y' z z' : W Δ}

/-- The premises of an abstraction. -/
structure LamData (R : Relations G) (Γ : Ctx S) (A B : Ty S) (b : Tm S) : Prop where
  /-- The calculus has functions. -/
  hF : S.Functions
  /-- The type of the argument. -/
  okA : TyOk R Γ A
  /-- It is typed. -/
  tA : Derivable R (.ty Γ A)
  /-- The type of the value. -/
  okB : TyOk R (A :: Γ) B
  /-- It is typed. -/
  tB : Derivable R (.ty (A :: Γ) B)
  /-- The value. -/
  okb : TmOk R (A :: Γ) b B
  /-- It is typed. -/
  tb : Derivable R (.tm (A :: Γ) b B)

/-- The step from the value of an abstraction. -/
theorem LamData.spec (H : LamData R Γ A B b) (e : Env Γ Δ σ w) (hc : Point A Δ σ w c x) :
    ∃ y, Moves Δ (.var 1) (.app ((Exp.lam A B b).subst σ) c) (b.subst (cons c σ))
      (.lamBeta (b.subst (lift σ)) c) y (wit b Δ (cons c σ) (cons x w)) ∧
      Point B Δ (cons c σ) (cons x w) (.app ((Exp.lam A B b).subst σ) c) y := by
  have tA := e.ty H.tA
  have hβ : Δ.Has (.lamBeta (b.subst (lift σ)) c) _ := .lamBeta H.hF tA (e.under H.tA H.tB)
    (H.tb.subStable _ _ (Δ.ok.cons tA) (e.sub.lift (Δ.ok.cons tA))) hc.has
  rw [lift_inst, lift_inst] at hβ
  have ec : Env (A :: Γ) Δ _ _ := Env.cons e H.okA hc
  obtain ⟨y, M, i⟩ := exists_bwd hβ (y := wit b Δ (cons c σ) (cons x w)) (by
    rw [form_subst]; exact H.okb.is ec)
  rw [form_subst] at i
  exact ⟨y, M, hβ.regular.2.id_inv.2.1, i, (M.fits_iff' H.okB ec hβ).2 (H.okb.fits ec)⟩

theorem W.fn_rel {s t : Form} {P : ∀ Δ' : World S R, Hom Δ' Δ → Tm S → W Δ' → W Δ' → Prop}
    {ρ : Hom Δ' Δ} {x y : W Δ'} :
    (W.fn s t P).Rel ρ a x y ↔ x.1 = s ∧ y.1 = t ∧ P Δ' ρ a x y := by
  constructor
  · rintro ⟨s', t', φ, u, v, e, rfl, rfl, h⟩
    obtain ⟨e₁, e⟩ := Sigma.mk.inj e
    obtain ⟨rfl, rfl⟩ := Form.fn.inj e₁
    obtain rfl := eq_of_heq e
    exact ⟨rfl, rfl, h⟩
  · rintro ⟨rfl, rfl, h⟩
    exact ⟨_, _, _, _, _, rfl, rfl, rfl, h⟩

theorem Is.form_eq {s : Form} {u : Tm S} (h : Is s u x) : x.1 = s := by
  obtain ⟨_, rfl, _⟩ := h; rfl

/-- The values of an abstraction. -/
theorem LamData.rel (H : LamData R Γ A B b) (e : Env Γ Δ σ w) {ρ : Hom Δ' Δ} {x y : W Δ'} :
    (wit (.lam A B b) Δ σ w).Rel ρ c x y ↔ Point A Δ' (thenSub σ ρ.sub) (resAll w ρ) c x ∧
      Moves Δ' (.var 1) (.app ((Exp.lam A B b).subst (thenSub σ ρ.sub)) c)
        (b.subst (cons c (thenSub σ ρ.sub))) (.lamBeta (b.subst (lift (thenSub σ ρ.sub))) c) y
        (wit b Δ' (cons c (thenSub σ ρ.sub)) (cons x (resAll w ρ))) := by
  constructor
  · intro h
    obtain ⟨_, _, h₁, h₂, h₃, M⟩ := W.fn_rel.1 h
    exact ⟨⟨h₁, h₂, h₃⟩, M⟩
  · rintro ⟨P, M⟩
    obtain ⟨y', M', p⟩ := H.spec (e.res ρ) P
    obtain rfl := M.left_unique M'
    exact W.fn_rel.2 ⟨P.is.form_eq, p.is.form_eq, P.has, P.is, P.fits, M⟩

theorem LamData.rel_res (H : LamData R Γ A B b) (e : Env Γ Δ σ w) {ρ : Hom Δ' Δ} {x y : W Δ'}
    (h : (wit (.lam A B b) Δ σ w).Rel ρ c x y) (θ : Hom Δ'' Δ') :
    (wit (.lam A B b) Δ σ w).Rel (ρ.comp θ) (c.subst θ.sub) (x.res θ) (y.res θ) := by
  obtain ⟨P, M⟩ := (H.rel e).1 h
  refine (H.rel e).2 ⟨?_, ?_⟩
  · have := H.okA.point_res (e.res ρ) P θ
    rwa [thenSub_comp, resAll_comp] at this
  · have := M.res θ
    have ec : Env (A :: Γ) Δ' _ _ := Env.cons (e.res ρ) H.okA P
    rw [← H.okb.natural ec θ, thenSub_cons, resAll_cons, thenSub_comp, resAll_comp] at this
    change Moves _ _ (.app (((Exp.lam A B b).subst _).subst _) _) _ (.lamBeta _ _) _ _ at this
    rw [subst_thenSub, subst_thenSub, subst_thenSub, thenSub_cons, thenSub_comp,
      show thenSub (lift (thenSub σ ρ.sub)) (lift θ.sub) = lift (thenSub σ (ρ.comp θ).sub) by
        rw [← thenSub_comp]; exact Exp.lift_subst _ _] at this
    exact this

theorem TmOk.lam (H : LamData R Γ A B b) : TmOk R Γ (.lam A B b) (.pi A B) := by
  constructor
  · intro Δ σ w e
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · intro Δ' ρ a x y h
      have h : (wit (.lam A B b) Δ σ w).Rel ρ a ⟨_, x⟩ ⟨_, y⟩ := ⟨_, _, _, _, _, rfl, rfl, rfl, h⟩
      constructor
      · obtain ⟨P, M⟩ := (H.rel e).1 h
        obtain ⟨y', M', p⟩ := H.spec (e.res ρ) P
        obtain rfl := M.left_unique M'
        rw [← subst_thenSub] at p
        obtain ⟨_, ex, gx⟩ := P.is
        obtain ⟨_, ey, gy⟩ := p.is
        obtain rfl := eq_of_heq (Sigma.mk.inj ex).2
        obtain rfl := eq_of_heq (Sigma.mk.inj ey).2
        exact ⟨⟨_, p.has⟩, gx, gy⟩
      · intro Δ'' θ
        obtain ⟨P, M⟩ := (H.rel e).1 (H.rel_res e h θ)
        exact ⟨P.has, P.is, P.fits, M⟩
    · intro Δ' ρ a x y y' h h'
      have := h.2.2.2.left_unique h'.2.2.2
      exact eq_of_heq (Sigma.mk.inj this).2
    · intro Δ' A₀ c h' ρ a x y hT hx h
      obtain ⟨T, hT⟩ := hT
      have hl : Δ.Has ((Exp.lam A B b).subst σ) ((Exp.pi A B).subst σ) :=
        e.tm (.lam H.hF H.tA H.tB H.tb)
      have ha := Has.arg_ok (hl.sub ρ) hT
      rw [subst_thenSub] at ha
      have h : (wit (.lam A B b) Δ σ w).Rel (ρ.comp (Hom.base h')) _ (W.res (Hom.base h') ⟨_, x⟩)
        ⟨_, y⟩ := ⟨_, _, _, _, _, rfl, rfl, rfl, h⟩
      have P₀ := ((H.rel e).1 h).1.fits
      rw [← thenSub_comp, ← resAll_comp] at P₀
      have P : Point A (Δ'.path h') (thenSub σ ρ.sub) (resAll w ρ) a ⟨_, x⟩ :=
        ⟨ha, ⟨_, rfl, hx⟩, H.okA.start h' (e.res ρ) ha ⟨_, rfl, hx⟩ P₀⟩
      obtain ⟨y', M, p⟩ := H.spec (e.res ρ) P
      obtain ⟨y', rfl, _⟩ := p.is
      exact ⟨y', P.has, P.is, P.fits, M⟩
  · intro Δ σ w e
    refine ⟨fun Δ' ρ c x hc hx hf => ?_, fun Δ' ρ c x y h => ((H.rel e).1 h).1.fits⟩
    obtain ⟨y, M, p⟩ := H.spec (e.res ρ) ⟨hc, hx, hf⟩
    rw [subst_thenSub]
    exact ⟨y, (H.rel e).2 ⟨⟨hc, hx, hf⟩, M⟩, p.fits⟩
  · intro Δ σ w e Δ' θ
    simp only [wit, sem, thenSub_comp, resAll_comp]; rfl

/-! ## Application -/

/-- The value of a function at the right witness of an argument. -/
theorem Point.app {ρ : Hom Δ' Δ} {x : W Δ'} (P : Point (.pi A B) Δ σ w f z)
    (Q : Point A Δ' (thenSub σ ρ.sub) (resAll w ρ) c x) : ∃ y, z.Rel ρ c x y ∧
      Point B Δ' (cons c (thenSub σ ρ.sub)) (cons x (resAll w ρ)) (.app (f.subst ρ.sub) c) y := by
  obtain ⟨y, h, h'⟩ := P.fits.1 Δ' ρ c x Q.has Q.is Q.fits
  refine ⟨y, h, ?_, (P.is.rel h).1.2.2, h'⟩
  have := Has.ap (P.has.sub ρ) (c := c) (by rw [subst_thenSub]; exact Q.has)
  rwa [lift_inst, lift_cons] at this

/-- The value of a function in the world itself. -/
theorem Point.app' (P : Point (.pi A B) Δ σ w f z) (Q : Point A Δ σ w c x) :
    ∃ y, z.Rel (.id Δ) c x y ∧ Point B Δ (cons c σ) (cons x w) (.app f c) y := by
  have := P.app (ρ := .id Δ) (c := c) (x := x) (by rwa [thenSub_id, resAll_id])
  rwa [thenSub_id, resAll_id, show f.subst (Hom.id Δ).sub = f from Exp.subst_var _] at this

theorem Is.ap_eq {s t : Form} (h : Is (.fn s t) f z) (H : z.Rel (.id Δ) c x y) :
    z.ap c x = y := by
  have H' : ∃ y, z.Rel (.id Δ) c x y := ⟨y, H⟩
  rw [W.ap, dif_pos H']; exact h.rel_unique H'.choose_spec H

theorem Is.ap_res {s t : Form} (h : Is (.fn s t) f z) (H : z.Rel (.id Δ) c x y) (θ : Hom Δ' Δ) :
    (z.res θ).ap (c.subst θ.sub) (x.res θ) = y.res θ :=
  (h.res θ).ap_eq (W.rel_res.2 (by rw [Hom.comp_id]; exact (h.rel H).2 θ))

theorem TmOk.app (hA : TyOk R Γ A) (hf : TmOk R Γ f (.pi A B)) (tf : Derivable R (.tm Γ f (.pi A B)))
    (ha : TmOk R Γ a A) (ta : Derivable R (.tm Γ a A)) :
    TmOk R Γ (.app f a) (B.subst (inst a)) := by
  constructor
  · intro Δ σ w e
    obtain ⟨y, h, p⟩ := (hf.point tf e).app' (ha.point ta e)
    change Is _ _ (W.ap _ _ _)
    rw [(hf.is e).ap_eq h, form_subst]; exact p.is
  · intro Δ σ w e
    obtain ⟨y, h, p⟩ := (hf.point tf e).app' (ha.point ta e)
    refine (fits_subst (.inst hA ha ta) e).2 ?_
    rw [thenSub_inst, wit_inst]
    change Fits _ _ _ _ _ (W.ap _ _ _)
    rw [(hf.is e).ap_eq h]; exact p.fits
  · intro Δ σ w e Δ' θ
    obtain ⟨y, h, p⟩ := (hf.point tf e).app' (ha.point ta e)
    change W.ap (wit f _ _ _) (a.subst (thenSub σ θ.sub)) (wit a _ _ _) = (W.ap _ _ _).res θ
    rw [hf.natural e, ha.natural e, ← subst_thenSub]
    refine ((hf.is e).ap_res h θ).trans (congrArg _ ((hf.is e).ap_eq h).symm)

theorem TmOk.lamBeta (H : LamData R Γ A B b) (ha : TmOk R Γ a A) (ta : Derivable R (.tm Γ a A)) :
    TmOk R Γ (.lamBeta b a) (.id (B.subst (inst a)) (.app (.lam A B b) a) (b.subst (inst a))) := by
  refine .path (fun _ _ _ => rfl) fun {Δ σ w} e => ?_
  have pa := ha.point ta e
  obtain ⟨y, M, p⟩ := H.spec e pa
  have h : (wit (.lam A B b) Δ σ w).Rel (.id Δ) (a.subst σ) (wit a Δ σ w) y :=
    (H.rel e).2 (by rw [thenSub_id, resAll_id]; exact ⟨pa, M⟩)
  have E : wit (.app (.lam A B b) a) Δ σ w = y := ((TmOk.lam H).is e).ap_eq h
  rw [E, wit_subst b ((SubstOk.inst H.okA ha ta).natural e), wit_inst, subst_thenSub, thenSub_inst]
  exact M

end ComputationalPaths.DependentPath
