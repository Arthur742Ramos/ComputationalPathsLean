/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessTriangle
import ComputationalPaths.Path.TypeTheory.DependentPath.ValueRuleEnough

/-!
# The rules for functions respect witnesses

* `LamData.rel`: the values of an abstraction, which `lamBeta` moves to those of its body.
* `TmOk.lam`, `TmOk.app`, `TmOk.lamBeta`: abstraction, application and the beta step.
* `Moves.valueAt`: a path between functions moves the value of the one at `c` to the value of
  the other, along the value of the path at `c`.
* `TmOk.fnExt`: **with the value rule extensionality respects witnesses.**  The rule connects
  the value of `fnExt h` at `c` with `h c`, and `h c` moves the values as expected.  So the
  two functions have the same values, and a function is determined by its values.
* `TmOk.of_none`: paths in a type without data, for the rules that give paths between paths.

The value rule is needed: without it there is a closed loop that no base path accounts for
(`extLoop_not_connected`).
-/

namespace ComputationalPaths.DependentPath

attribute [local irreducible] World.path

open TypedPath Judgement LiveWorld
open World hiding Hom
open DependentPath (cons inst inst₂)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {Δ Δ' Δ'' : LiveWorld S R} {Γ : Ctx S} {A B C X T : Ty S}
  {a a' b c d f f' h p q s t : Tm S}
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
theorem LamData.spec (H : LamData R Γ A B b) (e : WEnv Γ Δ σ w) (hc : Point A Δ σ w c x) :
    ∃ y, Moves Δ (.var 1) (.app ((Exp.lam A B b).subst σ) c) (b.subst (cons c σ))
      (.lamBeta (b.subst (lift σ)) c) y (wit b Δ (cons c σ) (cons x w)) ∧
      Point B Δ (cons c σ) (cons x w) (.app ((Exp.lam A B b).subst σ) c) y := by
  have tA := e.ty H.tA
  have hβ : Δ.Has (.lamBeta (b.subst (lift σ)) c) _ := .lamBeta H.hF tA (e.under H.tA H.tB)
    (H.tb.subStable _ _ (Δ.ok.cons tA) (e.sub.lift (Δ.ok.cons tA))) hc.has
  rw [lift_inst, lift_inst] at hβ
  have ec : WEnv (A :: Γ) Δ _ _ := WEnv.cons e H.okA hc
  obtain ⟨y, M, i⟩ := exists_bwd hβ (y := wit b Δ (cons c σ) (cons x w)) (by
    rw [form_subst]; exact H.okb.is ec)
  rw [form_subst] at i
  exact ⟨y, M, hβ.regular.2.id_inv.2.1, i, (M.fits_iff' H.okB ec hβ).2 (H.okb.fits ec)⟩

theorem W.fn_rel {s t : Form} {P : ∀ Δ' : LiveWorld S R, Hom Δ' Δ → Tm S → W Δ' → W Δ' → Prop}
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
theorem LamData.rel (H : LamData R Γ A B b) (e : WEnv Γ Δ σ w) {ρ : Hom Δ' Δ} {x y : W Δ'} :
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

theorem LamData.rel_res (H : LamData R Γ A B b) (e : WEnv Γ Δ σ w) {ρ : Hom Δ' Δ} {x y : W Δ'}
    (h : (wit (.lam A B b) Δ σ w).Rel ρ c x y) (θ : Hom Δ'' Δ') :
    (wit (.lam A B b) Δ σ w).Rel (ρ.comp θ) (c.subst θ.sub) (x.res θ) (y.res θ) := by
  obtain ⟨P, M⟩ := (H.rel e).1 h
  refine (H.rel e).2 ⟨?_, ?_⟩
  · have := H.okA.point_res (e.res ρ) P θ
    rwa [thenSub_comp, resAll_comp] at this
  · have := M.res θ
    have ec : WEnv (A :: Γ) Δ' _ _ := WEnv.cons (e.res ρ) H.okA P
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
    ∃ y, z.Rel (.id Δ.toWorld) c x y ∧ Point B Δ (cons c σ) (cons x w) (.app f c) y := by
  have := P.app (ρ := .id Δ.toWorld) (c := c) (x := x) (by rwa [thenSub_id, resAll_id])
  rwa [thenSub_id, resAll_id, show f.subst (Hom.id Δ.toWorld).sub = f from Exp.subst_var _] at this

theorem Is.ap_eq {s t : Form} (h : Is (.fn s t) f z) (H : z.Rel (.id Δ.toWorld) c x y) :
    z.ap c x = y := by
  have H' : ∃ y, z.Rel (.id Δ.toWorld) c x y := ⟨y, H⟩
  rw [W.ap, dif_pos H']; exact h.rel_unique H'.choose_spec H

theorem Is.ap_res {s t : Form} (h : Is (.fn s t) f z) (H : z.Rel (.id Δ.toWorld) c x y)
    (θ : Hom Δ' Δ) :
    (z.res θ).ap (c.subst θ.sub) (x.res θ) = y.res θ :=
  (h.res θ).ap_eq (W.rel_res.2 (by rw [Hom.comp_id]; exact (h.rel H).2 θ))

theorem TmOk.app (hA : TyOk R Γ A) (hf : TmOk R Γ f (.pi A B))
    (tf : Derivable R (.tm Γ f (.pi A B))) (ha : TmOk R Γ a A) (ta : Derivable R (.tm Γ a A)) :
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
  have h : (wit (.lam A B b) Δ σ w).Rel (.id Δ.toWorld) (a.subst σ) (wit a Δ σ w) y :=
    (H.rel e).2 (by rw [thenSub_id, resAll_id]; exact ⟨pa, M⟩)
  have E : wit (.app (.lam A B b) a) Δ σ w = y := ((TmOk.lam H).is e).ap_eq h
  rw [E, wit_subst b ((SubstOk.inst H.okA ha ta).natural e), wit_inst, subst_thenSub, thenSub_inst]
  exact M

/-! ## Function extensionality -/

/-- The right witness of a point extends along a path from it. -/
theorem Point.extend (hA : TyOk R Γ A) (e : WEnv Γ Δ σ w) (P : Point A Δ σ w s x) :
    ∃ X, Point A (Δ.path P.has) (thenSub σ (Hom.back P.has).sub) (resAll w (Hom.back P.has))
      (.var 1) X ∧ X.res (Hom.base P.has) = x := by
  obtain ⟨X, hX, E⟩ := Is.base_surj P.has (Hom.end_ok P.has) (x := x) (by
    rw [form_ren, form_ren, form_subst]; exact P.is)
  rw [form_ren, form_ren, form_subst] at hX
  have hv : (Δ.path P.has).Has (.var 1) (A.subst (thenSub σ (Hom.back P.has).sub)) := by
    rw [subst_back_env]; exact Hom.end_ok P.has
  refine ⟨X, ⟨hv, hX, hA.start P.has (e.res (Hom.back P.has)) hv hX ?_⟩, E⟩
  rw [thenSub_comp, resAll_comp, E, Hom.base, Hom.back_at, thenSub_id, resAll_id]
  exact P.fits

/-- The premises of extensionality. -/
structure ExtData (R : Relations G) (Γ : Ctx S) (A B : Ty S) (f f' h : Tm S) : Prop where
  /-- The calculus has functions. -/
  hF : S.Functions
  /-- The values of extensionality paths compute. -/
  hE : S.ExtBeta ∨ S.ExtRefl
  /-- The type of the argument. -/
  okA : TyOk R Γ A
  /-- It is typed. -/
  tA : Derivable R (.ty Γ A)
  /-- The type of the value. -/
  okB : TyOk R (A :: Γ) B
  /-- It is typed. -/
  tB : Derivable R (.ty (A :: Γ) B)
  /-- The first function. -/
  okf : TmOk R Γ f (.pi A B)
  /-- It is typed. -/
  tf : Derivable R (.tm Γ f (.pi A B))
  /-- The second function. -/
  okf' : TmOk R Γ f' (.pi A B)
  /-- It is typed. -/
  tf' : Derivable R (.tm Γ f' (.pi A B))
  /-- The paths between the values. -/
  okh : TmOk R Γ h (.pi A (.id B (.app f.wk (.var 0)) (.app f'.wk (.var 0))))
  /-- They are typed. -/
  th : Derivable R (.tm Γ h (.pi A (.id B (.app f.wk (.var 0)) (.app f'.wk (.var 0)))))

/-- **A path between functions moves values to values**, along the value of the path. -/
theorem Moves.valueAt (hA : TyOk R Γ A) (hB : TyOk R (A :: Γ) B)
    (e : WEnv Γ Δ σ w)
    (P : Point (.pi A B) Δ σ w f z) (hp : Δ.Has p (.id ((Exp.pi A B).subst σ) f f'))
    (M : Moves Δ (.var 1) f f' p z z') (Q : Point A Δ σ w c x) (h : z.Rel (.id Δ.toWorld) c x y)
    (h' : z'.Rel (.id Δ.toWorld) c x y') (P' : Point (.pi A B) Δ σ w f' z') :
    Moves Δ (.var 1) (.app f c) (.app f' c) (Tm.valueAt (B.subst (lift σ)) f f' p c) y y' := by
  obtain ⟨X, PX, E⟩ := P.extend (hA.pi hB) e
  have mX : Moves Δ (.var 1) f f' p z (X.res (Hom.at P.has hp)) :=
    ⟨_, _, P.has, hp, Hom.end_ok P.has, X, by rw [form_ren, form_ren, form_subst]; exact PX.is,
      E, rfl⟩
  obtain rfl := mX.right_unique M
  have Qb := hA.point_res e Q (Hom.back P.has)
  obtain ⟨Y, hY, PY⟩ := PX.app' Qb
  have hv := PY.has
  rw [show c.subst (Hom.back P.has).sub = c.wk.wk from Hom.subst_back _ _] at hv
  have eB : B.subst (cons c.wk.wk (thenSub σ (Hom.back P.has).sub)) =
      ((B.subst (lift σ)).subst (inst c)).wk.wk := by
    rw [lift_inst, ← Hom.subst_back (B.subst _) P.has, subst_thenSub, thenSub_cons, Hom.subst_back]
  rw [eB] at hv
  have K : Moves Δ (.app (.var 1) c.wk.wk) f f' p y y' := by
    refine ⟨_, _, P.has, hp, hv, Y, ?_, ?_, ?_⟩
    · have := PY.is
      rw [show c.subst (Hom.back P.has).sub = c.wk.wk from Hom.subst_back _ _] at this
      rwa [form_ren, form_ren, form_subst, form_subst]
    · have := (PX.is.rel hY).2 (Hom.base P.has)
      rw [W.res_back_base, show (Hom.id _).comp (Hom.base P.has) =
          (Hom.base P.has).comp (.id Δ.toWorld)
        from (Hom.comp_id _).symm, Hom.subst_back, Hom.wk_base, ← W.rel_res, E] at this
      exact P.is.rel_unique this h
    · have := (PX.is.rel hY).2 (Hom.at P.has hp)
      rw [W.res_back_at, show (Hom.id _).comp (Hom.at P.has hp) =
          (Hom.at P.has hp).comp (.id Δ.toWorld)
        from (Hom.comp_id _).symm, Hom.subst_back, Hom.wk_at, ← W.rel_res] at this
      exact P'.is.rel_unique this h'
  have := K.map P.has hv
  simp only [Exp.subst, Exp.wk_wk_inst₂] at this
  exact this

/-- **Extensionality moves the values of the first function to those of the second**, since its
value at `c` is connected to `h c`. -/
theorem ExtData.value (H : ExtData R Γ A B f f' h) (e : WEnv Γ Δ σ w)
    (M : Moves Δ (.var 1) (f.subst σ) (f'.subst σ) ((Exp.fnExt A B f f' h).subst σ)
      (wit f Δ σ w) z') (P' : Point (.pi A B) Δ σ w (f'.subst σ) z') (Q : Point A Δ σ w c x)
    (r : z'.Rel (.id Δ.toWorld) c x y)
    (r' : (wit f' Δ σ w).Rel (.id Δ.toWorld) c x y') : y = y' := by
  have pf := H.okf.point H.tf e
  have pf' := H.okf'.point H.tf' e
  obtain ⟨y₀, h₀, p₀⟩ := pf.app' Q
  have hq : Δ.Has _ _ := e.tm (.fnExt H.hF H.tA H.tB H.tf H.tf' H.th)
  have K := Moves.valueAt H.okA H.okB e pf hq M Q h₀ r P'
  have t₀ := p₀.has
  rw [← lift_inst] at t₀
  obtain ⟨v, _, pv⟩ := (H.okh.point H.th e).app' Q
  -- the value of the path is `h c`
  have tv := pv.has
  have fv : Moves Δ _ _ _ _ _ _ := pv.fits
  have ea : ∀ g : Tm S, (Exp.app g.wk (.var 0)).subst (cons c σ) = .app (g.subst σ) c := fun g => by
    change Exp.app (g.wk.subst _) _ = _; rw [wk_subst_cons]; rfl
  have ew : ∀ g : Tm S, wit (.app g.wk (.var 0)) Δ (cons c σ) (cons x w) =
      (wit g Δ σ w).ap c x := fun g => by
    change W.ap (wit g.wk _ _ _) _ _ = _
    rw [show wit g.wk Δ (cons c σ) (cons x w) = wit g Δ σ w from sem_wk _ _ _ _ _]; rfl
  change Δ.Has _ (.id (B.subst (cons c σ)) ((Exp.app f.wk (.var 0)).subst (cons c σ))
    ((Exp.app f'.wk (.var 0)).subst (cons c σ))) at tv
  change Moves Δ (.var 1) ((Exp.app f.wk (.var 0)).subst (cons c σ))
    ((Exp.app f'.wk (.var 0)).subst (cons c σ)) (.app (h.subst σ) c)
    (wit (.app f.wk (.var 0)) Δ (cons c σ) (cons x w))
    (wit (.app f'.wk (.var 0)) Δ (cons c σ) (cons x w)) at fv
  rw [ea, ea, ← lift_inst] at tv
  rw [ea, ea, ew, ew, pf.is.ap_eq h₀, pf'.is.ap_eq r'] at fv
  have tK : Δ.Has (Tm.valueAt (B.subst (lift σ)) (f.subst σ) (f'.subst σ)
      ((Exp.fnExt A B f f' h).subst σ) c) (.id ((B.subst (lift σ)).subst (inst c))
        (.app (f.subst σ) c) (.app (f'.subst σ) c)) := by
    obtain ⟨A₁, _, h₁, h₂, _⟩ := K
    obtain rfl := t₀.unique h₁; exact h₂
  have th := e.tm H.th
  have eh : (Exp.pi A (.id B (.app f.wk (.var 0)) (.app f'.wk (.var 0)))).subst σ =
      .pi (A.subst σ) (.id (B.subst (lift σ)) (.app (f.subst σ).wk (.var 0))
        (.app (f'.subst σ).wk (.var 0))) := by
    simp only [Exp.subst, wk_subst_lift]; rfl
  rw [eh] at th
  have C := World.Has.fnExt_app (Δ := Δ.toWorld) H.hE (e.tm H.tf) (e.tm H.tf') th Q.has
  exact (K.congr C (by rw [form_subst, form_subst]; exact p₀.is)).right_unique fv

theorem TmOk.fnExt (H : ExtData R Γ A B f f' h) :
    TmOk R Γ (.fnExt A B f f' h) (.id (.pi A B) f f') := by
  refine .path (fun _ _ _ => rfl) fun {Δ σ w} e => ?_
  have pf := H.okf.point H.tf e
  have pf' := H.okf'.point H.tf' e
  have hpi := H.okA.pi H.okB
  have hq : Δ.Has ((Exp.fnExt A B f f' h).subst σ) (.id ((Exp.pi A B).subst σ) (f.subst σ)
    (f'.subst σ)) := e.tm (.fnExt H.hF H.tA H.tB H.tf H.tf' H.th)
  obtain ⟨z', M, iz⟩ := exists_fwd hq (x := wit f Δ σ w) (by rw [form_subst]; exact pf.is)
  rw [form_subst] at iz
  have P' : Point (.pi A B) Δ σ w (f'.subst σ) z' :=
    ⟨pf'.has, iz, (M.fits_iff' hpi e hq).1 pf.fits⟩
  suffices E : z' = wit f' Δ σ w by rw [← E]; exact M
  have key : ∀ {Δ'} {ρ : Hom Δ' Δ} {c : Tm S} {x y y' : W Δ'},
      Point A Δ' (thenSub σ ρ.sub) (resAll w ρ) c x → z'.Rel ρ c x y →
        (wit f' Δ σ w).Rel ρ c x y' → y = y' := by
    intro Δ' ρ c x y y' Q r r'
    have M' := M.res ρ
    rw [← H.okf.natural e, subst_thenSub, subst_thenSub, subst_thenSub] at M'
    have P'' := hpi.point_res e P' ρ
    rw [subst_thenSub] at P''
    refine H.value (e.res ρ) M' P'' Q (W.rel_res.2 (by rwa [Hom.comp_id])) ?_
    rw [H.okf'.natural e]
    exact W.rel_res.2 (by rwa [Hom.comp_id])
  refine iz.fn_ext pf'.is fun Δ' ρ c x y => ⟨fun r => ?_, fun r => ?_⟩
  · have Q : Point A Δ' (thenSub σ ρ.sub) (resAll w ρ) c x := by
      obtain ⟨⟨⟨T, hT⟩, hx, _⟩, _⟩ := iz.rel r
      refine ⟨?_, hx, P'.fits.2 _ _ _ _ _ r⟩
      rw [← subst_thenSub]; exact Has.arg_ok (P'.has.sub ρ) hT
    obtain ⟨y', r', _⟩ := pf'.app Q
    rwa [key Q r r']
  · have Q : Point A Δ' (thenSub σ ρ.sub) (resAll w ρ) c x := by
      obtain ⟨⟨⟨T, hT⟩, hx, _⟩, _⟩ := pf'.is.rel r
      refine ⟨?_, hx, pf'.fits.2 _ _ _ _ _ r⟩
      rw [← subst_thenSub]; exact Has.arg_ok (pf'.has.sub ρ) hT
    obtain ⟨y', r', _⟩ := P'.app Q
    rwa [← key Q r' r]

/-! ## Constant paths in types without data -/

/-- Paths in a type whose points have only the trivial witness. -/
theorem TmOk.of_none (hT : form T = .none) (tt : Derivable R (.tm Γ t (.id T p q)))
    (ht : ∀ (Δ : LiveWorld S R) σ w, wit t Δ σ w = .star)
    (hp : ∀ {Δ : LiveWorld S R} {σ : Nat → Tm S} {w : Nat → W Δ},
      WEnv Γ Δ σ w → wit p Δ σ w = .star)
    (hq : ∀ {Δ : LiveWorld S R} {σ : Nat → Tm S} {w : Nat → W Δ},
      WEnv Γ Δ σ w → wit q Δ σ w = .star) :
    TmOk R Γ t (.id T p q) := by
  refine .path ht fun {Δ σ w} e => ?_
  rw [hp e, hq e]
  have h : Δ.Has (t.subst σ) (.id (T.subst σ) (p.subst σ) (q.subst σ)) := e.tm tt
  obtain ⟨y, M, _⟩ := exists_fwd h (x := .star) (by rw [form_subst, hT]; exact Is.none.2 rfl)
  obtain rfl := M.star_right rfl
  exact M

end ComputationalPaths.DependentPath
