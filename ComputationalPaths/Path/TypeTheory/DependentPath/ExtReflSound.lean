/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ConstantLinks
import ComputationalPaths.Path.TypeTheory.DependentPath.ExtSound

/-!
# The simple value rule respects the values

The simple value rule `fnExtRefl` is a path from the extensionality of the trivial family to
`refl f`.  Move the value of `refl f` back along this path.  The result satisfies the rule that
defines the value of extensionality (`ExtSpec`), because the path of the value rule for the trivial
family is made from `fnExtRefl` (`World.ValueRule.refl`).  So the result is the value of
extensionality, and the simple value rule respects the values (`TmSound.fnExtRefl`).  This holds in
a calculus without `fnExtBeta`: with both constants and no law between them, the path of the value
rule is another one.  The law `fnExtReflTriangle` says that the two are connected
(`TmSound.fnExtReflTriangle`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

namespace Values

variable {E : EdgeVals S} {Γ : Ctx S} {A B : Ty S} {a f f' g q s : Tm S} {e : Asg c}

namespace TmSound

/-! ## The terms of `ValueRulePath.lean` respect the values -/

section Terms

variable (hF : S.Functions) (hA : TySound E Γ A) (hB : TySound E (A :: Γ) B)
  (hf : TmSound E Γ f (.pi A B)) (ha : TmSound E Γ a A)
include hF hA hB ha

theorem app_end (hq : TmSound E Γ q (.pi A B)) : TmSound E (pathCtx Γ (.pi A B) q)
    (.app (.var 1) a.wk.wk) (B.subst (inst a)).wk.wk := by
  have hP := TySound.pi hF hA hB
  have h₂ := (hB.wkUnder hA hP).wkUnder (hA.wk hP) hq.pathTy
  have := TmSound.app hF ((hA.wk hP).wk hq.pathTy) h₂ hq.endVar (ha.wk₂ hq)
  rwa [wkUnder_inst, wkUnder_inst] at this

include hf

theorem _root_.ComputationalPaths.DependentPath.Values.TySound.pathsAt
    (hg : TmSound E Γ g (.pi A B)) : TySound E Γ (Ty.pathsAt B f g a) :=
  .id (.app hF hA hB hf ha) (.app hF hA hB hg ha)

theorem valueAt (hg : TmSound E Γ g (.pi A B)) (hq : TmSound E Γ q (.id (.pi A B) f g)) :
    TmSound E Γ (Tm.valueAt B f g q a) (Ty.pathsAt B f g a) := by
  have := TmSound.map hf hg hq (app_end hF hA hB ha hf)
  simp only [Exp.subst, Exp.wk_wk_inst₂] at this
  exact this

theorem valueRefl : TmSound E Γ (Tm.valueRefl A B f a) (.id (Ty.pathsAt B f f a)
    (Tm.valueAt B f f (.refl f) a) (.app (Tm.reflFam A B f) a)) := by
  have hfa := TmSound.app hF hA hB hf ha
  have hx := TmSound.app_var hF hA hB hf
  have hρ : TmSound E Γ (Tm.reflFam A B f) _ := .lam hF hA (.id hx hx) hx.refl
  have hρa := TmSound.app hF hA (.id hx hx) hρ ha
  simp only [Exp.subst, Exp.wk_inst, inst_zero] at hρa
  have hl := TmSound.lamBeta hF hA (.id hx hx) hx.refl ha
  simp only [Exp.subst, Exp.wk_inst, inst_zero] at hl
  have hv := valueAt hF hA hB hf ha hf hf.refl
  refine TmSound.trans hv hfa.refl hρa ?_ (TmSound.symm hρa hfa.refl hl)
  have := TmSound.jBeta hf (.id (hfa.wk₂ hf) (app_end hF hA hB ha hf)) (d := .refl (.app f a)) (by
    simp only [Exp.subst, Exp.wk_wk_inst₂]
    exact hfa.refl)
  simp only [Exp.subst, Exp.wk_wk_inst₂] at this
  have e : Tm.valueAt B f f (.refl f) a = .J (.id (B.subst (inst a)).wk.wk (Exp.app f a).wk.wk
      (.app (.var 1) a.wk.wk)) f (.refl (.app f a)) f (.refl f) := by
    simp only [Tm.valueAt, Tm.map, Exp.subst, Exp.wk_wk_inst₂]; rfl
  rw [e]; exact this

theorem valueCenter (hq : TmSound E Γ q (.id (.pi A B) f f))
    (hs : TmSound E Γ s (.id (.id (.pi A B) f f) q (.refl f))) :
    TmSound E Γ (Tm.valueCenter A B f a q s) (.id (Ty.pathsAt B f f a)
      (Tm.valueAt B f f q a) (.app (Tm.reflFam A B f) a)) := by
  have hP := TySound.pi hF hA hB
  have hQ := TySound.id hf hf
  have hu : TmSound E (pathCtx Γ (.id (.pi A B) f f) q)
      (Tm.valueAt B.wkUnder.wkUnder f.wk.wk f.wk.wk (.var 1) a.wk.wk)
      (Ty.pathsAt B f f a).wk.wk := by
    have := valueAt hF ((hA.wk hQ).wk hq.pathTy) ((hB.wkUnder hA hQ).wkUnder (hA.wk hQ) hq.pathTy)
      (hf.wk₂ hq) (ha.wk₂ hq) (hf.wk₂ hq) hq.endVar
    have e : (Ty.pathsAt B f f a).wk.wk =
        Ty.pathsAt B.wkUnder.wkUnder f.wk.wk f.wk.wk a.wk.wk := by
      rw [Ty.pathsAt, Ty.pathsAt, wkUnder_inst, wkUnder_inst]; rfl
    rwa [e]
  have h₁ := TmSound.map hq hf.refl hs hu
  simp only [Tm.valueAt_subst, wkUnder₂_inst₂, Exp.wk_wk_inst₂] at h₁
  have h₂ := valueRefl hF hA hB hf ha
  have hx := TmSound.app_var hF hA hB hf
  have hρa := TmSound.app hF hA (.id hx hx) (.lam hF hA (.id hx hx) hx.refl) ha
  simp only [Exp.subst, Exp.wk_inst, inst_zero] at hρa
  exact TmSound.trans (valueAt hF hA hB hf ha hf hq) (valueAt hF hA hB hf ha hf hf.refl) hρa h₁ h₂

end Terms

end TmSound

/-! ## The value of extensionality of the trivial family -/

theorem semFamily_ren (C : Ty S) (a : Tm S) (r : Nat → Nat) (e : Asg c) :
    semFamily E (C.ren (liftRen (liftRen r))) (a.ren r) e = semFamily E C a (e.ren r) := by
  simp only [Exp.ren_eq_subst _ r, Exp.ren_eq_subst _ (liftRen _), ← Exp.lift_var_comp]
  exact (sem_act (ren_acts E) C).family (ren_acts E) (sem_act (ren_acts E) a) ⟨r, rfl, rfl⟩

theorem ext_refl_data (hF : S.Functions) (hA : TySound E Γ A) (hB : TySound E (A :: Γ) B)
    (hf : TmSound E Γ f (.pi A B)) : ExtData E Γ A B f f (Tm.reflFam A B f) :=
  have hx := TmSound.app_var hF hA hB hf
  ⟨hF, hA, hB, hf, hf, .lam hF hA (.id hx hx) hx.refl⟩

/-- `w` is a right value of the simple value rule, if `z` is the value of extensionality. -/
abbrev ReflRight (E : EdgeVals S) (A B : Ty S) (f : Tm S) (e : Asg c) (z : Value c.sq)
    (w : Value c) : Prop :=
  (Code.id (code E (.id (.pi A B) f f) e)
    ((Exp.fnExt A B f f (Tm.reflFam A B f)).subst e.tm) ((Exp.refl f).subst e.tm) (.path z)
      (val E (.refl f) e)).Rt c (.id c) ((Exp.fnExtRefl A B f).subst e.tm) w

variable {z : Value c.sq} {w : Value c}

/-- If the simple value rule has a right value over `z`, then `z` satisfies the rule for the values
of extensionality at every argument. -/
theorem ext_refl_at (hE : S.ExtBeta → S.ExtReflTriangle) (hR : S.ExtRefl) (hF : S.Functions)
    (hA : TySound E Γ A) (hB : TySound E (A :: Γ) B) (hf : TmSound E Γ f (.pi A B)) {g : Asg c}
    (F : Fits E (A :: Γ) g)
    (hz : ExtRight E A B f f (Tm.reflFam A B f) (g.ren Nat.succ) z)
    (hw : ReflRight E A B f (g.ren Nat.succ) z w) :
    ExtAt E A B f f (Tm.reflFam A B f) g z := by
  have H := ext_refl_data hF hA hB hf
  let ρ := Tm.reflFam A B f
  -- a variable path from `f` to `f`, and a variable path from it to `refl f`
  let Q : Ty S := (Exp.id (.pi A B) f f).wk
  have hf₁ := hf.wk hA
  have hP₁ := H.pi.wk hA
  have hQ : TySound E (A :: Γ) Q := .id hf₁ hf₁
  let K : Ty S := .id Q.wk (.var 0) (Exp.refl f).wk.wk
  have hK : TySound E (Q :: A :: Γ) K := .id (.var_zero hQ) ((hf.refl.wk hA).wk hQ)
  let Θ : Ctx S := K :: Q :: A :: Γ
  -- the term
  let U : Tm S := Tm.valueCenter A.wk.wk.wk B.wkUnder.wkUnder.wkUnder f.wk.wk.wk (.var 2) (.var 1)
    (.var 0)
  let V : Tm S := Tm.valueAt B.wkUnder.wkUnder.wkUnder f.wk.wk.wk f.wk.wk.wk (.var 1) (.var 2)
  let T : Ty S := .id B (.app f.wk (.var 0)) (.app f.wk (.var 0))
  let b : Tm S := .app ρ.wk (.var 0)
  have hA₃ := ((hA.wk hA).wk hQ).wk hK
  have hB₃ := ((hB.wkUnder hA hA).wkUnder (hA.wk hA) hQ).wkUnder ((hA.wk hA).wk hQ) hK
  have hf₃ := (hf₁.wk hQ).wk hK
  have ha₃ := ((TmSound.var_zero hA).wk hQ).wk hK
  have hq₃ := (TmSound.var_zero hQ).wk hK
  have eT : Ty.pathsAt B.wkUnder.wkUnder.wkUnder f.wk.wk.wk f.wk.wk.wk (.var 2) = T.wk.wk := by
    have := congrArg (fun t : Ty S => t.wk.wk) (wkUnder_inst_zero B)
    rw [← wkUnder_inst, ← wkUnder_inst] at this
    exact congrArg (Exp.id · _ _) this
  have eb : Exp.app (Tm.reflFam A.wk.wk.wk B.wkUnder.wkUnder.wkUnder f.wk.wk.wk) (.var 2) =
      b.wk.wk := by
    simp only [b, ρ, Exp.wk, Exp.ren, Tm.reflFam_ren]
  have hU : TmSound E Θ U (.id T.wk.wk V b.wk.wk) := by
    rw [← eT, ← eb]
    exact TmSound.valueCenter hF hA₃ hB₃ hf₃ ha₃ hq₃ (.var_zero hK)
  have hV : TmSound E Θ V T.wk.wk := by
    rw [← eT]; exact TmSound.valueAt hF hA₃ hB₃ hf₃ ha₃ hf₃ hq₃
  -- the assignment
  have er : ∀ {i : Kind} (t : Exp S i), t.wk.subst g.tm = t.subst (g.ren Nat.succ).tm := fun t =>
    Exp.subst_ren _ _ _
  let ε : Tm S := .fnExt A B f f ρ
  let g₂ : Asg c := g.cons (ε.wk.subst g.tm) (.path z) (code E Q g)
  have G₂ : Fits E (Q :: A :: Γ) g₂ := F.cons (hQ.2 F) (by
    rw [er, show code E Q g = _ from congrArg Prod.snd (sem_ren E _ Nat.succ g), sem_id]
    exact hz)
  have w₂ : ∀ {i : Kind} (t : Exp S i), t.wk.subst g₂.tm = t.subst g.tm := fun t =>
    wk_subst_cons _ _ _
  have v₂ : ∀ {i : Kind} (t : Exp S i), sem E t.wk g₂ = sem E t g := fun t => sem_wk E t _ _ _ _
  let g₃ : Asg c := g₂.cons ((Exp.fnExtRefl A B f).wk.subst g.tm) w (code E K g₂)
  have G₃ : Fits E Θ g₃ := G₂.cons (hK.2 G₂) (by
    rw [er, show code E K g₂ = _ from congrArg Prod.snd (sem_id E g₂ _ _ _), code, v₂, w₂, er, val,
      val, v₂, sem_var, show sem E (Exp.refl f).wk g = _ from sem_ren E _ Nat.succ g,
      show sem E Q g = _ from sem_ren E _ Nat.succ g,
      show (Exp.var 0).subst g₂.tm = ε.subst (g.ren Nat.succ).tm from er ε]
    exact hw)
  have w₃ : ∀ {i : Kind} (t : Exp S i), t.wk.wk.subst g₃.tm = t.subst g.tm := fun t =>
    (wk_subst_cons _ _ _).trans (w₂ t)
  have v₃ : ∀ {i : Kind} (t : Exp S i), sem E t.wk.wk g₃ = sem E t g := fun t =>
    (sem_wk E t.wk _ _ _ _).trans (v₂ t)
  -- the value of the term
  have kU := hU.2 G₃
  have kV := (hV.2 G₃).right
  have rU := kU.right
  have ec : code E (.app ρ.wk (.var 0)) g = code E T g := (H.path.2 F).code_eq
  have cQ : code E T.wk.wk g₃ = code E T g := congrArg Prod.snd (v₃ T)
  have hT := H.path_good F
  rw [show code E (.id _ _ _) g₃ = _ from congrArg Prod.snd (sem_id E g₃ _ _ _), cQ, w₃, val, val,
    v₃] at rU
  obtain ⟨hU', n, -, hn, n₁, n₀⟩ := Code.right_id.1 rU
  rw [cQ] at kV
  -- the terms
  have eB : B.wkUnder.wkUnder.wkUnder.subst (lift g₃.tm) = B.wkUnder.subst (lift g.tm) := by
    have h₁ : ∀ (C : Ty S) (x : Tm S) (σ : Nat → Tm S),
        C.wkUnder.subst (lift (cons x σ)) = C.subst (lift σ) := fun C x σ => by
      rw [Exp.wkUnder, Exp.subst_ren]
      exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
    exact (h₁ _ _ _).trans (h₁ _ _ _)
  have tV : V.subst g₃.tm = (extVal A B f f ρ).subst g.tm := by
    rw [← valueAt_var]
    simp only [V, Tm.valueAt_subst, w₃]
    rw [eB]; rfl
  have eρ : ρ.wk.subst g.tm = Tm.reflFam (A.wk.subst g.tm) (B.wkUnder.subst (lift g.tm))
      (f.wk.subst g.tm) := by
    rw [← Tm.reflFam_subst]; exact congrArg (Exp.subst · g.tm) (Tm.reflFam_ren A B f Nat.succ)
  have tU : U.subst g₃.tm = Tm.valueRuleRefl (A.wk.subst g.tm) (B.wkUnder.subst (lift g.tm))
      (f.wk.subst g.tm) (g.tm 0) := by
    simp only [U, Tm.valueCenter_subst, w₃]
    rw [eB, Tm.valueRuleRefl, ← eρ]
    rfl
  rw [tV] at kV hU' n₀
  rw [tU] at hU' n₀
  -- the value of the path induction
  have hD := H.family_good F
  have J : IsInduction (extFamily E B f g) ((Exp.refl (.app f.wk (.var 0))).subst g.tm)
      (val E (.refl (.app f.wk (.var 0))) g) (f.wk.subst g.tm) (ε.wk.subst g.tm) z
      (val E V g₃) := by
    have k := (jVal_spec hD (H.family_right F hz) (start_ok H.left_wk.2 H.parts.2.2 F)).1
    refine (congrArg (IsInduction _ _ _ _ _ _) ?_).mp k
    have e₁ : V = .J ((Tm.mapMot B Tm.argApp f.wk).ren (liftRen (liftRen fun i => i + 2)))
        (f.wk.ren fun i => i + 2) ((Exp.refl (.app f.wk (.var 0))).ren fun i => i + 2)
        (f.wk.ren fun i => i + 2) (.var 1) := by
      have h₁ : Tm.valueAt B.wkUnder f.wk f.wk (.var 0) (.var 0) =
          Tm.map B Tm.argApp f.wk f.wk (.var 0) := by
        rw [Tm.valueAt, Exp.wkUnder, wkUnder_inst_zero]; rfl
      have h₂ := congrArg (Exp.ren · fun i => i + 2) h₁
      have h₃ : ∀ {k : Kind} (t : Exp S k), t.wk.wk = t.ren fun i => i + 2 := fun t => by
        rw [Exp.wk, Exp.wk, Exp.ren_ren]
      have h₄ : B.wkUnder.wkUnder.wkUnder = B.wkUnder.ren (liftRen fun i => i + 2) := by
        rw [Exp.wkUnder, Exp.wkUnder, Exp.ren_ren]
        exact congrArg (Exp.ren _) (by funext i; cases i <;> rfl)
      rw [Tm.valueAt_ren, ← h₄, ← h₃] at h₂
      injection h₂ with i₀ i₁ i₂ i₃
      have k : ∀ {C C' : Ty S} {a a' d d' b b' : Tm S}, C = C' → a = a' → d = d' → b = b' →
          Exp.J C a d b (.var 1) = .J C' a' d' b' (.var 1) := by
        rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
      exact k i₀ i₁ i₂ i₃
    have e₂ : g₃.ren (fun i => i + 2) = g := rfl
    rw [e₁]
    change _ = Prod.fst (sem E (.J _ _ _ _ _) g₃)
    rw [sem_J, semFamily_ren]
    have e₃ : ∀ t : Tm S, (t.ren fun i => i + 2).subst g₃.tm = t.subst g.tm := fun t =>
      Exp.subst_ren _ _ _
    have e₄ : ∀ t : Tm S, val E (t.ren fun i => i + 2) g₃ = val E t g := fun t =>
      congrArg Prod.fst (sem_ren E t _ g₃)
    rw [e₂, e₃, e₃, e₄, val, val, sem_var]
    rfl
  obtain ⟨t, ht⟩ : ∃ t, IsTri A B f f ρ g t :=
    World.ValueRule.exists (.inr hR) (H.tri_parts F).1 (H.tri_parts F).2.2.2 _ _
  have et : Connected X.rel c.world.ctx _ t _ := World.ValueRule.refl (A := A.wk.subst g.tm)
    (B := B.wkUnder.subst (lift g.tm)) (f := f.wk.subst g.tm) (a := g.tm 0) (t := t) (by
      rw [← eρ]; exact ht) hR hE (hf₁.1.subStable _ _ c.world.ok F.subOk)
        ((H.tri_parts F).2.2.2)
  rw [← ec] at hU' kV hn n₀
  have hm := Code.Mv.eq hT.nice n₀
  have hb := (H.path.2 F).right
  rw [← (H.path.2 F).code_eq] at hb
  rw [← eρ, valueRule_var] at et
  have ty : (code E (.app ρ.wk (.var 0)) g).ty = T.subst g.tm :=
      by rw [ec]; exact (H.path.2 F).ty.ty
  change Connected _ _ (.id (T.subst g.tm) _ _) _ _ at et
  rw [← ty] at et
  -- the path of the rule moves the value of the path induction to that of the family
  rw [H.code_path F] at hT hU' kV hn hm hb et
  have hc := hm.trans ((hn.id_const hT).trans n₁)
  obtain ⟨l, I⟩ := IsBack.of_move hT hU' kV hc
  obtain ⟨l', I⟩ := I.congr hT (Connected.flip (Δ := c.world) et) hb
  refine ⟨t, ht, _, l', J, ?_⟩
  rw [H.code_path F]
  exact I

/-- **The value of extensionality of the trivial family** is the value of `refl f`, moved back along
the simple value rule. -/
theorem ext_refl_spec (hE : S.ExtBeta → S.ExtReflTriangle) (hR : S.ExtRefl) (hF : S.Functions)
    (hA : TySound E Γ A) (hB : TySound E (A :: Γ) B) (hf : TmSound E Γ f (.pi A B))
    (F : Fits E Γ e) :
    ∃ z l, ExtSpec E A B f f (Tm.reflFam A B f) e z ∧ ReflRight E A B f e z (.path l) := by
  have H := ext_refl_data hF hA hB hf
  have hP := (H.pi.2 F)
  have hr := hf.refl.2 F
  have hI := (TySound.id hf hf).2 F
  have hx := TmSound.fnExt H (.inr hR)
  have hy : (code E (.id (.pi A B) f f) e).Rt c (.id c) ((Exp.refl f).subst e.tm)
      (val E (.refl f) e) := hr.right
  have hβ : c.world.Has ((Exp.fnExtRefl A B f).subst e.tm) (.id (code E (.id (.pi A B) f f) e).ty
      ((Exp.fnExt A B f f (Tm.reflFam A B f)).subst e.tm) ((Exp.refl f).subst e.tm)) := by
    rw [hI.ty]
    exact (Derivable.fnExtRefl hF hR hA.1 hB.1 hf.1 hx.1 hf.refl.1).subStable _ _ c.world.ok F.subOk
  obtain ⟨x, l, I, rx, -⟩ := IsBack.exists hI.good.nice hβ hy
  have hw := I.id_right hI.good hβ hy
  have ec : code E (.id (.pi A B) f f) e = _ := congrArg Prod.snd (sem_id E e _ _ _)
  have rx' := rx
  rw [ec] at rx'
  obtain ⟨-, z, rfl, -⟩ := Code.right_id.1 rx'
  refine ⟨z, l, ⟨rx', fun c' ρ a v hv => ?_⟩, hw⟩
  have G := F.arg hA.2 hv
  have eg : (argAsg E A e c' ρ a v).ren Nat.succ = e.res ρ := rfl
  refine ext_refl_at (w := (Value.path l).res ρ) hE hR hF hA hB hf G ?_ ?_
  · rw [eg]; exact H.right_res F rx' ρ
  · rw [eg]
    have hG : (Code.id (code E (.id (.pi A B) f f) e)
      ((Exp.fnExt A B f f (Tm.reflFam A B f)).subst e.tm) ((Exp.refl f).subst e.tm) (.path z)
        (val E (.refl f) e)).Good := ⟨hI.good, rx, hy⟩
    have := hG.res_right hw ρ
    simp only [Code.res, Exp.subst_subst, Value.res_path] at this
    rw [ReflRight, show code E _ (e.res ρ) = _ from hI.res ρ, hr.val_res ρ, Value.res_path]
    exact this

/-- **The simple value rule respects the values**, in a calculus without `fnExtBeta` or with the law
for the two value rules. -/
theorem TmSound.fnExtRefl (hE : S.ExtBeta → S.ExtReflTriangle) (hR : S.ExtRefl) (hF : S.Functions)
    (hA : TySound E Γ A) (hB : TySound E (A :: Γ) B) (hf : TmSound E Γ f (.pi A B)) :
    TmSound E Γ (.fnExtRefl A B f) (.id (.id (.pi A B) f f)
      (.fnExt A B f f (Tm.reflFam A B f)) (.refl f)) := by
  have H := ext_refl_data hF hA hB hf
  have hx := TmSound.fnExt H (.inr hR)
  have hd := Derivable.fnExtRefl hF hR hA.1 hB.1 hf.1 hx.1 hf.refl.1
  refine ⟨hd, .mk (.id hx.2 hf.refl.2) fun c e F => ?_⟩
  obtain ⟨z, l, K, hw⟩ := ext_refl_spec (E := E) hE hR hF hA hB hf F
  have ez := H.val_fnExt F K
  have hr := hf.refl.2 F
  have hI := (TySound.id hf hf).2 F
  have ec : code E (.id (.pi A B) f f) e = _ := congrArg Prod.snd (sem_id E e _ _ _)
  have es := sem_fnExtRefl E e A B f
  have ev : val E (.fnExtRefl A B f) e = _ := congrArg Prod.fst es
  have hy : (code E (.id (.pi A B) f f) e).Rt c (.id c) ((Exp.refl f).subst e.tm)
      (val E (.refl f) e) := hr.right
  -- the link of the simple value rule is constant
  obtain ⟨hβ, l', e', hl, l₁, l₀⟩ := Code.right_id.1 hw
  obtain rfl := Value.path.inj e'
  rw [show l.res (c.side false) = l.res (c.side true) by
    have hG := hI.good
    rw [ec] at hl hG; exact hl.id_const hG, l₁, ← ez] at l₀
  refine ⟨?_, ?_, fun c' ρ => ?_⟩
  · rw [show code E (.id (.id _ _ _) _ _) e = _ from congrArg Prod.snd (sem_id E _ _ _ _), ev]
    exact Code.right_id.2 ⟨hβ, _, rfl, hI.good.res_var hy (ρ := c.pr) rfl, Value.pr_side _ _,
      (Value.pr_side _ _).symm ▸ l₀⟩
  · refine (congrArg Prod.snd es).trans
      (Eq.trans ?_ (congrArg Prod.snd (sem_id E _ _ _ _)).symm)
    exact Code.id_congr hr.code_eq rfl rfl rfl rfl
  · rw [ev, val, sem_fnExtRefl, hr.val_res ρ]
    refine Eq.trans (congrArg Value.path ?_)
      (Value.res_path ((val E (.refl f) e).res c.pr) ρ).symm
    rw [Value.res_res, Value.res_res, Stage.pr_comp]

/-- **The law for the two value rules respects the values**, because identity types are sets at the
level of values. -/
theorem TmSound.fnExtReflTriangle {a : Tm S}
    (h : TmSound E Γ (.fnExtBeta A B f f (Tm.reflFam A B f) a)
      (Ty.valueRule A B f f (Tm.reflFam A B f) a))
    (h' : TmSound E Γ (Tm.valueRuleRefl A B f a) (Ty.valueRule A B f f (Tm.reflFam A B f) a))
    (ht : Derivable X.rel (.tm Γ (.fnExtReflTriangle A B f a)
      (.id (Ty.valueRule A B f f (Tm.reflFam A B f) a)
        (.fnExtBeta A B f f (Tm.reflFam A B f) a) (Tm.valueRuleRefl A B f a)))) :
    TmSound E Γ (.fnExtReflTriangle A B f a)
      (.id (Ty.valueRule A B f f (Tm.reflFam A B f) a)
        (.fnExtBeta A B f f (Tm.reflFam A B f) a) (Tm.valueRuleRefl A B f a)) := by
  refine ⟨ht, .mk (.id h.2 h'.2) fun c e F => ?_⟩
  have k := h.2 F
  have k' := h'.2 F
  have g := k.ty.good
  have r := k.right
  have r' := k'.right
  have hq := ht.subStable _ _ c.world.ok F.subOk
  have es := sem_fnExtReflTriangle E e A B f a
  refine ⟨?_, ?_, fun c' ρ => ?_⟩
  · rw [show code E (.id _ _ _) e = _ from congrArg Prod.snd (sem_id E _ _ _ _),
      show val E (.fnExtReflTriangle A B f a) e = _ from congrArg Prod.fst es]
    have hq' : c.world.Has ((Exp.fnExtReflTriangle A B f a).subst e.tm)
        (.id (code E (Ty.valueRule A B f f (Tm.reflFam A B f) a) e).ty
          ((Exp.fnExtBeta A B f f (Tm.reflFam A B f) a).subst e.tm)
          ((Tm.valueRuleRefl A B f a).subst e.tm)) := by rw [k.ty.ty]; exact hq
    refine g.move_path hq' r ?_
    have m := g.nice.move_right hq' r
    -- two values of a path between two paths
    have u : ∀ {t : Tm S} {x y : Value c},
        (code E (Ty.valueRule A B f f (Tm.reflFam A B f) a) e).Rt c (.id c) t x →
        (code E (Ty.valueRule A B f f (Tm.reflFam A B f) a) e).Rt c (.id c) t y → x = y :=
      fun {t x y} hx hy => by
        have g := g
        rw [show code E (Ty.valueRule _ _ _ _ _ _) e = _ from
          congrArg Prod.snd (sem_id E _ _ _ _)] at hx hy g
        have g₁ := g.1
        have g₂ := g.2.1
        rw [show code E (Ty.pathsAt _ _ _ _) e = _ from congrArg Prod.snd (sem_id E _ _ _ _)]
          at hx hy g₁ g₂
        exact (g₁.id_path hx g₂).1.trans (g₁.id_path hy g₂).1.symm
    exact u m r'
  · refine (congrArg Prod.snd es).trans
      (Eq.trans ?_ (congrArg Prod.snd (sem_id E _ _ _ _)).symm)
    exact Code.id_congr k'.code_eq rfl rfl rfl rfl
  · rw [show val E (.fnExtReflTriangle A B f a) e = _ from congrArg Prod.fst es, val,
      sem_fnExtReflTriangle, k'.val_res ρ]
    refine Eq.trans (congrArg Value.path ?_)
      (Value.res_path ((val E (Tm.valueRuleRefl A B f a) e).res c.pr) ρ).symm
    rw [Value.res_res, Value.res_res, Stage.pr_comp]

end Values

end ComputationalPaths.DependentPath
