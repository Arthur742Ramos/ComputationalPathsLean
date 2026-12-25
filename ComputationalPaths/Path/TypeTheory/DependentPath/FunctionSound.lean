/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.FunctionValue

/-!
# The rules of functions respect the values

`TySound.pi`, `TmSound.lam`, `TmSound.app` and `TmSound.lamBeta`: the function types, abstraction,
application and the computation rule respect the values.  Extensionality is in `ExtSound.lean`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement
open DependentPath (cons inst)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

namespace Values

variable {E : EdgeVals S} {Γ : Ctx S} {A B : Ty S} {a b f : Tm S} {e : Asg c}

/-- The variable of a function may take any right value. -/
theorem Fits.arg (hA : TyOk E Γ A) (h : Fits E Γ e) {ρ : Map c' c} {t : Tm S} {x : Value c'}
    (hx : (code E A e).Rt c' ρ t x) :
    Fits E (A :: Γ) ((e.res ρ).cons t x ((code E A e).res ρ)) := by
  rw [← (hA h).res]
  exact (h.at_res ρ).cons ((hA h).at_res ρ) (by rw [(hA h).res, Code.rt_res_id]; exact hx)

theorem Asg.cons_subst (e : Asg c) (ρ : Map c' c) (t : Tm S) (x : Value c') (T : Code c')
    {k : Kind} (b : Exp S k) : b.subst ((e.res ρ).cons t x T).tm =
      (b.subst (lift e.tm)).subst (cons t ρ.sub) := by
  rw [Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i)
  · rfl
  · exact (Exp.subst_ren (e.tm i) Nat.succ (cons t ρ.sub)).symm

theorem TyOk.pi (hA : TyOk E Γ A) (hB : TyOk E (A :: Γ) B) : TyOk E Γ (.pi A B) := fun c e f => by
  have a₁ := hA f
  refine ⟨?_, ?_, fun _ ρ => ?_⟩ <;> simp only [code, sem_pi]
  · exact sig_good hA hB f
  · exact congrArg (Exp.pi · _) a₁.ty
  · change Code.pi (code E A (e.res ρ)) _ (sndCode E B (code E A (e.res ρ)) _) = _
    rw [a₁.res, sndCode_res, Asg.lift_res]; rfl

theorem TySound.pi (hF : S.Functions) (hA : TySound E Γ A) (hB : TySound E (A :: Γ) B) :
    TySound E Γ (.pi A B) := ⟨.pi hF hA.1 hB.1, .pi hA.2 hB.2⟩

theorem sndVal_res (e : Asg c) (T : Code c) (ρ : Map c' c) :
    sndVal E b (T.res ρ) (e.res ρ) = fun _ τ => sndVal E b T e _ (ρ.comp τ) := by
  funext c'' τ t x
  simp only [sndVal, Asg.res_res, Code.res_res]

/-- What the values of the body of a function satisfy. -/
theorem lam_data (hF : S.Functions) (hA : TySound E Γ A) (hB : TySound E (A :: Γ) B)
    (hb : TmSound E (A :: Γ) b B) (f : Fits E Γ e) :
    LamVals (code E A e) (B.subst (lift e.tm)) (sndCode E B (code E A e) e) (b.subst (lift e.tm))
      (sndVal E b (code E A e) e) where
  functions := hF
  good := sig_good hA.2 hB.2 f
  dom := by
    rw [(hA.2 f).ty]; exact hA.1.subStable _ _ c.world.ok f.subOk
  typed := by
    rw [(hA.2 f).ty]
    have ok := Derivable.cons c.world.ok (hA.1.subStable _ _ c.world.ok f.subOk)
    exact hb.1.subStable _ _ ok (f.subOk.lift ok)
  right hv := by
    have := (hb.2 (f.arg hA.2 hv)).right
    rwa [Asg.cons_subst] at this
  res hv τ := by
    refine Eq.trans ?_ ((hb.2 (f.arg hA.2 hv)).val_res τ)
    simp only [sndVal, Asg.res_cons, Asg.res_res, Code.res_res]

namespace TmSound

variable (hF : S.Functions) (hA : TySound E Γ A) (hB : TySound E (A :: Γ) B)
include hF hA hB

/-- **Abstraction.** -/
theorem lam (hb : TmSound E (A :: Γ) b B) : TmSound E Γ (.lam A B b) (.pi A B) := by
  refine ⟨.lam hF hA.1 hB.1 hb.1, .mk (.pi hA.2 hB.2) fun c e f => ?_⟩
  simp only [code, val, sem_pi, sem_lam]
  have r := (lam_data hF hA hB hb f).lam_right
  rw [(hA.2 f).ty] at r
  refine ⟨r, trivial, fun c' ρ => ?_⟩
  change lamVal (code E A (e.res ρ)) _ (sndCode E B (code E A (e.res ρ)) _) _ _
    (sndVal E b (code E A (e.res ρ)) _) = (lamVal (code E A e) _ (sndCode E B (code E A e) _) _ _
      (sndVal E b (code E A e) _)).res ρ
  rw [(hA.2 f).res, sndCode_res, sndVal_res, Asg.lift_res, Asg.lift_res, ← lamVal_res,
    show A.subst (e.res ρ).tm = _ from (Exp.subst_subst A e.tm ρ.sub).symm]

omit hF hA hB in
/-- What an application satisfies at a right assignment. -/
theorem app_parts (hf : TmSound E Γ f (.pi A B)) (ha : TmSound E Γ a A) (g : Fits E Γ e) :
    (Code.pi (code E A e) (B.subst (lift e.tm)) (sndCode E B (code E A e) e)).Rt c (.id c)
      (f.subst e.tm) (val E f e) ∧
    code E f e = .pi (code E A e) (B.subst (lift e.tm)) (sndCode E B (code E A e) e) ∧
    code E (B.subst (inst a)) e = sndCode E B (code E A e) e c (.id c) (a.subst e.tm)
      (val E a e) := by
  have r := (hf.2 g).right
  have h := (hf.2 g).code_eq
  rw [show code E (.pi A B) e = _ from congrArg Prod.snd (sem_pi E e A B)] at r h
  refine ⟨r, h, ?_⟩
  rw [code, sem_inst B (ha.2 g).res, sndCode, Asg.res_id, Code.res_id, (ha.2 g).code_eq]

/-- **Application.** -/
theorem app (hf : TmSound E Γ f (.pi A B)) (ha : TmSound E Γ a A) :
    TmSound E Γ (.app f a) (B.subst (inst a)) := by
  refine ⟨.app hF hA.1 hB.1 hf.1 ha.1, .mk (inst_ok hB.2 hA.2 ha.2) fun c e g => ?_⟩
  obtain ⟨r, h, k⟩ := app_parts hf ha g
  have ra := (ha.2 g).right
  rw [k]
  have e₁ : val E (.app f a) e = _ := congrArg Prod.fst (sem_app E e f a)
  have e₂ : code E (.app f a) e = _ := congrArg Prod.snd (sem_app E e f a)
  refine ⟨?_, ?_, fun c' ρ => ?_⟩
  · rw [e₁]; exact (Value.ap_spec r ra).2
  · rw [e₂, h]; rfl
  · rw [e₁, show val E (.app f a) (e.res ρ) = _ from congrArg Prod.fst (sem_app E _ f a),
      (hf.2 g).val_res, (ha.2 g).val_res, ← Value.ap_res r ra (sig_good hA.2 hB.2 g),
      Exp.subst_subst]
    rfl

/-- **The computation rule of functions.** -/
theorem lamBeta (hb : TmSound E (A :: Γ) b B) (ha : TmSound E Γ a A) :
    TmSound E Γ (.lamBeta b a)
      (.id (B.subst (inst a)) (.app (.lam A B b) a) (b.subst (inst a))) := by
  have hl := lam hF hA hB hb
  have hp := app hF hA hB hl ha
  have hi : TmSound E Γ (b.subst (inst a)) (B.subst (inst a)) :=
    hb.subst ((SubSound.id ha.ctx).cons hA (by rwa [A.subst_var])) ha.ctx
  refine ⟨.lamBeta hF hA.1 hB.1 hb.1 ha.1, .mk (.id hp.2 hi.2) fun c e g => ?_⟩
  -- the values at an assignment
  have key : ∀ {c : Stage S} {e : Asg c}, Fits E Γ e → ∃ l,
      sem E (.lamBeta b a) e = (.path l, code E (.id (B.subst (inst a)) (.app (.lam A B b) a)
        (b.subst (inst a))) e) ∧
      IsBack (code E (B.subst (inst a)) e) ((Exp.app (.lam A B b) a).subst e.tm)
        ((b.subst (inst a)).subst e.tm) ((Exp.lamBeta b a).subst e.tm)
        (val E (b.subst (inst a)) e) (val E (.app (.lam A B b) a) e) l := by
    intro c e g
    have L := lam_data hF hA hB hb g
    have ra := (ha.2 g).right
    obtain ⟨-, -, k⟩ := app_parts hl ha g
    have ga := g.arg hA.2 ra
    have ea : (e.res (.id c)).cons (a.subst e.tm) (val E a e) ((code E A e).res (.id c)) =
        instAsg E a e := by rw [Asg.res_id, Code.res_id, instAsg, (ha.2 g).code_eq]
    have ev : val E (b.subst (inst a)) e = val E b (instAsg E a e) :=
      congrArg Prod.fst (sem_inst b (ha.2 g).res)
    have ec : code E b (instAsg E a e) = code E (B.subst (inst a)) e := by
      rw [← ea, (hb.2 ga).code_eq, k]; rfl
    have ey : sndVal E b (code E A e) e c (.id c) (a.subst e.tm) (val E a e) =
        val E (b.subst (inst a)) e := by rw [sndVal, ea, ev]
    have et : (b.subst (lift e.tm)).subst (inst (a.subst e.tm)) =
        (b.subst (inst a)).subst e.tm := by
      rw [Exp.lift_cons, Exp.lift_cons_res]; rfl
    have ew : val E (.app (.lam A B b) a) e = (lamVal (code E A e) (B.subst (lift e.tm))
        (sndCode E B (code E A e) e) (code E A e).ty (b.subst (lift e.tm))
          (sndVal E b (code E A e) e)).ap (a.subst e.tm) (val E a e) := by
      rw [(hA.2 g).ty, show val E (.app (.lam A B b) a) e = _ from congrArg Prod.fst
        (sem_app E e _ a), show val E (.lam A B b) e = _ from congrArg Prod.fst (sem_lam E e A B b)]
    obtain ⟨l, H⟩ := L.beta_spec ra
    have eb := L.betaVals_eq ra H
    have eo : Tm.lamOf c.world (b.subst (lift e.tm)) (a.subst e.tm) = (Exp.lam A B b).subst
      e.tm := by
      have := (Derivable.lamBeta hF hA.1 hB.1 hb.1 ha.1).subStable _ _ c.world.ok g.subOk
      refine Tm.lamOf_eq (C := (B.subst (inst a)).subst e.tm) ?_
      rw [et]; exact this
    rw [← k, ey, ← ew] at eb
    rw [← k, ey, ← ew, et, (hA.2 g).ty] at H
    refine ⟨l, ?_, H⟩
    have eβ : semBeta E b a e = (val E (.app (.lam A B b) a) e, l) := by
      rw [semBeta, ec, ← ev, eb]
    rw [sem_lamBeta, eβ, ec, eo, et, ← ev]
    exact Prod.ext rfl (congrArg Prod.snd (sem_id E e (B.subst (inst a)) (.app (.lam A B b) a)
      (b.subst (inst a)))).symm
  obtain ⟨l, h, H⟩ := key g
  have h₁ : val E (.lamBeta b a) e = .path l := congrArg Prod.fst h
  have hT := (hi.2 g).ty
  have hq : c.world.Has ((Exp.lamBeta b a).subst e.tm) (.id (code E (B.subst (inst a)) e).ty
      ((Exp.app (.lam A B b) a).subst e.tm) ((b.subst (inst a)).subst e.tm)) := by
    rw [hT.ty]
    exact (Derivable.lamBeta hF hA.1 hB.1 hb.1 ha.1).subStable _ _ c.world.ok g.subOk
  refine ⟨?_, (congrArg Prod.snd h :), fun c' ρ => ?_⟩
  · rw [h₁, show code E (.id _ _ _) e = _ from congrArg Prod.snd (sem_id E e _ _ _)]
    exact H.id_right hT.good hq (hi.2 g).right
  · obtain ⟨l', h', H'⟩ := key (g.at_res ρ)
    rw [h₁, show val E (.lamBeta b a) (e.res ρ) = .path l' from congrArg Prod.fst h',
      Value.res_path]
    have K := H.res hT.good.nice ρ
    rw [← hT.res, ← (hi.2 g).val_res, ← (hp.2 g).val_res, Exp.subst_subst _ e.tm,
      Exp.subst_subst _ e.tm, Exp.subst_subst _ e.tm] at K
    exact congrArg Value.path (H'.unique ((hi.2 (g.at_res ρ)).ty.good.nice) K).2

end TmSound

end Values

end ComputationalPaths.DependentPath
