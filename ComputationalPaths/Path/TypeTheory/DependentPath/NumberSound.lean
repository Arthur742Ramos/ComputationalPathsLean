/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.FunctionSound

/-!
# The rules of numbers respect the values

`TySound.nat`, `TmSound.zero`, `TmSound.succ`, `TmSound.natRec`, `TmSound.zeroBeta` and
`TmSound.succBeta`: the type of numbers, its two constructors, recursion and the two computation
paths respect the values.  The work is in `Recursion.lean`; here the terms and values that a
recursion uses are shown to fit together (`semRec_good`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

namespace Values

variable {E : EdgeVals S} {Γ : Ctx S} {C : Ty S} {b n r s z : Tm S} {e : Asg c} {k : Nat}

theorem TySound.nat (hN : S.Numbers) (hΓ : Derivable X.rel (.ctx Γ)) : TySound E Γ .nat :=
  ⟨.nat hN hΓ, fun c e _ => by
    refine ⟨?_, ?_, fun _ ρ => ?_⟩ <;> simp only [code, sem_nat] <;> trivial⟩

/-- The value of a number. -/
theorem TmAt.isNum (h : TmAt E n .nat e) :
    ∃ k, val E n e = .num k ∧ IsNum c.world k (n.subst e.tm) := by
  have := h.right
  simp only [code, sem_nat] at this
  exact this

theorem TmSound.zero (hN : S.Numbers) (hΓ : Derivable X.rel (.ctx Γ)) :
    TmSound E Γ .zero .nat := by
  refine ⟨.zero hN hΓ, .mk (TySound.nat hN hΓ).2 fun c e _ => ?_⟩
  simp only [code, val, sem_nat, sem_zero]
  refine ⟨Code.right_nat.2 ⟨0, rfl, IsNum.numeral hN 0⟩, trivial, fun _ _ => rfl⟩

theorem TmSound.succ (hN : S.Numbers) (hn : TmSound E Γ n .nat) :
    TmSound E Γ (.succ n) .nat := by
  refine ⟨.succ hN hn.1, .mk hn.ty.2 fun c e f => ?_⟩
  obtain ⟨k, hk, h⟩ := (hn.2 f).isNum
  have hr := fun {c'} (ρ : Map c' c) => (hn.2 f).val_res ρ
  simp only [code, val, sem_nat, sem_succ] at hk hr ⊢
  refine ⟨Code.right_nat.2 ⟨k + 1, by rw [hk]; rfl, h.succ hN⟩, trivial,
    fun _ ρ => by rw [hr, hk]; rfl⟩

/-- The variable of a recursion may take the value of any number. -/
theorem Fits.num (h : Fits E Γ e) (hb : IsNum c.world k b) :
    Fits E (.nat :: Γ) (e.cons b (.num k) .nat) := by
  have hA : TyAt E .nat e := by
    refine ⟨?_, ?_, fun _ ρ => ?_⟩ <;> simp only [code, sem_nat] <;> trivial
  have := h.cons hA (t := b) (x := .num k) (by
    simp only [code, sem_nat]
    exact Code.right_nat.2 ⟨k, rfl, hb⟩)
  simpa only [code, sem_nat] using this

theorem val_natRec : val E (.natRec C z s n) e =
    (semRec E C z s e).val (val E n e).toNat (n.subst e.tm) := congrArg Prod.fst (sem_natRec ..)

/-- The code of the type of the step. -/
theorem code_atSucc (C : Ty S) (e : Asg c) (b r : Tm S) (k : Nat) (v : Value c) (T : Code c) :
    code E C.atSucc ((e.cons b (.num k) .nat).cons r v T) =
      code E C (e.cons (.succ b) (.num (k + 1)) .nat) := by
  rw [Ty.atSucc]
  refine congrArg Prod.snd ((sem_subst C ?_).trans (congrArg (sem E C) (Asg.ext ?_ ?_ ?_)))
  · rintro (_ | i)
    · intro c' ρ
      change sem E (.succ (.var 1)) _ = ((sem E (.succ (.var 1)) _).1.res ρ,
        (sem E (.succ (.var 1)) _).2.res ρ)
      simp only [val, sem_succ, sem_var]; rfl
    · exact .var _ _ _
  all_goals funext i; rcases i with _ | i
  all_goals first
    | rfl
    | (simp only [Asg.sub, cons_zero, cons_succ, val, code, sem_succ, sem_var]; rfl)

section Rec

variable (hN : S.Numbers) (hC : TySound E (.nat :: Γ) C) (hz : TmSound E Γ z (C.subst (inst .zero)))
  (hs : TmSound E (C :: .nat :: Γ) s C.atSucc)

include hz in
theorem semRec_res (f : Fits E Γ e) (ρ : Map c' c) :
    semRec E C z s (e.res ρ) = (semRec E C z s e).res ρ := by
  have e₁ := sndCode_res (E := E) (B := C) e .nat ρ
  unfold semRec RecursionVals.res
  dsimp only
  rw [(hz.2 f).val_res, Asg.lift_res]
  have e₂ : s.subst (lift (lift (e.res ρ).tm)) =
      (s.subst (lift (lift e.tm))).subst (lift (lift ρ.sub)) := by
    rw [Exp.subst_subst, Exp.lift_subst, Exp.lift_subst]; rfl
  rw [e₂]
  congr 1
  · exact Exp.subst_subst _ _ _ |>.symm
  · funext c'' τ t x r v
    have := congrFun (congrFun (congrFun (congrFun e₁ c'') τ) t) x
    change sndCode E C .nat (e.res ρ) c'' τ t x = _ at this
    rw [this, Asg.res_res]

/-- The parts of a recursion, after a typed substitution. -/
theorem rec_parts (hC : Derivable X.rel (.ty (.nat :: Γ) C))
    (hz : Derivable X.rel (.tm Γ z (C.subst (inst .zero))))
    (hs : Derivable X.rel (.tm (C :: .nat :: Γ) s C.atSucc)) {Δ : Ctx S} {σ : Nat → Tm S}
    (hN : S.Numbers) (hΔ : Derivable X.rel (.ctx Δ)) (hσ : SubOk X.rel Γ Δ σ) :
    Derivable X.rel (.ty (.nat :: Δ) (C.subst (lift σ))) ∧
    Derivable X.rel (.tm Δ (z.subst σ) ((C.subst (lift σ)).subst (inst .zero))) ∧
    Derivable X.rel (.tm (C.subst (lift σ) :: .nat :: Δ) (s.subst (lift (lift σ)))
      (Ty.atSucc (C.subst (lift σ)))) := by
  have hc := hΔ.cons (.nat hN hΔ)
  have hC' := hC.subStable _ _ hc (hσ.lift (A := .nat) hc)
  have hz' := hz.subStable _ _ hΔ hσ
  have hs' := hs.subStable _ _ (hc.cons hC') ((hσ.lift (A := .nat) hc).lift (hc.cons hC'))
  rw [Derivable.inst_subst] at hz'
  rw [Ty.atSucc_subst] at hs'
  exact ⟨hC', hz', hs'⟩

include hN hC hz hs

/-- **The terms and values of a recursion fit together.** -/
theorem semRec_good (f : Fits E Γ e) : (semRec E C z s e).Good := by
  have fit : ∀ {c' : Stage S} {ρ : Map c' c} {k : Nat} {b : Tm S}, IsNum c'.world k b →
      Fits E (.nat :: Γ) ((e.res ρ).cons b (.num k) .nat) := fun h => (f.at_res _).num h
  have typed := fun {c' : Stage S} (ρ : Map c' c) =>
    rec_parts hC.1 hz.1 hs.1 hN c'.world.ok (f.at_res ρ).subOk
  have toRes : ∀ {c' : Stage S} (ρ : Map c' c),
      (semRec E C z s e).res ρ = semRec E C z s (e.res ρ) :=
    fun ρ => (semRec_res hz f ρ).symm
  have eTm : ∀ {c' : Stage S} (ρ : Map c' c) (b : Tm S), (semRec E C z s e).tm ρ b =
      .natRec (C.subst (lift (e.res ρ).tm)) (z.subst (e.res ρ).tm)
        (s.subst (lift (lift (e.res ρ).tm))) b := fun ρ b => by
    rw [← RecursionVals.tm_id, toRes, RecursionVals.tm_start]; rfl
  have eTy : ∀ {c' : Stage S} (ρ : Map c' c) (b : Tm S), (semRec E C z s e).ty ρ b =
      (C.subst (lift (e.res ρ).tm)).subst (inst b) := fun ρ b => by
    rw [RecursionVals.ty, Asg.lift_res]
    change (C.subst (lift e.tm)).subst _ = ((C.subst (lift e.tm)).subst _).subst _
    rw [Exp.subst_subst (C.subst (lift e.tm))]
    refine Exp.subst_congr _ ?_
    rintro (_ | i)
    · rfl
    · exact ((wk_subst_cons _ _ _).trans (Exp.subst_var _)).symm
  have eNext : ∀ {c' : Stage S} (ρ : Map c' c) (b r : Tm S), (semRec E C z s e).next ρ b r =
      (s.subst (lift (lift (e.res ρ).tm))).subst (inst₂ b r) := fun ρ b r => by
    change (s.subst _).subst _ = _
    rw [Exp.subst_subst, Exp.subst_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | _ | i)
    · rfl
    · rfl
    · refine ((wk_subst_cons _ _ _).trans (wk_subst_cons _ _ _)).trans ?_
      exact ((wk_subst_cons _ _ _).trans ((wk_subst_cons _ _ _).trans (Exp.subst_var _))).symm
  have eZero : ∀ {c' : Stage S} (ρ : Map c' c), (semRec E C z s e).zero.subst ρ.sub =
      z.subst (e.res ρ).tm := fun ρ => Exp.subst_subst _ _ _
  have eMot : ∀ {c' : Stage S} (ρ : Map c' c), (semRec E C z s e).mot.subst (lift ρ.sub) =
      C.subst (lift (e.res ρ).tm) := fun ρ => (Asg.lift_res e ρ C).symm
  have eSucc : ∀ {c' : Stage S} (ρ : Map c' c),
      (semRec E C z s e).succ.subst (lift (lift ρ.sub)) = s.subst (lift (lift (e.res ρ).tm)) :=
    fun ρ => by
      change (s.subst _).subst _ = _
      rw [Exp.subst_subst, Exp.lift_subst, Exp.lift_subst]; rfl
  refine
    { num := hN
      has := fun {_ ρ b} h => ?_
      has_zero := fun {_ ρ} => ?_
      has_succ := fun {_ ρ b} h => ?_
      good := fun h => (hC.2 (fit h)).good
      fam_ty := fun h => (hC.2 (fit h)).ty.trans (Asg.cons_subst _ _ _ _ _ _)
      fam_res := fun h _ τ => ?_
      zero_right := ?_
      succ_right := fun {_ ρ k b r v} h h' => ?_
      succ_res := fun {_ ρ k b r v} h h' _ τ => ?_ }
  · obtain ⟨h₁, h₂, h₃⟩ := typed ρ
    rw [eTm, eTy]; exact .natRec hN h₁ h₂ h₃ h
  · obtain ⟨h₁, h₂, h₃⟩ := typed ρ
    rw [RecursionVals.zeroTm, eTm, eTy, eZero, eMot, eSucc]; exact .zeroBeta hN h₁ h₂ h₃
  · obtain ⟨h₁, h₂, h₃⟩ := typed ρ
    rw [RecursionVals.succTm, eNext, eTm, eTm, eTy, eZero, eMot, eSucc]
    exact .succBeta hN h₁ h₂ h₃ h
  · refine Eq.trans ?_ ((hC.2 (fit h)).res τ)
    simp only [semRec, sndCode, Asg.res_cons, Asg.res_res]; rfl
  · have r := (hz.2 f).right
    rw [Map.subst_id]
    have hn : Natural E (.zero : Tm S) e := fun _ ρ => by simp only [val, code, sem_zero]; rfl
    rw [code, sem_inst C hn] at r
    simp only [val, code, sem_zero] at r
    simp only [semRec, sndCode, Asg.res_id, code]; exact r
  · have g := (fit h).cons (hC.2 (fit h)) h'
    have := (hs.2 g).right
    rw [code_atSucc] at this
    refine Eq.mp (congrArg (fun t => Code.Rt _ _ _ t _) ?_) this
    change _ = (s.subst _).subst _
    rw [Exp.subst_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | _ | i)
    · rfl
    · rfl
    · exact ((wk_subst_cons _ _ _).trans (wk_subst_cons _ _ _)).symm
  · have g := (fit h).cons (hC.2 (fit h)) h'
    refine Eq.trans ?_ ((hs.2 g).val_res τ)
    have := (hC.2 (fit (ρ := ρ) h)).res τ
    simp only [semRec, sndCode, Asg.res_cons, Asg.res_res] at this ⊢
    exact congrArg (fun T => val E s (Asg.cons _ _ _ T)) this

/-- **Recursion.** -/
theorem TmSound.natRec (hn : TmSound E Γ n .nat) :
    TmSound E Γ (.natRec C z s n) (C.subst (inst n)) := by
  refine ⟨.natRec hN hC.1 hz.1 hs.1 hn.1, .mk (inst_ok hC.2 hn.ty.2 hn.2) fun c e f => ?_⟩
  have hR := semRec_good hN hC hz hs f
  obtain ⟨k, hk, h⟩ := (hn.2 f).isNum
  have ec : ∀ {c'} (e' : Asg c'), Fits E Γ e' → code E (C.subst (inst n)) e' =
      sndCode E C .nat e' c' (.id c') (n.subst e'.tm) (val E n e') := fun e' f' => by
    rw [code, sem_inst C (hn.2 f').res, sndCode, Asg.res_id, (hn.2 f').code_eq]
    simp only [code, sem_nat]; rfl
  refine ⟨?_, ?_, fun c' ρ => ?_⟩
  · rw [ec e f, val_natRec]
    have := hR.val_right h
    rw [RecursionVals.tm_start] at this
    rw [hk]; exact this
  · rw [ec e f, code, sem_natRec]
  · rw [val, val, sem_natRec, sem_natRec, semRec_res hz f, (hn.2 f).val_res, hk]
    have := hR.val_res h ρ
    rw [Exp.subst_subst] at this
    exact this

/-- **The computation path at `zero`.** -/
theorem TmSound.zeroBeta : TmSound E Γ (.zeroBeta C z s)
    (.id (C.subst (inst .zero)) (.natRec C z s .zero) z) := by
  have h₀ : TmSound E Γ .zero .nat := .zero hN hz.ctx
  have hr := TmSound.natRec hN hC hz hs h₀
  refine ⟨.zeroBeta hN hC.1 hz.1 hs.1, .mk (TySound.id hr hz).2 fun c e f => ?_⟩
  have hR := semRec_good hN hC hz hs f
  have ec : code E (.id (C.subst (inst .zero)) (.natRec C z s .zero) z) e =
      code E (.zeroBeta C z s) e := by
    rw [code, code, sem_id, sem_zeroBeta]
    have := (hr.2 f).code_eq
    rw [code, code, sem_natRec] at this
    dsimp only
    rw [val, sem_natRec, code, ← this]
    simp only [val, sem_zero]; rfl
  refine ⟨?_, ec.symm, fun c' ρ => ?_⟩
  · rw [ec, code, val, sem_zeroBeta]
    have := hR.zeroPath_right
    rw [RecursionVals.tm_start, RecursionVals.zeroTm] at this
    have e₁ : lift (Map.id c).sub = .var := lift_var
    have e₂ : lift (lift (Map.id c).sub) = .var := by rw [e₁, lift_var]
    rw [e₂, e₁, Map.subst_id, Exp.subst_var, Exp.subst_var] at this
    exact this
  · rw [val, val, sem_zeroBeta, sem_zeroBeta, semRec_res hz f]
    exact hR.zeroPath_res ρ

/-- **The computation path at a successor.** -/
theorem TmSound.succBeta (hn : TmSound E Γ n .nat) : TmSound E Γ (.succBeta C z s n)
    (.id (C.subst (inst (.succ n))) (.natRec C z s (.succ n))
      (s.subst (inst₂ n (.natRec C z s n)))) := by
  have hn' := TmSound.succ hN hn
  have hr := TmSound.natRec hN hC hz hs hn
  have hr' := TmSound.natRec hN hC hz hs hn'
  have ht : TmSound E Γ (s.subst (inst₂ n (.natRec C z s n))) (C.subst (inst (.succ n))) := by
    have := hs.subst (((SubSound.id hn.ctx).cons hn.ty (by exact hn)).cons hC hr) hn.ctx
    change TmSound E Γ _ (C.atSucc.subst (inst₂ n (.natRec C z s n))) at this
    rwa [Ty.atSucc_inst₂] at this
  refine ⟨.succBeta hN hC.1 hz.1 hs.1 hn.1, .mk (TySound.id hr' ht).2 fun c e f => ?_⟩
  have hR := semRec_good hN hC hz hs f
  obtain ⟨k, hk, h⟩ := (hn.2 f).isNum
  have e₁ : lift (Map.id c).sub = .var := lift_var
  have e₂ : lift (lift (Map.id c).sub) = .var := by rw [e₁, lift_var]
  have ec : code E (.id (C.subst (inst (.succ n))) (.natRec C z s (.succ n))
      (s.subst (inst₂ n (.natRec C z s n)))) e = code E (.succBeta C z s n) e := by
    rw [code, code, sem_id, sem_succBeta]
    have h₁ := (hr'.2 f).code_eq
    rw [code, code, sem_natRec] at h₁
    dsimp only
    refine Code.id_congr ?_ rfl ?_ ?_ ?_
    · rw [code, ← h₁]; simp only [val, sem_succ]; rfl
    · exact Tm.subst_inst₂ _ _ _ _
    · rw [val, sem_natRec]; simp only [val, sem_succ]; rfl
    · rw [val, sem_inst₂ s (hn.2 f).res (hr.2 f).res, val_natRec, (hn.2 f).code_eq]
      simp only [RecursionVals.nextVal, RecursionVals.tm_start, semRec, Asg.res_id, hk, code,
        sem_nat, sem_natRec]
      rfl
  refine ⟨?_, ec.symm, fun c' ρ => ?_⟩
  · rw [ec, code, val, sem_succBeta, hk]
    have := hR.succPath_right h
    rw [RecursionVals.tm_start, RecursionVals.tm_start, RecursionVals.succTm,
      RecursionVals.next] at this
    rw [e₂, e₁, Map.subst_id, Exp.subst_var, Exp.subst_var] at this
    exact this
  · rw [val, val, sem_succBeta, sem_succBeta, semRec_res hz f, (hn.2 f).val_res, hk]
    have := hR.succPath_res h ρ
    rw [Exp.subst_subst] at this
    exact this

end Rec

end Values

end ComputationalPaths.DependentPath
