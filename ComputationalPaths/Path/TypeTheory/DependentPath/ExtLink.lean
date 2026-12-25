/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.EndLinks
import ComputationalPaths.Path.TypeTheory.DependentPath.FunctionSound
import ComputationalPaths.Path.TypeTheory.DependentPath.EtaSound

/-!
# The link of extensionality at one argument

Let `h x` be a path from `f x` to `f' x` for each `x : A`.  The value of `fnExt A B f f' h` is a
link between the values of `f` and `f'`.  At each argument its value has to be a link that belongs
to the value of `h x`, because of the value rule `fnExtBeta`.  Here this link is given by a property
(`ExtLink`).  There is exactly one, it has the right sides, and it commutes with restriction.
`ExtSound.lean` puts these links together.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

namespace Values

variable {E : EdgeVals S} {Γ : Ctx S} {A B : Ty S} {a f f' h : Tm S} {e g : Asg c}

/-- The value of the path `fnExt A B f f' h` at the newest variable. -/
abbrev extVal (A B : Ty S) (f f' h : Tm S) : Tm S :=
  Tm.map B Tm.argApp f.wk f'.wk (Exp.fnExt A B f f' h).wk

/-- The type of `h`. -/
abbrev extTy (A B : Ty S) (f f' : Tm S) : Ty S :=
  .pi A (.id B (.app f.wk (.var 0)) (.app f'.wk (.var 0)))

theorem valueAt_var (A B : Ty S) (f f' h : Tm S) :
    Tm.valueAt B.wkUnder f.wk f'.wk (Exp.fnExt A B f f' h).wk (.var 0) = extVal A B f f' h := by
  rw [Tm.valueAt, Exp.wkUnder, wkUnder_inst_zero]; rfl

/-- The family of the path induction in `extVal`. -/
noncomputable abbrev extFamily (E : EdgeVals S) (B : Ty S) (f : Tm S) (g : Asg c) : Family c :=
  semFamily E (Tm.mapMot B Tm.argApp f.wk) f.wk g

/-- The value of a function at the newest variable. -/
noncomputable def extPt (g : Asg c) (c' : Stage S) (ρ : Map c' c) (_ : Tm S) (v : Value c') :
    Value c' := v.ap ((g.tm 0).subst ρ.sub) ((g.val 0).res ρ)

theorem code_pi (A B : Ty S) (e : Asg c) : code E (.pi A B) e =
    .pi (code E A e) (B.subst (lift e.tm)) (sndCode E B (code E A e) e) :=
  congrArg Prod.snd (sem_pi E e A B)

/-- `p` is the link at the newest variable that belongs to the value of `h`. -/
def ExtLink (E : EdgeVals S) (A B : Ty S) (f f' h : Tm S) (g : Asg c) (p : Value c.sq) : Prop :=
  ∃ (v l : Value c.sq), IsBack (code E (.app h.wk (.var 0)) g) ((extVal A B f f' h).subst g.tm)
      ((Exp.app h.wk (.var 0)).subst g.tm) ((extTri A B f f' h).subst g.tm)
      (val E (.app h.wk (.var 0)) g) (.path v) l ∧
    EndLink (extFamily E B f g) (code E B g) ((Exp.app f'.wk (.var 0)).subst g.tm)
      ((Exp.refl (.app f.wk (.var 0))).subst g.tm) (val E (.refl (.app f.wk (.var 0))) g)
      (f'.wk.subst g.tm) ((Exp.fnExt A B f f' h).wk.subst g.tm) v p

theorem TmSound.app_var (hF : S.Functions) (hA : TySound E Γ A) (hB : TySound E (A :: Γ) B)
    (hf : TmSound E Γ f (.pi A B)) : TmSound E (A :: Γ) (.app f.wk (.var 0)) B := by
  have := TmSound.app hF (hA.wk hA) (hB.wkUnder hA hA) (hf.wk hA) (.var_zero hA)
  rwa [Exp.wkUnder, wkUnder_inst_zero] at this

/-- What extensionality is applied to. -/
structure ExtData (E : EdgeVals S) (Γ : Ctx S) (A B : Ty S) (f f' h : Tm S) : Prop where
  /-- The calculus has functions. -/
  functions : S.Functions
  /-- The type of the arguments. -/
  dom : TySound E Γ A
  /-- The type of the values. -/
  cod : TySound E (A :: Γ) B
  /-- The first function. -/
  left : TmSound E Γ f (.pi A B)
  /-- The second function. -/
  right : TmSound E Γ f' (.pi A B)
  /-- The paths between the values. -/
  paths : TmSound E Γ h (extTy A B f f')

namespace ExtData

variable (H : ExtData E Γ A B f f' h)
include H

theorem pi : TySound E Γ (.pi A B) := .pi H.functions H.dom H.cod

theorem start : TmSound E (A :: Γ) (.app f.wk (.var 0)) B :=
  .app_var H.functions H.dom H.cod H.left

theorem «end» : TmSound E (A :: Γ) (.app f'.wk (.var 0)) B :=
  .app_var H.functions H.dom H.cod H.right

theorem path : TmSound E (A :: Γ) (.app h.wk (.var 0))
    (.id B (.app f.wk (.var 0)) (.app f'.wk (.var 0))) :=
  .app_var H.functions H.dom (.id H.start H.end) H.paths

theorem fnExt : Derivable X.rel (.tm Γ (.fnExt A B f f' h) (.id (.pi A B) f f')) :=
  .fnExt H.functions H.dom.1 H.cod.1 H.left.1 H.right.1 H.paths.1

theorem left_wk : TmSound E (A :: Γ) f.wk (Exp.pi A B).wk := H.left.wk H.dom

theorem argApp : TmSound E (pathCtx (A :: Γ) (Exp.pi A B).wk f.wk) Tm.argApp B.wk.wk := by
  have hP := H.pi.wk H.dom
  have hA₁ := H.dom.wk H.dom
  have hp := H.left_wk.pathTy
  have h₁ := (H.cod.wkUnder H.dom H.dom).wkUnder (P := (Exp.pi A B).wk) hA₁ hP
  have h₂ := h₁.wkUnder (P := .id (Exp.pi A B).wk.wk f.wk.wk (.var 0)) (hA₁.wk hP) hp
  have := TmSound.app H.functions ((hA₁.wk hP).wk hp) h₂ H.left_wk.endVar
    ((TmSound.var_zero H.dom).wk₂ H.left_wk)
  rw [Exp.wk, Exp.wk, wkUnder_inst, wkUnder_inst, Exp.wkUnder, wkUnder_inst_zero] at this
  exact this

theorem parts : TySound E (pathCtx (A :: Γ) (Exp.pi A B).wk f.wk) (Tm.mapMot B Tm.argApp f.wk) ∧
    TmSound E (A :: Γ) (.refl (.app f.wk (.var 0)))
      ((Tm.mapMot B Tm.argApp f.wk).subst (inst₂ f.wk (.refl f.wk))) :=
  TmSound.map_parts H.left_wk H.argApp

theorem extVal_typed : Derivable X.rel (.tm (A :: Γ) (extVal A B f f' h)
    (.id B (.app f.wk (.var 0)) (.app f'.wk (.var 0)))) := by
  have hc := H.dom.ctx.cons H.dom.1
  have := Derivable.valueAt H.functions hc (H.dom.wk H.dom).1 (H.cod.wkUnder H.dom H.dom).1
    H.left_wk.1 (H.right.wk H.dom).1 (TmSound.var_zero H.dom).1 (H.fnExt.wk_tm hc)
  rwa [valueAt_var, Exp.wkUnder, wkUnder_inst_zero] at this

theorem extTri_typed (hE : S.ExtBeta) : Derivable X.rel (.tm (A :: Γ) (extTri A B f f' h)
    (.id (.id B (.app f.wk (.var 0)) (.app f'.wk (.var 0))) (extVal A B f f' h)
      (.app h.wk (.var 0)))) := by
  have hc := H.dom.ctx.cons H.dom.1
  have hv := H.extVal_typed
  rw [← valueAt_var] at hv
  have hp := H.paths.1.wk_tm hc
  have e₁ : (extTy A B f f').wk = .pi A.wk (.id B.wkUnder (.app f.wk.wk (.var 0))
      (.app f'.wk.wk (.var 0))) := by
    have w : ∀ t : Tm S, t.wk.ren (liftRen Nat.succ) = t.wk.wk := fun t => by
      rw [Exp.wk, Exp.wk, Exp.ren_ren, Exp.ren_ren]; rfl
    change Exp.pi _ (.id _ (.app (f.wk.ren _) _) (.app (f'.wk.ren _) _)) = _
    rw [w, w]; rfl
  rw [e₁] at hp
  have := Derivable.fnExtBeta H.functions hE (H.dom.wk H.dom).1 (H.cod.wkUnder H.dom H.dom).1
    H.left_wk.1 (H.right.wk H.dom).1 hp (TmSound.var_zero H.dom).1 (by
      rw [Exp.wkUnder, wkUnder_inst_zero]; exact hv)
    (by rw [Exp.wkUnder, wkUnder_inst_zero]; exact H.path.1)
  rw [Exp.wkUnder, wkUnder_inst_zero] at this
  rw [← valueAt_var]
  exact this

section At

variable (F : Fits E (A :: Γ) g)
include F

theorem family_good : (extFamily E B f g).Good :=
  semFamily_good H.left_wk.2 H.parts.1.2 F H.left_wk.1 H.parts.1.1

theorem family_code : (extFamily E B f g).code = code E (.pi A B) (g.ren Nat.succ) := by
  refine (H.left_wk.2 F).code_eq.trans ?_
  exact congrArg Prod.snd (sem_ren E (.pi A B) Nat.succ g)

omit H F in
theorem family_val : (extFamily E B f g).val = val E f (g.ren Nat.succ) :=
  congrArg Prod.fst (sem_ren E f Nat.succ g)

theorem code_path : code E (.app h.wk (.var 0)) g =
    .id (code E B g) ((Exp.app f.wk (.var 0)).subst g.tm) ((Exp.app f'.wk (.var 0)).subst g.tm)
      (val E (.app f.wk (.var 0)) g) (val E (.app f'.wk (.var 0)) g) :=
  (H.path.2 F).code_eq.trans (congrArg Prod.snd (sem_id E g _ _ _))

theorem path_good : (code E (.app h.wk (.var 0)) g).Good := by
  rw [(H.path.2 F).code_eq]; exact (H.path.2 F).ty.good

/-- The value of a function at the argument of the assignment. -/
theorem at_point {ρ : Map c' c} {y : Tm S} {vy : Value c'}
    (hy : (extFamily E B f g).code.Rt c' ρ y vy) :
    vy.App c' (.id c') ((g.tm 0).subst ρ.sub) ((g.val 0).res ρ) (extPt g c' ρ y vy) ∧
    ∀ {c'' : Stage S} (τ : Map c'' c'), extPt g c'' (ρ.comp τ) (y.subst τ.sub) (vy.res τ) =
      (extPt g c' ρ y vy).res τ := by
  have hP := (H.pi.2 F.1).good
  rw [H.family_code F, code_pi] at hy
  rw [code_pi] at hP
  have hx := F.2.2.2
  rw [F.2.2.1] at hx
  have r := (Code.rt_res_id _ ρ).2 hy
  have a := hP.1.res_right hx ρ
  refine ⟨(Value.ap_spec r a).1, fun τ => ?_⟩
  refine Eq.trans ?_ (Value.ap_res r a (hP.res ρ) τ)
  rw [extPt, Exp.subst_subst, Value.res_res]; rfl

theorem family_id : IsIdFamily (extFamily E B f g) (code E B g)
    ((Exp.app f.wk (.var 0)).subst g.tm) (Tm.argApp.subst (lift (lift g.tm)))
      (val E (.app f.wk (.var 0)) g) (extPt g) := by
  refine ⟨(H.cod.2 F).good, fun {c' ρ y q vy vq} K => ?_⟩
  have w : ∀ {k} (t : Exp S k) {y q : Tm S} {vy vq : Value c'} {T T' : Code c'},
      sem E t.wk.wk (((g.res ρ).cons y vy T).cons q vq T') = sem E t (g.res ρ) := fun t => by
    intros; rw [sem_wk, sem_wk]
  refine (congrArg Prod.snd (sem_id E _ _ _ _)).trans (Code.id_congr ?_ ?_ ?_ ?_ ?_)
  · exact (congrArg Prod.snd (w B)).trans ((H.cod.2 F).res ρ)
  · refine (wk_subst_cons _ _ _).trans ((wk_subst_cons _ _ _).trans ?_)
    exact (Exp.subst_subst (.app f.wk (.var 0)) _ _).symm
  · rw [Exp.subst_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | _ | i)
    · rfl
    · rfl
    · exact ((wk_subst_cons _ _ _).trans (wk_subst_cons _ _ _)).symm
  · exact (congrArg Prod.fst (w (.app f.wk (.var 0)))).trans ((H.start.2 F).val_res ρ)
  · refine (congrArg Prod.fst (sem_app E _ _ _)).trans ?_
    simp only [val, sem_var]; rfl

omit H F in
theorem argApp_end (g : Asg c) (f' q : Tm S) :
    (Tm.argApp.subst (lift (lift g.tm))).subst (inst₂ (f'.wk.subst g.tm) q) =
      (Exp.app f'.wk (.var 0)).subst g.tm :=
  congrArg (Exp.app (f'.wk.subst g.tm)) (Exp.wk_wk_inst₂ (g.tm 0) _ _)

/-- **There is a link of extensionality at each argument.**  It goes from the value of the moved
function `f` to the value of `f'`. -/
theorem link_exists (hE : S.ExtBeta) : ∃ p, ExtLink E A B f f' h g p ∧
    ((code E B g).res c.pr).Rt _ (.id _) ((Exp.app f'.wk (.var 0)).subst g.tm) p ∧
    p.res (c.side false) = extPt g c (.id c) (f'.wk.subst g.tm)
      ((code E (.pi A B) (g.ren Nat.succ)).move (f.subst (g.ren Nat.succ).tm)
        (f'.subst (g.ren Nat.succ).tm) ((Exp.fnExt A B f f' h).subst (g.ren Nat.succ).tm)
          (val E f (g.ren Nat.succ))) ∧
    p.res (c.side true) = val E (.app f'.wk (.var 0)) g := by
  have hD := H.family_good F
  have K := H.family_id F
  have ec := H.code_path F
  have hQ := H.path_good F
  have rβ := (H.path.2 F).right
  rw [← (H.path.2 F).code_eq] at rβ
  have hτ := (H.extTri_typed hE).subStable _ _ c.world.ok F.subOk
  have hτ' : c.world.Has ((extTri A B f f' h).subst g.tm) (.id (code E (.app h.wk (.var 0)) g).ty
      ((extVal A B f f' h).subst g.tm) ((Exp.app h.wk (.var 0)).subst g.tm)) := by
    rw [(H.path.2 F).code_eq, (H.path.2 F).ty.ty]; exact hτ
  obtain ⟨w, l, I, rw', -⟩ := IsBack.exists hQ.nice hτ' rβ
  rw [ec] at rw'
  obtain ⟨-, v, rfl, -⟩ := Code.right_id.1 rw'
  have st := start_ok H.left_wk.2 H.parts.2.2 F
  have hq := (H.fnExt.wk_tm (H.dom.ctx.cons H.dom.1)).subStable _ _ c.world.ok F.subOk
  have hq' : c.world.Has ((Exp.fnExt A B f f' h).wk.subst g.tm) (.id (extFamily E B f g).ty
      (extFamily E B f g).pt (f'.wk.subst g.tm)) := by
    rw [← hD.ty, H.family_code F, (H.pi.2 F.1).ty]
    have e : (Exp.pi A B).wk.subst g.tm = (Exp.pi A B).subst (g.ren Nat.succ).tm :=
      Exp.subst_ren _ _ _
    rw [← e]; exact hq
  rw [← argApp_end g f' ((Exp.fnExt A B f f' h).wk.subst g.tm)] at rw'
  obtain ⟨p, L, r, s₀, s₁⟩ := EndLink.exists hD K (hD.start_has st) st hq'
    (fun hy _ τ => (H.at_point F hy).2 τ) rw'
  rw [argApp_end] at L r
  refine ⟨p, ⟨v, l, I, L⟩, r, ?_, s₁⟩
  rw [s₀, H.family_code F, family_val]
  have e : ∀ t : Tm S, t.wk.subst g.tm = t.subst (g.ren Nat.succ).tm := fun t =>
    Exp.subst_ren _ _ _
  rw [← e, ← e, ← e]; rfl

theorem link_unique {p p' : Value c.sq} (L : ExtLink E A B f f' h g p)
    (L' : ExtLink E A B f f' h g p') : p = p' := by
  obtain ⟨v, l, I, L⟩ := L
  obtain ⟨v', l', I', L'⟩ := L'
  obtain ⟨e, -⟩ := I.unique (H.path_good F).nice I'
  obtain rfl := Value.path.inj e
  exact L.unique (H.family_good F) (H.cod.2 F).good L'

theorem link_res {p : Value c.sq} (L : ExtLink E A B f f' h g p) (ρ : Map c' c) :
    ExtLink E A B f f' h (g.res ρ) (p.res ρ.sq) := by
  obtain ⟨v, l, I, L⟩ := L
  refine ⟨v.res ρ.sq, l.res ρ.sq, ?_, ?_⟩
  · have := I.res (H.path_good F).nice ρ
    rw [Value.res_path, Exp.subst_subst _ g.tm, Exp.subst_subst _ g.tm, Exp.subst_subst _ g.tm]
      at this
    rw [(H.path.2 F).val_res, show code E _ (g.res ρ) = _ from
      congrArg Prod.snd ((H.path.2 F).res ρ)]
    exact this
  · have := L.res (H.family_good F) (H.cod.2 F).good ρ
    rw [Exp.subst_subst _ g.tm, Exp.subst_subst _ g.tm, Exp.subst_subst _ g.tm,
      Exp.subst_subst _ g.tm] at this
    rw [extFamily, semFamily_res H.left_wk.2 F ρ, (H.cod.2 F).res, (H.parts.2.2 F).val_res]
    exact this

/-- The value `z` is right for the path `fnExt A B f f' h`, at the assignment without the newest
variable. -/
def _root_.ComputationalPaths.DependentPath.Values.ExtRight (E : EdgeVals S) (A B : Ty S)
    (f f' h : Tm S) (e : Asg c) (z : Value c.sq) : Prop :=
  (Code.id (code E (.pi A B) e) (f.subst e.tm) (f'.subst e.tm) (val E f e) (val E f' e)).Rt c
      (.id c) ((Exp.fnExt A B f f' h).subst e.tm) (.path z)

theorem family_right {z : Value c.sq} (hz : ExtRight E A B f f' h (g.ren Nat.succ) z) :
    (Code.id (extFamily E B f g).code (extFamily E B f g).pt (f'.wk.subst g.tm)
      (extFamily E B f g).val (val E f' (g.ren Nat.succ))).Rt c (.id c)
        ((Exp.fnExt A B f f' h).wk.subst g.tm) (.path z) := by
  have e : ∀ t : Tm S, t.wk.subst g.tm = t.subst (g.ren Nat.succ).tm := fun t =>
    Exp.subst_ren _ _ _
  rw [H.family_code F, family_val, e, e, show (extFamily E B f g).pt = _ from e f]
  exact hz

/-- A right value with the link at the argument satisfies the rule. -/
theorem extAt_of_link (hE : S.ExtBeta) {z p : Value c.sq}
    (hz : ExtRight E A B f f' h (g.ren Nat.succ) z) (L : ExtLink E A B f f' h g p)
    (ez : extPt g c.sq c.pr (f'.wk.subst g.tm) z = p) : ExtAt E A B f f' h g z := by
  obtain ⟨v, l, I, L⟩ := L
  have hQ := H.path_good F
  have rβ := (H.path.2 F).right
  rw [← (H.path.2 F).code_eq] at rβ
  have hτ := (H.extTri_typed hE).subStable _ _ c.world.ok F.subOk
  have hτ' : c.world.Has ((extTri A B f f' h).subst g.tm) (.id (code E (.app h.wk (.var 0)) g).ty
      ((extVal A B f f' h).subst g.tm) ((Exp.app h.wk (.var 0)).subst g.tm)) := by
    rw [(H.path.2 F).code_eq, (H.path.2 F).ty.ty]; exact hτ
  have r := (I.spec hQ.nice hτ' rβ).1
  rw [H.code_path F] at r
  rw [← argApp_end g f' ((Exp.fnExt A B f f' h).wk.subst g.tm)] at r L
  exact ⟨.path v, l, EndLink.induction (H.family_good F) (H.family_id F) r L
    (H.family_right F hz) ez, I⟩

/-- Two right values that satisfy the rule have the same link at the argument. -/
theorem extAt_unique {z z' : Value c.sq}
    (hz : ExtRight E A B f f' h (g.ren Nat.succ) z)
    (hz' : ExtRight E A B f f' h (g.ren Nat.succ) z') (L : ExtAt E A B f f' h g z)
    (L' : ExtAt E A B f f' h g z') :
    extPt g c.sq c.pr (f'.wk.subst g.tm) z = extPt g c.sq c.pr (f'.wk.subst g.tm) z' := by
  obtain ⟨v, l, J, I⟩ := L
  obtain ⟨v', l', J', I'⟩ := L'
  obtain ⟨rfl, -⟩ := I.unique (H.path_good F).nice I'
  exact (H.family_id F).unique (H.family_good F) (H.family_right F hz) (H.family_right F hz') J J'

end At

end ExtData

end Values

end ComputationalPaths.DependentPath
