/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ExtLink

/-!
# Extensionality respects the values

The value of `fnExt A B f f' h` is a link between the values of `f` and `f'`.  It is built from its
values at the arguments: at each argument there is exactly one link that fits the value of `h`
(`ExtLink.lean`), and these links commute with restriction, so they form a right function over two
copies of the corners (`ExtData.spec_exists`).  This is the only such value
(`ExtData.spec_unique`), so extensionality respects the values (`TmSound.fnExt`),
with either of the two value rules.

The value rule `fnExtBeta` is a path between two paths.  As for the triangle rule, its value is
constant, because identity types are sets at the level of values (`TmSound.fnExtBeta`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

namespace Values

variable {E : EdgeVals S} {Γ : Ctx S} {A B : Ty S} {a f f' h : Tm S} {e : Asg c}

/-- The assignment with a new variable for an argument at a later stage. -/
noncomputable abbrev argAsg (E : EdgeVals S) (A : Ty S) (e : Asg c) (c' : Stage S) (ρ : Map c' c)
    (a : Tm S) (v : Value c') : Asg c' := (e.res ρ).cons a v ((code E A e).res ρ)

theorem argAsg_res (e : Asg c) {c'' : Stage S} (ρ : Map c' c) (a : Tm S) (v : Value c')
    (τ : Map c'' c') : (argAsg E A e c' ρ a v).res τ =
      argAsg E A e c'' (ρ.comp τ) (a.subst τ.sub) (v.res τ) := by
  rw [argAsg, argAsg, Asg.res_cons, Asg.res_res, Code.res_res]

/-- The value of `fnExt A B f f' h`, from its values at the arguments. -/
noncomputable def extValue (E : EdgeVals S) (A B : Ty S) (f f' h : Tm S) (e : Asg c) : Value c.sq :=
  .fn ((code E A e).res c.pr).ty.valShape ((B.subst (lift e.tm)).subst (lift c.pr.sub)).valShape
    fun c' τ a v w => (code E A e).Rt c' (c.pr.comp τ) a v ∧
      ∃ p, ExtLink E A B f f' h (argAsg E A e c' (c.pr.comp τ) a v) p ∧ w = p.res (Stage.mix τ)

namespace ExtData

variable (H : ExtData E Γ A B f f' h) (F : Fits E Γ e)
include H F

theorem pi_good : (Code.pi (code E A e) (B.subst (lift e.tm)) (sndCode E B (code E A e) e)).Good :=
  sig_good H.dom.2 H.cod.2 F

/-- Right values commute with restriction. -/
theorem right_res {z : Value c.sq} (R : ExtRight E A B f f' h e z) (ρ : Map c' c) :
    ExtRight E A B f f' h (e.res ρ) (z.res ρ.sq) := by
  have := ((TySound.id H.left H.right).2 F).good
  rw [show code E (.id _ _ _) e = _ from congrArg Prod.snd (sem_id E e _ _ _)] at this
  have := this.res_right R ρ
  rw [Value.res_path, Exp.subst_subst] at this
  rw [ExtRight, (H.pi.2 F).res, (H.left.2 F).val_res, (H.right.2 F).val_res]
  simp only [Code.res, Exp.subst_subst] at this
  exact this

/-- The link of a right value at an argument, as the value of a function over two copies. -/
theorem right_ap {z : Value c.sq} (R : ExtRight E A B f f' h e z) {ρ : Map c' c} {a : Tm S}
    {v : Value c'} (hv : (code E A e).Rt c' ρ a v) : z.App c'.sq ρ.sq a (v.res c'.pr)
      (extPt (argAsg E A e c' ρ a v) c'.sq c'.pr (f'.subst e.tm) (z.res ρ.sq)) := by
  obtain ⟨-, _, ez, rz, -⟩ := Code.right_id.1 (H.right_res F R ρ)
  obtain rfl := Value.path.inj ez
  rw [code_pi] at rz
  have hv' : (code E A (e.res ρ)).Rt c' (.id c') a v := by
    rw [(H.dom.2 F).res, Code.rt_res_id]; exact hv
  have := (Value.ap_spec rz ((H.dom.2 (F.at_res ρ)).good.res_right hv' c'.pr)).1
  rw [Value.app_res, Map.comp_id, Stage.sub_pr, Exp.subst_var] at this
  rw [extPt, Stage.sub_pr, Exp.subst_var]
  exact this

variable (hE : S.ExtBeta ∨ S.ExtRefl)
include hE

/-- The value is a right function, over two copies of the corners. -/
theorem value_right : ((code E (.pi A B) e).res c.pr).Rt c.sq (.id _) (f'.subst e.tm)
    (extValue E A B f f' h e) := by
  rw [code_pi]
  have hP := (H.pi_good F)
  refine Code.Good.fn_right (hP.res c.pr) ?_ (fun h => ?_) (fun {c' τ a v} hv => ?_)
    (fun h h' => ?_) (fun {c' c'' τ a v w} h τ' => ?_)
  · have := (H.right.1).subStable _ _ c.world.ok F.subOk
    rw [Map.subst_id, Code.ty_res, (H.dom.2 F).ty, Stage.sub_pr, lift_var, Exp.subst_var,
      Exp.subst_var]
    exact this
  · rw [Code.rt_res]; exact h.1
  · rw [Code.rt_res] at hv
    change (code E A e).Rt c' (c.pr.comp τ) a v at hv
    have G := F.arg H.dom.2 hv
    obtain ⟨p, L, r, -⟩ := H.link_exists G hE
    refine ⟨_, ⟨hv, p, L, rfl⟩, ?_⟩
    have := ((H.cod.2 G).good.res c'.pr).res_var r (ρ := Stage.mix τ) rfl
    rw [Code.res_res, Stage.pr_mix, Code.res_id] at this
    have et : (Exp.app f'.wk (.var 0)).subst (argAsg E A e c' (c.pr.comp τ) a v).tm =
        .app ((f'.subst e.tm).subst τ.sub) a :=
      congrArg (Exp.app · a) ((wk_subst_cons _ _ _).trans (Exp.subst_subst _ _ _).symm)
    rw [et] at this
    exact this
  · obtain ⟨hv, p, L, rfl⟩ := h
    obtain ⟨-, p', L', rfl⟩ := h'
    rw [H.link_unique (F.arg H.dom.2 hv) L L']
  · obtain ⟨hv, p, L, rfl⟩ := h
    refine ⟨hP.1.mono hv τ', p.res τ'.sq, ?_, ?_⟩
    · have := H.link_res (F.arg H.dom.2 hv) L τ'
      rwa [argAsg_res] at this
    · rw [Value.res_res, Value.res_res, ← Stage.mix_comp]

/-- The values of the built function. -/
theorem value_app {τ : Map c' c.sq} {a : Tm S} {v : Value c'} {p : Value c'.sq}
    (hv : (code E A e).Rt c' (c.pr.comp τ) a v)
    (L : ExtLink E A B f f' h (argAsg E A e c' (c.pr.comp τ) a v) p) :
    (extValue E A B f f' h e).App c' τ a v (p.res (Stage.mix τ)) := by
  have r := H.value_right F hE
  rw [code_pi] at r
  have hv' : ((code E A e).res c.pr).Rt c' ((Map.id c.sq).comp τ) a v := by
    rw [Code.rt_res]; exact hv
  obtain ⟨w, k, -⟩ := r.fn_exists hv'
  obtain ⟨-, p', L', rfl⟩ := (Value.app_fn.1 k).2.2
  rwa [H.link_unique (F.arg H.dom.2 hv) L L']

/-- The sides of the built function, at the arguments. -/
theorem value_side {t : Tm S} {x : Value c} (b : Bool)
    (hx : (code E (.pi A B) e).Rt c (.id c) t x) (ht : t = f'.subst e.tm)
    (k : ∀ {c' : Stage S} {ρ : Map c' c} {a : Tm S} {v : Value c'} {p : Value c'.sq},
      (code E A e).Rt c' ρ a v → ExtLink E A B f f' h (argAsg E A e c' ρ a v) p →
        p.res (c'.side b) = (x.res ρ).ap a v) :
    (extValue E A B f f' h e).res (c.side b) = x := by
  subst ht
  have r := ((H.pi.2 F).good.res c.pr).res_var (H.value_right F hE) (ρ := c.side b) rfl
  rw [Code.pr_side, code_pi] at r
  rw [code_pi] at hx
  refine r.fn_ext hx fun c' ρ a v w W => ?_
  obtain ⟨hv, p, L, rfl⟩ := (Value.app_fn.1 (Value.app_res.1 W)).2.2
  have e₁ : p.res (Stage.mix ((c.side b).comp ρ)) = (x.res ρ).ap a v := k hv L
  rw [e₁]
  have hP := H.pi_good F
  have := (Value.ap_spec (hP.res_right hx ρ) ((Code.rt_res_id _ ρ).2 hv)).1
  rwa [Value.app_res, Map.comp_id] at this

/-- **The built function satisfies the rule.** -/
theorem value_spec : ExtSpec E A B f f' h e (extValue E A B f f' h e) := by
  have hP := (H.pi.2 F).good
  have rf := (H.left.2 F).right
  have rf' := (H.right.2 F).right
  have hq : c.world.Has ((Exp.fnExt A B f f' h).subst e.tm)
      (.id (code E (.pi A B) e).ty (f.subst e.tm) (f'.subst e.tm)) := by
    rw [(H.pi.2 F).ty]; exact H.fnExt.subStable _ _ c.world.ok F.subOk
  have R : ExtRight E A B f f' h e (extValue E A B f f' h e) := by
    refine Code.right_id.2 ⟨hq, _, rfl, H.value_right F hE, ?_, ?_⟩
    · refine H.value_side F hE true rf' rfl fun {c' ρ a v p} hv L => ?_
      have G := F.arg H.dom.2 hv
      obtain ⟨p', L', -, -, s⟩ := H.link_exists G hE
      rw [H.link_unique G L L', s, ← (H.right.2 F).val_res]
      refine (congrArg Prod.fst (sem_app E _ _ _)).trans ?_
      simp only [val, sem_var]
      exact congrArg (fun x => Value.ap (Prod.fst x) a v) (sem_wk E f' _ _ _ _)
    · have := hP.move_spec hq rf
      rwa [← H.value_side F hE false (hP.move_right hq rf) rfl fun {c' ρ a v p} hv L => ?_] at this
      have G := F.arg H.dom.2 hv
      obtain ⟨p', L', -, s, -⟩ := H.link_exists G hE
      rw [H.link_unique G L L', s, ← hP.move_res hq rf ρ, ← (H.pi.2 F).res, ← (H.left.2 F).val_res]
      simp only [Exp.subst_subst _ e.tm, extPt, Value.res_id, Map.subst_id]
      rfl
  refine ⟨R, fun c' ρ a v hv => ?_⟩
  have G := F.arg H.dom.2 hv
  obtain ⟨p, L, -⟩ := H.link_exists G hE
  refine H.extAt_of_link G (H.right_res F R ρ) L ?_
  -- the value of the built function over two copies of the corners
  obtain ⟨-, _, ez, rz, -⟩ := Code.right_id.1 R
  obtain rfl := Value.path.inj ez
  rw [code_pi] at rz
  have L' := H.link_res G L c'.pr
  rw [argAsg_res, Stage.sub_pr, Exp.subst_var] at L'
  have hv' := (H.dom.2 F).good.mono_var hv (τ := c'.pr) rfl
  rw [← Stage.pr_comp] at L' hv'
  have := H.value_app F hE hv' L'
  rw [Value.res_res, show c'.pr.sq.comp (Stage.mix ρ.sq) = .id _ from Map.ext rfl rfl,
    Value.res_id] at this
  exact rz.fn_unique (H.right_ap F R hv) this

omit hE in
/-- **There is only one such value.** -/
theorem spec_unique {z z' : Value c.sq} (K : ExtSpec E A B f f' h e z)
    (K' : ExtSpec E A B f f' h e z') : z = z' := by
  obtain ⟨R, k⟩ := K
  obtain ⟨R', k'⟩ := K'
  obtain ⟨-, _, ez, r, -⟩ := Code.right_id.1 R
  obtain rfl := Value.path.inj ez
  obtain ⟨-, _, ez, r', -⟩ := Code.right_id.1 R'
  obtain rfl := Value.path.inj ez
  rw [code_pi] at r r'
  refine r.fn_ext r' fun c' τ a v w W => ?_
  have hv := r.fn_arg W
  rw [Code.rt_res] at hv
  change (code E A e).Rt c' (c.pr.comp τ) a v at hv
  have G := F.arg H.dom.2 hv
  -- both functions have their values at `τ` from the values over two copies
  have key : ∀ {z}, ExtRight E A B f f' h e z → z.App c' τ a v
      ((extPt (argAsg E A e c' (c.pr.comp τ) a v) c'.sq c'.pr (f'.subst e.tm)
        (z.res (c.pr.comp τ).sq)).res (Stage.mix τ)) := fun {z} R => by
    have := H.right_ap F R hv
    obtain ⟨-, _, ez, r, -⟩ := Code.right_id.1 R
    obtain rfl := Value.path.inj ez
    rw [code_pi] at r
    have := r.fn_var this (τ := Stage.mix τ) rfl
    rwa [Stage.sq_mix, Value.res_res, Stage.pr_mix, Value.res_id] at this
  have e₁ := H.extAt_unique G (H.right_res F R _) (H.right_res F R' _) (k _ _ _ _ hv)
    (k' _ _ _ _ hv)
  have e₂ : w = _ := r.fn_unique W (key R)
  rw [e₂]
  exact Eq.subst (motive := fun x => z'.App c' τ a v (x.res (Stage.mix τ))) e₁.symm (key R')

omit hE in
theorem spec_res {z : Value c.sq} (K : ExtSpec E A B f f' h e z) (ρ : Map c' c) :
    ExtSpec E A B f f' h (e.res ρ) (z.res ρ.sq) := by
  refine ⟨H.right_res F K.1 ρ, fun c'' τ a v hv => ?_⟩
  rw [(H.dom.2 F).res, Code.rt_res] at hv
  have := K.2 _ _ _ _ hv
  rwa [← Asg.res_res, ← Code.res_res, ← (H.dom.2 F).res, Stage.sq_comp, ← Value.res_res] at this

omit hE in
theorem val_fnExt {z : Value c.sq} (K : ExtSpec E A B f f' h e z) :
    val E (.fnExt A B f f' h) e = .path z := by
  refine (congrArg Prod.fst (sem_fnExt E e A B f f' h)).trans (Value.the_eq ⟨z, rfl, K⟩ ?_)
  rintro _ ⟨z', rfl, K'⟩
  rw [H.spec_unique F K K']

end ExtData

/-- **Extensionality respects the values.** -/
theorem TmSound.fnExt (H : ExtData E Γ A B f f' h) (hE : S.ExtBeta ∨ S.ExtRefl) :
    TmSound E Γ (.fnExt A B f f' h) (.id (.pi A B) f f') := by
  refine ⟨H.fnExt, .mk (.id H.left.2 H.right.2) fun c e F => ?_⟩
  have K := H.value_spec F hE
  rw [H.val_fnExt F K, show code E (.id _ _ _) e = _ from congrArg Prod.snd (sem_id E e _ _ _)]
  refine ⟨K.1, (congrArg Prod.snd (sem_fnExt E e A B f f' h) :), fun c' ρ => ?_⟩
  rw [H.val_fnExt (F.at_res ρ) (H.spec_res F K ρ), Value.res_path]

/-! ## The value rule -/

theorem extVal_inst (A B : Ty S) (f f' h a : Tm S) : (extVal A B f f' h).subst (inst a) =
    Tm.valueAt B f f' (.fnExt A B f f' h) a := by
  rw [← valueAt_var, Tm.valueAt_subst, wkUnder_lift_inst, Exp.wk_inst, Exp.wk_inst, Exp.wk_inst]
  rfl

theorem extTri_inst (A B : Ty S) (f f' h a : Tm S) : (extTri A B f f' h).subst (inst a) =
    .fnExtBeta A B f f' h a := by
  simp only [Exp.subst, wkUnder_lift_inst, Exp.wk_inst]; rfl

/-- The value of a path between functions at the newest variable, with its link to the value of
`h`. -/
theorem ExtData.val_extVal (H : ExtData E Γ A B f f' h) (hE : S.ExtBeta ∨ S.ExtRefl)
    {g : Asg c} (G : Fits E (A :: Γ) g) : ∃ t l, IsTri A B f f' h g t ∧
      IsBack (code E (.app h.wk (.var 0)) g)
      ((extVal A B f f' h).subst g.tm) ((Exp.app h.wk (.var 0)).subst g.tm)
      t (val E (.app h.wk (.var 0)) g) (val E (extVal A B f f' h) g) l := by
  have K := H.value_spec G.1 hE
  have hx := G.2.2.2
  rw [G.2.2.1] at hx
  have k := K.2 _ _ _ _ hx
  have eg : argAsg E A (g.ren Nat.succ) c (.id c) (g.tm 0) (g.val 0) = g := by
    rw [argAsg, Asg.res_id, Code.res_id, ← G.2.2.1]
    refine Asg.ext ?_ ?_ ?_ <;> · funext i; cases i <;> rfl
  change ExtAt E A B f f' h (argAsg E A (g.ren Nat.succ) c (.id c) (g.tm 0) (g.val 0)) _ at k
  rw [eg, show (Map.id c).sq = .id _ from rfl, Value.res_id] at k
  obtain ⟨t, ht, v, l, J, I⟩ := k
  have ez : val E (Exp.fnExt A B f f' h).wk g = .path (extValue E A B f f' h (g.ren Nat.succ)) :=
    (congrArg Prod.fst (sem_ren E _ _ _)).trans (H.val_fnExt G.1 K)
  have : val E (extVal A B f f' h) g = v := by
    refine (congrArg Prod.fst (sem_J E g _ _ _ _ _)).trans ?_
    rw [ez]
    exact jVal_eq (H.family_good G) (H.family_right G K.1) J
  rw [this]; exact ⟨t, l, ht, I⟩

/-- **The value rule respects the values.** -/
theorem TmSound.fnExtBeta (H : ExtData E Γ A B f f' h) (hE : S.ExtBeta) (ha : TmSound E Γ a A) :
    TmSound E Γ (.fnExtBeta A B f f' h a) (.id (.id (B.subst (inst a)) (.app f a) (.app f' a))
      (Tm.valueAt B f f' (.fnExt A B f f' h) a) (.app h a)) := by
  have hv : TmSound E (A :: Γ) (extVal A B f f' h)
      (.id B (.app f.wk (.var 0)) (.app f'.wk (.var 0))) :=
    .map H.left_wk (H.right.wk H.dom) ((TmSound.fnExt H (.inl hE)).wk H.dom) H.argApp
  have hs : SubSound E (A :: Γ) Γ (inst a) :=
    (SubSound.id ha.ctx).cons H.dom (by rwa [A.subst_var])
  have ht : TmSound E (A :: Γ) (extTri A B f f' h) (.id (.id B (.app f.wk (.var 0))
      (.app f'.wk (.var 0))) (extVal A B f f' h) (.app h.wk (.var 0))) := by
    refine ⟨H.extTri_typed hE, .mk (.id hv.2 H.path.2) fun c g G => ?_⟩
    have k := H.path.2 G
    have hQ := H.path_good G
    have hw := k.right
    have ty := k.ty.ty
    have ec := H.code_path G
    have hτ := (H.extTri_typed hE).subStable _ _ c.world.ok G.subOk
    obtain ⟨t, l, ht, b⟩ := H.val_extVal (.inl hE) G
    obtain ⟨-, rfl⟩ := ht.resolve_right fun k => k.1 hE
    rw [← k.code_eq] at hw ty
    have hτ' : c.world.Has ((extTri A B f f' h).subst g.tm)
        (.id (code E (.app h.wk (.var 0)) g).ty ((extVal A B f f' h).subst g.tm)
          ((Exp.app h.wk (.var 0)).subst g.tm)) := by rw [ty]; exact hτ
    obtain ⟨rv, hl, l₀, l₁⟩ := b.spec hQ.nice hτ' hw
    have m := hQ.move_spec hτ' rv
    rw [← l₀, show l.res (c.side false) = l.res (c.side true) by
      rw [ec] at hl hQ; exact hl.id_const hQ, l₁] at m
    have es := sem_fnExtBeta E g A.wk B.wkUnder f.wk f'.wk h.wk (.var 0)
    have ev : val E (extTri A B f f' h) g = _ := congrArg Prod.fst es
    refine ⟨?_, ?_, fun c' ρ => ?_⟩
    · rw [show code E (.id _ _ _) g = _ from congrArg Prod.snd (sem_id E _ _ _ _), ev]
      change (Code.id (code E _ g) _ _ _ _).Rt _ _ _ _
      rw [← k.code_eq]
      exact Code.right_id.2 ⟨hτ', _, rfl, hQ.res_var hw (ρ := c.pr) rfl, Value.pr_side _ _,
        (Value.pr_side _ _).symm ▸ m⟩
    · refine (congrArg Prod.snd es).trans
        (Eq.trans ?_ (congrArg Prod.snd (sem_id E _ _ _ _)).symm)
      exact Code.id_congr k.code_eq (congrArg (Exp.subst · g.tm) (valueAt_var A B f f' h)) rfl
        (congrArg (val E · g) (valueAt_var A B f f' h)) rfl
    · rw [ev, val, sem_fnExtBeta, k.val_res ρ]
      refine Eq.trans (congrArg Value.path ?_)
        (Value.res_path ((val E (.app h.wk (.var 0)) g).res c.pr) ρ).symm
      rw [Value.res_res, Value.res_res, Stage.pr_comp]
  have := ht.subst hs ha.ctx
  rw [extTri_inst] at this
  simp only [Exp.subst] at this
  rw [extVal_inst] at this
  simp only [Exp.wk_inst] at this
  exact this

end Values

end ComputationalPaths.DependentPath
