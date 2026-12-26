/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ConstantLinks
import ComputationalPaths.Path.TypeTheory.DependentPath.ExpansionPath
import ComputationalPaths.Path.TypeTheory.DependentPath.ExtReflSound

/-!
# The expansion path of extensionality respects the values

The step `fnExtEta` goes from `fnExt` of the values of `p` to `p`.  It respects the values if the
value of its start, moved along it, is the value of `p` (`EtaData.move_start`).  Moved back along
the step, the value of `p` has the property that characterises the value of `fnExt`: at each
argument it moves along `fnExtBeta` to the value of the family.  The rule `fnExtTriangle` shows
this, because it says that the step `fnExtEta`, at an argument, is `fnExtBeta` followed by the
computation of the family.

So both rules respect the values (`TmSound.fnExtEta`, `TmSound.fnExtTriangle`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

namespace Values

variable {E : EdgeVals S} {Γ : Ctx S} {A B : Ty S} {a f f' p : Tm S} {e g : Asg c}

theorem semFamily_wk' (E : EdgeVals S) (C : Ty S) (a : Tm S) (e : Asg c) (t : Tm S) (x : Value c)
    (T : Code c) : semFamily E (C.ren (liftRen (liftRen Nat.succ))) a.wk (e.cons t x T) =
      semFamily E C a e := by
  have := (sem_act (ren_acts E) C).family (ren_acts E) (sem_act (ren_acts E) a)
    (e := e.cons t x T) (e' := e) ⟨Nat.succ, rfl, rfl⟩
  rw [← this, Exp.wk, Exp.ren_eq_subst, Exp.ren_eq_subst, ← Exp.lift_var_comp,
    ← Exp.lift_var_comp]

/-- The value at the newest variable but one of a path between `f` and `f'` that is the newest
variable. -/
abbrev valueTwo (B : Ty S) (f f' : Tm S) : Tm S :=
  Tm.valueAt B.wkUnder.wkUnder f.wk.wk f'.wk.wk (.var 0) (.var 1)

theorem valueTwo_eq (B : Ty S) (f f' : Tm S) : valueTwo B f f' =
    .J ((Tm.mapMot B Tm.argApp f.wk).ren (liftRen (liftRen Nat.succ))) f.wk.wk
      (Exp.refl (.app f.wk (.var 0))).wk f'.wk.wk (.var 0) := by
  have w : ∀ {k : Kind} (t : Exp S k), t.wk.wk.ren (liftRen (liftRen Nat.succ)) = t.wk.wk.wk := by
    intro k t; simp only [Exp.wk, Exp.ren_ren]; rfl
  have e₁ : Tm.argApp.ren (liftRen (liftRen Nat.succ)) = .app (.var 1) (Exp.var 1 : Tm S).wk.wk :=
    rfl
  have e₂ : ((Tm.argApp : Tm S).subst (inst₂ f.wk (.refl f.wk))).wk =
      (Exp.app (.var 1) (Exp.var 1 : Tm S).wk.wk).subst (inst₂ f.wk.wk (.refl f.wk.wk)) := rfl
  have e₃ : (Exp.refl (.app f.wk (.var 0))).wk =
      .refl ((Exp.app (.var 1) (Exp.var 1 : Tm S).wk.wk).subst (inst₂ f.wk.wk (.refl f.wk.wk))) :=
    rfl
  rw [valueTwo, Tm.valueAt, wkUnder_end, Tm.map, Tm.mapMot, e₃, ← e₂, ← e₁]
  simp only [Exp.ren, w]

theorem valueTwo_subst (B : Ty S) (f f' q : Tm S) (σ : Nat → Tm S) :
    (valueTwo B f f').subst (cons (q.subst σ) σ) =
      (Tm.valueAt B.wkUnder f.wk f'.wk q (.var 0)).subst σ := by
  have w : B.wkUnder.wkUnder.subst (lift (cons (q.subst σ) σ)) = B.wkUnder.subst (lift σ) := by
    rw [Exp.wkUnder, Exp.subst_ren]
    exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
  rw [valueTwo, Tm.valueAt_subst, Tm.valueAt_subst, w, wk_subst_cons, wk_subst_cons]
  rfl

theorem valueTwo_inst (B : Ty S) (f f' q : Tm S) :
    (valueTwo B f f').subst (inst q) = Tm.valueAt B.wkUnder f.wk f'.wk q (.var 0) := by
  have := valueTwo_subst B f f' q .var
  rwa [Exp.subst_var, Exp.subst_var] at this

theorem val_valueTwo (E : EdgeVals S) (B : Ty S) (f f' b : Tm S) (g : Asg c) (z : Value c.sq)
    (T : Code c) : val E (valueTwo B f f') (g.cons b (.path z) T) = jVal (extFamily E B f g)
      ((Exp.refl (.app f.wk (.var 0))).subst g.tm) (val E (.refl (.app f.wk (.var 0))) g)
      (f'.wk.subst g.tm) b z := by
  have w : ∀ t : Tm S, val E t.wk (g.cons b (.path z) T) = val E t g := fun t =>
    congrArg Prod.fst (sem_wk E t g _ _ _)
  have s : ∀ t : Tm S, t.wk.subst (g.cons b (.path z) T).tm = t.subst g.tm := fun t =>
    wk_subst_cons _ _ _
  have e₀ : (val E (.var 0) (g.cons b (.path z) T)).link = z := by rw [val, sem_var]; rfl
  rw [valueTwo_eq]
  refine (congrArg Prod.fst (sem_J E _ _ _ _ _ _)).trans ?_
  dsimp only
  rw [semFamily_wk', s, s, e₀]
  exact congrArg (fun x => jVal (extFamily E B f g) _ x _ b z) (w _)

/-- What the rules for the expansion path are applied to. -/
structure EtaData (E : EdgeVals S) (Γ : Ctx S) (A B : Ty S) (f f' p : Tm S) : Prop where
  /-- The calculus has functions. -/
  functions : S.Functions
  /-- It has the value rule. -/
  beta : S.ExtBeta
  /-- It has the expansion path. -/
  eta : S.ExtEta
  /-- It has the triangle rule for the two paths. -/
  triangle : S.ExtTriangle
  /-- The type of the arguments. -/
  dom : TySound E Γ A
  /-- The type of the values. -/
  cod : TySound E (A :: Γ) B
  /-- The path between the two functions. -/
  path : TmSound E Γ p (.id (.pi A B) f f')
  /-- The first function. -/
  left : TmSound E Γ f (.pi A B)
  /-- The second function. -/
  right : TmSound E Γ f' (.pi A B)

namespace EtaData

variable (H : EtaData E Γ A B f f' p)
include H

/-- The value of the path at the newest variable. -/
theorem valueVar : TmSound E (A :: Γ) (Tm.valueVar B f f' p) (Ty.valuePath B f f') := by
  have := TmSound.valueAt H.functions (H.dom.wk H.dom) (H.cod.wkUnder H.dom H.dom)
    (H.left.wk H.dom) (.var_zero H.dom) (H.right.wk H.dom) (H.path.wk H.dom)
  rwa [Ty.pathsAt, Exp.wkUnder, wkUnder_inst_zero] at this

/-- The values of the path are a family that extensionality applies to. -/
theorem ext : ExtData E Γ A B f f' (Tm.values A B f f' p) where
  functions := H.functions
  dom := H.dom
  cod := H.cod
  left := H.left
  right := H.right
  paths := .lam H.functions H.dom H.valueVar.ty H.valueVar

/-- The step is typed. -/
theorem typed : Derivable X.rel (.tm Γ (.fnExtEta A B f f' p) (.id (.id (.pi A B) f f')
    (.fnExt A B f f' (Tm.values A B f f' p)) p)) :=
  .fnExtEta H.functions H.beta H.eta H.dom.1 H.cod.1 H.left.1 H.right.1 H.path.1 H.valueVar.1

/-- The value at the newest variable but one, of the newest variable. -/
theorem two : TmSound E ((Exp.id (.pi A B) f f').wk :: A :: Γ)
    (valueTwo B f f')
      (Ty.valuePath B f f').wk := by
  have hP := H.path.ty
  have hP' := hP.wk H.dom
  have := TmSound.valueAt H.functions ((H.dom.wk H.dom).wk hP')
    ((H.cod.wkUnder H.dom H.dom).wkUnder (H.dom.wk H.dom) hP') ((H.left.wk H.dom).wk hP')
    (.var_one H.dom hP') ((H.right.wk H.dom).wk hP') (.var_zero hP')
  rw [Ty.pathsAt, Exp.wkUnder, Exp.wkUnder, wkUnder_end] at this
  exact this

/-- The computation of the family of the values, at the newest variable. -/
theorem lamBeta : TmSound E (A :: Γ) (.lamBeta ((Tm.valueVar B f f' p).ren (liftRen Nat.succ))
    (.var 0)) (.id (Ty.valuePath B f f') (.app (Tm.values A B f f' p).wk (.var 0))
      (Tm.valueVar B f f' p)) := by
  have hA := H.dom.wk H.dom
  have hs : SubSound E (A :: Γ) (A.wk :: A :: Γ) (lift fun i => .var (i + 1)) :=
    (((SubSound.id H.dom.ctx).wk H.dom).wk hA).cons H.dom
      (cast (congrArg (TmSound E _ _) (by
        simp only [Exp.wk, Exp.ren_ren, Exp.ren]; exact Exp.ren_eq_subst A _))
        (TmSound.var_zero hA))
  have hv := H.valueVar.subst hs (hA.ctx.cons hA.1)
  have e : ∀ {k' : Kind} (t : Exp S k'), t.subst (lift fun i => .var (i + 1)) =
      t.ren (liftRen Nat.succ) := fun t => by
    rw [Exp.ren_eq_subst, ← Exp.lift_var_comp]
  rw [e, e] at hv
  have := TmSound.lamBeta H.functions hA hv.ty hv (.var_zero H.dom)
  rw [wkUnder_inst_zero, wkUnder_inst_zero] at this
  exact this

/-- The triangle rule at the newest variable is typed. -/
theorem triangle_typed : Derivable X.rel (.tm (A :: Γ)
    (.fnExtTriangle A.wk B.wkUnder f.wk f'.wk p.wk (.var 0))
    (.id (.id (Ty.valuePath B f f') (extVal A B f f' (Tm.values A B f f' p))
        (Tm.valueVar B f f' p)) (Tm.extEta A.wk B.wkUnder f.wk f'.wk p.wk (.var 0))
      (Tm.trans (Ty.valuePath B f f') (extVal A B f f' (Tm.values A B f f' p))
        (.app (Tm.values A B f f' p).wk (.var 0)) (Tm.valueVar B f f' p)
        (extTri A B f f' (Tm.values A B f f' p))
        (.lamBeta ((Tm.valueVar B f f' p).ren (liftRen Nat.succ)) (.var 0))))) := by
  let Δ : World S X.rel := ⟨A :: Γ, H.ext.left_wk.ctx⟩
  have hp : Δ.Has p.wk (.id (.pi A.wk B.wkUnder) f.wk f'.wk) := (H.path.wk H.dom).1
  have hx : Δ.Has (.var 0) A.wk := (TmSound.var_zero H.dom).1
  have := Derivable.fnExtTriangle H.functions H.beta H.eta H.triangle (H.dom.wk H.dom).1
    (H.cod.wkUnder H.dom H.dom).1 (H.left.wk H.dom).1 (H.right.wk H.dom).1 hp hx
    (hp.extEta H.beta H.eta hx) (hp.extEtaBeta H.beta hx)
  have hv : (Tm.values A B f f' p).wk = Tm.values A.wk B.wkUnder f.wk f'.wk p.wk :=
    Tm.values_ren ..
  have hv' : (Tm.valueVar B f f' p).ren (liftRen Nat.succ) =
      Tm.valueVar B.wkUnder f.wk f'.wk p.wk := by
    injection hv
  rw [Tm.extEtaBeta, ← hv, ← hv', wkUnder_inst_zero] at this
  rw [← valueAt_var]
  exact this

/-- **The value of `p`, moved back along the step, is the value of `fnExt`** at the newest
variable. -/
theorem extAt (G : Fits E (A :: Γ) g) {z : Value c.sq}
    (hz : ExtRight E A B f f' (Tm.values A B f f' p) (g.ren Nat.succ) z)
    (m : (code E (.id (.pi A B) f f') (g.ren Nat.succ)).move
      ((Exp.fnExt A B f f' (Tm.values A B f f' p)).subst (g.ren Nat.succ).tm)
      (p.subst (g.ren Nat.succ).tm) ((Exp.fnExtEta A B f f' p).subst (g.ren Nat.succ).tm)
      (.path z) = val E p (g.ren Nat.succ)) :
    ExtAt E A B f f' (Tm.values A B f f' p) g z := by
  have h := H.ext
  have hQ := h.path_good G
  have rh := (h.path.2 G).right
  have hU : Exp.IsId (Ty.valuePath B f f') := ⟨_, _, _, rfl⟩
  have eQ := (h.path.2 G).code_eq
  have tQ := (h.path.2 G).ty.ty
  -- the value of `p` at the variable
  have eg : ∀ t : Tm S, t.wk.subst g.tm = t.subst (g.ren Nat.succ).tm := fun t => Exp.subst_ren ..
  have ec : code E (Exp.id (.pi A B) f f').wk g = code E (.id (.pi A B) f f') (g.ren Nat.succ) :=
    congrArg Prod.snd (sem_ren E _ _ _)
  have ep : val E p.wk g = val E p (g.ren Nat.succ) := congrArg Prod.fst (sem_ren E _ _ _)
  have k₁ := (H.path.wk H.dom).move_map G
    (a := (Exp.fnExt A B f f' (Tm.values A B f f' p)).wk.subst g.tm)
    (q := (Exp.fnExtEta A B f f' p).wk.subst g.tm) (x := .path z)
    (by rw [ec, eg]; rw [show code E (.id (.pi A B) f f') (g.ren Nat.succ) = _ from
          congrArg Prod.snd (sem_id E _ _ _ _)]; exact hz)
    ((H.typed.wk_tm H.ext.left_wk.ctx).subStable _ _ c.world.ok G.subOk)
    (by rw [ec, ep, eg, eg, eg]; exact m) hU H.two
  rw [valueTwo_subst, valueTwo_subst, valueTwo_inst] at k₁
  have e₁ : Tm.map ((Ty.valuePath B f f').subst g.tm)
      ((valueTwo B f f').subst (cons (.var 1) fun i => (g.tm i).wk.wk))
      ((Exp.fnExt A B f f' (Tm.values A B f f' p)).wk.subst g.tm) (p.wk.subst g.tm)
      ((Exp.fnExtEta A B f f' p).wk.subst g.tm) =
        (Tm.extEta A.wk B.wkUnder f.wk f'.wk p.wk (.var 0)).subst g.tm := by
    have w : B.wkUnder.wkUnder.subst (lift (cons (.var 1) fun i => (g.tm i).wk.wk)) =
        B.wkUnder.wkUnder.wkUnder.subst (lift (lift (lift g.tm))) := by
      refine (Exp.subst_ren _ _ _).trans ((Exp.subst_ren _ _ _).trans (Eq.trans ?_
        ((Exp.subst_ren _ _ _).trans ((Exp.subst_ren _ _ _).trans (Exp.subst_ren _ _ _))).symm))
      exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
    have w' : ∀ t : Tm S, t.wk.wk.subst (cons (.var 1) fun i => (g.tm i).wk.wk) =
        t.wk.wk.wk.subst (lift (lift g.tm)) := fun t => by
      refine (wk_subst_cons _ _ _).trans (Eq.trans ?_ (Eq.symm ((Exp.subst_ren _ _ _).trans
        ((Exp.subst_ren _ _ _).trans rfl))))
      exact Exp.subst_congr _ fun i => rfl
    rw [Tm.extEta, Tm.map_subst, Tm.valueAt_subst, Tm.valueAt_subst, wkUnder_inst_zero, w, w', w']
    have hv : (Tm.values A B f f' p).wk = Tm.values A.wk B.wkUnder f.wk f'.wk p.wk :=
      Tm.values_ren ..
    rw [← hv]
    rfl
  rw [e₁, valueAt_var] at k₁
  have F' : Fits E ((Exp.id (.pi A B) f f').wk :: A :: Γ)
      (g.cons ((Exp.fnExt A B f f' (Tm.values A B f f' p)).wk.subst g.tm) (.path z)
        (code E (Exp.id (.pi A B) f f').wk g)) :=
    G.cons ((H.path.wk H.dom).ty.2 G) (by
      rw [ec, eg, show code E (.id (.pi A B) f f') (g.ren Nat.succ) = _ from
          congrArg Prod.snd (sem_id E _ _ _ _)]; exact hz)
  have hv := (H.two.2 F').right
  rw [show (valueTwo B f f').subst (g.cons _ _ _).tm = _ from (valueTwo_subst B f f' _ g.tm).trans
    (congrArg (Exp.subst · g.tm) (valueAt_var A B f f' _)), show code E (Ty.valuePath B f f').wk _ =
    code E (Ty.valuePath B f f') g from congrArg Prod.snd (sem_wk E _ g _ _ _)] at hv
  -- this value is the value of a path induction
  have hJ := (jVal_spec (h.family_good G) (h.family_right G hz)
    (start_ok h.left_wk.2 h.parts.2.2 G)).1
  have ev : val E (valueTwo B f f')
      (g.cons ((Exp.fnExt A B f f' (Tm.values A B f f' p)).wk.subst g.tm) (.path z)
        (code E (Exp.id (.pi A B) f f').wk g)) = jVal (extFamily E B f g)
          ((Exp.refl (.app f.wk (.var 0))).subst g.tm) (val E (.refl (.app f.wk (.var 0))) g)
          (f'.wk.subst g.tm) ((Exp.fnExt A B f f' (Tm.values A B f f' p)).wk.subst g.tm) z :=
    val_valueTwo ..
  rw [← ev] at hJ
  -- the value of the family, moved back along the value rule
  rw [← eQ] at rh tQ
  have hτ : c.world.Has ((extTri A B f f' (Tm.values A B f f' p)).subst g.tm)
      (.id (code E (.app (Tm.values A B f f' p).wk (.var 0)) g).ty
        ((extVal A B f f' (Tm.values A B f f' p)).subst g.tm)
        ((Exp.app (Tm.values A B f f' p).wk (.var 0)).subst g.tm)) := by
    rw [tQ]; exact (h.extTri_typed H.beta).subStable _ _ c.world.ok G.subOk
  obtain ⟨v', l, b, rv, hl, l₀, l₁⟩ := IsBack.exists hQ.nice hτ rh
  have m' : (code E (.app (Tm.values A B f f' p).wk (.var 0)) g).move
      ((extVal A B f f' (Tm.values A B f f' p)).subst g.tm)
      ((Exp.app (Tm.values A B f f' p).wk (.var 0)).subst g.tm)
      ((extTri A B f f' (Tm.values A B f f' p)).subst g.tm) v' =
        val E (.app (Tm.values A B f f' p).wk (.var 0)) g := by
    rw [← l₀, ← l₁]
    have ec := h.code_path G
    rw [ec] at hl hQ
    exact hl.id_const hQ
  rw [tQ] at hτ
  rw [eQ] at m' rv
  have k₂ := h.path.move_trans hU G rv hτ m' H.valueVar H.lamBeta
  -- the triangle rule
  have hκ := H.triangle_typed
  rw [← Tm.trans_subst] at k₂
  obtain rfl := H.valueVar.move_inj hU G hv k₁ (hκ.subStable _ _ c.world.ok G.subOk) rv k₂
  exact ⟨_, .inl ⟨H.beta, rfl⟩, _, l, hJ, b⟩

/-- **The value of `fnExt`, moved along the step, is the value of `p`.** -/
theorem move_start (F : Fits E Γ e) : (code E p e).move
    ((Exp.fnExt A B f f' (Tm.values A B f f' p)).subst e.tm) (p.subst e.tm)
    ((Exp.fnExtEta A B f f' p).subst e.tm)
      (val E (.fnExt A B f f' (Tm.values A B f f' p)) e) = val E p e := by
  have k := H.path.2 F
  have hT := k.ty.good
  have hq := H.typed.subStable _ _ c.world.ok F.subOk
  have eT : code E (.id (.pi A B) f f') e = _ := congrArg Prod.snd (sem_id E e (.pi A B) f f')
  obtain ⟨x, l, b, rx, hl, l₀, l₁⟩ := IsBack.exists hT.nice (by rw [k.ty.ty]; exact hq) k.right
  have m : (code E (.id (.pi A B) f f') e).move
      ((Exp.fnExt A B f f' (Tm.values A B f f' p)).subst e.tm) (p.subst e.tm)
      ((Exp.fnExtEta A B f f' p).subst e.tm) x = val E p e := by
    rw [← l₀, ← l₁]; rw [eT] at hl hT; exact hl.id_const hT
  obtain ⟨z, rfl⟩ : ∃ z, x = .path z := by
    rw [eT] at rx; obtain ⟨-, z, rfl, -⟩ := Code.right_id.1 rx; exact ⟨z, rfl⟩
  have K : ExtSpec E A B f f' (Tm.values A B f f' p) e z := by
    refine ⟨by rw [eT] at rx; exact rx, fun c' ρ a v hv => ?_⟩
    have G := F.arg H.dom.2 hv
    refine H.extAt G (H.ext.right_res F (by rw [eT] at rx; exact rx) ρ) ?_
    have := hT.nice.move_res (by rw [k.ty.ty]; exact hq) rx ρ
    rw [m, ← k.ty.res, ← k.val_res, Exp.subst_subst, Exp.subst_subst, Exp.subst_subst] at this
    exact this
  rw [H.ext.val_fnExt F K, k.code_eq, m]

end EtaData

/-- **The expansion path respects the values.** -/
theorem TmSound.fnExtEta (H : EtaData E Γ A B f f' p) : TmSound E Γ (.fnExtEta A B f f' p)
    (.id (.id (.pi A B) f f') (.fnExt A B f f' (Tm.values A B f f' p)) p) := by
  have hs := TmSound.fnExt H.ext (.inl H.beta)
  refine ⟨H.typed, .mk (.id hs.2 H.path.2) fun c e F => ?_⟩
  have k := H.path.2 F
  have hq := H.typed.subStable _ _ c.world.ok F.subOk
  have es := sem_fnExtEta E e A B f f' p
  refine ⟨?_, ?_, fun c' ρ => ?_⟩
  · rw [show code E (.id _ _ _) e = _ from congrArg Prod.snd (sem_id E _ _ _ _),
      show val E (.fnExtEta A B f f' p) e = _ from congrArg Prod.fst es]
    have m := H.move_start F
    rw [k.code_eq] at m
    exact k.ty.good.move_path (by rw [k.ty.ty]; exact hq) (hs.2 F).right m
  · refine (congrArg Prod.snd es).trans
      (Eq.trans ?_ (congrArg Prod.snd (sem_id E _ _ _ _)).symm)
    exact Code.id_congr k.code_eq rfl rfl rfl rfl
  · rw [show val E (.fnExtEta A B f f' p) e = _ from congrArg Prod.fst es, val, sem_fnExtEta,
      k.val_res ρ]
    refine Eq.trans (congrArg Value.path ?_) (Value.res_path ((val E p e).res c.pr) ρ).symm
    rw [Value.res_res, Value.res_res, Stage.pr_comp]

/-- **The triangle rule respects the values**, because identity types are sets at the level of
values. -/
theorem TmSound.fnExtTriangle {a : Tm S}
    (h : TmSound E Γ (Tm.extEta A B f f' p a) (.id (.id (B.subst (inst a)) (.app f a) (.app f' a))
      (Tm.valueAt B f f' (.fnExt A B f f' (Tm.values A B f f' p)) a) (Tm.valueAt B f f' p a)))
    (h' : TmSound E Γ (Tm.extEtaBeta A B f f' p a)
      (.id (.id (B.subst (inst a)) (.app f a) (.app f' a))
        (Tm.valueAt B f f' (.fnExt A B f f' (Tm.values A B f f' p)) a) (Tm.valueAt B f f' p a)))
    (ht : Derivable X.rel (.tm Γ (.fnExtTriangle A B f f' p a)
      (.id (.id (.id (B.subst (inst a)) (.app f a) (.app f' a))
        (Tm.valueAt B f f' (.fnExt A B f f' (Tm.values A B f f' p)) a) (Tm.valueAt B f f' p a))
          (Tm.extEta A B f f' p a) (Tm.extEtaBeta A B f f' p a)))) :
    TmSound E Γ (.fnExtTriangle A B f f' p a)
      (.id (.id (.id (B.subst (inst a)) (.app f a) (.app f' a))
        (Tm.valueAt B f f' (.fnExt A B f f' (Tm.values A B f f' p)) a) (Tm.valueAt B f f' p a))
          (Tm.extEta A B f f' p a) (Tm.extEtaBeta A B f f' p a)) := by
  refine ⟨ht, .mk (.id h.2 h'.2) fun c e F => ?_⟩
  have k := h.2 F
  have k' := h'.2 F
  have g := k.ty.good
  have r := k.right
  have r' := k'.right
  have hq := ht.subStable _ _ c.world.ok F.subOk
  have es := sem_fnExtTriangle E e A B f f' p a
  refine ⟨?_, ?_, fun c' ρ => ?_⟩
  · rw [show code E (.id _ _ _) e = _ from congrArg Prod.snd (sem_id E _ _ _ _),
      show val E (.fnExtTriangle A B f f' p a) e = _ from congrArg Prod.fst es]
    have hq' : c.world.Has ((Exp.fnExtTriangle A B f f' p a).subst e.tm) (.id (code E (.id (.id
        (B.subst (inst a)) (.app f a) (.app f' a)) (Tm.valueAt B f f' (.fnExt A B f f'
          (Tm.values A B f f' p)) a) (Tm.valueAt B f f' p a)) e).ty ((Tm.extEta A B f f' p a).subst
            e.tm) ((Tm.extEtaBeta A B f f' p a).subst e.tm)) := by rw [k.ty.ty]; exact hq
    refine g.move_path hq' r ?_
    have m := g.nice.move_right hq' r
    -- two values of a path between two paths
    have u : ∀ {t : Tm S} {x y : Value c}, (code E (.id (.id (B.subst (inst a)) (.app f a)
        (.app f' a)) (Tm.valueAt B f f' (.fnExt A B f f' (Tm.values A B f f' p)) a)
          (Tm.valueAt B f f' p a)) e).Rt c (.id c) t x → (code E (.id (.id (B.subst (inst a))
            (.app f a) (.app f' a)) (Tm.valueAt B f f' (.fnExt A B f f' (Tm.values A B f f' p)) a)
              (Tm.valueAt B f f' p a)) e).Rt c (.id c) t y → x = y := fun {t x y} hx hy => by
      have g := g
      rw [show code E (.id (.id _ _ _) _ _) e = _ from congrArg Prod.snd (sem_id E _ _ _ _)]
        at hx hy g
      have g₁ := g.1
      have g₂ := g.2.1
      rw [show code E (.id (B.subst (inst a)) _ _) e = _ from congrArg Prod.snd (sem_id E _ _ _ _)]
        at hx hy g₁ g₂
      exact (g₁.id_path hx g₂).1.trans (g₁.id_path hy g₂).1.symm
    exact u m r'
  · refine (congrArg Prod.snd es).trans
      (Eq.trans ?_ (congrArg Prod.snd (sem_id E _ _ _ _)).symm)
    exact Code.id_congr k'.code_eq rfl rfl rfl rfl
  · rw [show val E (.fnExtTriangle A B f f' p a) e = _ from congrArg Prod.fst es, val,
      sem_fnExtTriangle, k'.val_res ρ]
    refine Eq.trans (congrArg Value.path ?_)
      (Value.res_path ((val E (Tm.extEtaBeta A B f f' p a) e).res c.pr) ρ).symm
    rw [Value.res_res, Value.res_res, Stage.pr_comp]

end Values

end ComputationalPaths.DependentPath
