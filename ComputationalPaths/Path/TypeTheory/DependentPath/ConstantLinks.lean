/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.SoundRules

/-!
# Paths between paths have constant values

Identity types are sets at the level of values: a link between two values of a path is constant.  So
the value of a path between two paths says only that the first value, moved along it, is the second.
Here are the consequences for moved values.

* `Code.Good.id_path`: the value of a path between two paths.
* `Code.Good.move_conn`: connected paths between paths move a value in the same way.
* `Values.TmSound.move_trans`, `Values.TmSound.move_symm`, `Values.TmSound.move_inj`: moving along a
  composite and along a reversed path.
* `Values.TmSound.move_map`: a term with one variable, applied to a path, moves its values.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

namespace Code

variable {T U : Code c} {a b q r s t κ : Tm S} {v w x y : Value c}

/-- A path from `s` to `t` has a constant value over the moved value of `s`. -/
theorem Good.move_path (hT : T.Good) (hq : c.world.Has q (.id T.ty s t))
    (hv : T.Rt c (.id c) s v) (e : T.move s t q v = w) :
    (Code.id T s t v w).Rt c (.id c) q (.path (w.res c.pr)) := by
  subst e
  exact Code.right_id.2 ⟨hq, _, rfl, hT.res_var (hT.nice.move_right hq hv) (ρ := c.pr) rfl,
    Value.pr_side _ _, (Value.pr_side _ _).symm ▸ hT.nice.move_spec hq hv⟩

/-- **The value of a path between two paths** is constant, and says that the first value moves to
the second. -/
theorem Good.id_path (hU : (Code.id T a b x y).Good) {z : Value c}
    (h : (Code.id (.id T a b x y) s t v w).Rt c (.id c) q z)
    (hv : (Code.id T a b x y).Rt c (.id c) s v) :
    z = .path (w.res c.pr) ∧ (Code.id T a b x y).move s t q v = w := by
  obtain ⟨hq, l, rfl, hl, l₁, l₀⟩ := Code.right_id.1 h
  have e₀ := hl.id_const hU
  have m := hU.nice.mv_unique (hU.nice.move_spec hq hv) l₀
  have e₁ : (Code.id T a b x y).move s t q v = w := m.trans (e₀.trans l₁)
  refine ⟨congrArg Value.path ?_, e₁⟩
  have hl' := hU.res_var (hU.nice.move_right hq hv) (ρ := c.pr) rfl
  rw [e₁] at hl'
  rw [← m, e₁] at e₀
  -- two links between paths
  rw [Code.res, Stage.sub_pr, Exp.subst_var, Exp.subst_var] at hl hl'
  obtain ⟨hβ, Z, rfl, hZ, z₁, z₀⟩ := Code.right_id.1 hl
  obtain ⟨-, Z', ew, hZ', z₁', z₀'⟩ := Code.right_id.1 hl'
  rw [ew]
  refine congrArg Value.path (((hU.1.res c.pr).res c.sq.pr).nice.box_ext true hZ hZ' ?_
    ((hU.1.res c.pr).mv_unique z₀ z₀') (z₁.trans z₁'.symm))
  have k := congrArg (Value.res · (c.side true)) ew
  rw [Value.pr_side, ← l₁, Value.res_path, Value.res_path] at k
  exact Value.path.inj k

/-- **Connected paths between paths move a value in the same way.** -/
theorem Good.move_conn (hU : (Code.id T a b x y).Good)
    (hκ : c.world.Has κ (.id (.id (Code.id T a b x y).ty s t) q r))
    (hv : (Code.id T a b x y).Rt c (.id c) s v) :
    (Code.id T a b x y).move s t q v = (Code.id T a b x y).move s t r v := by
  have hq : c.world.Has q (.id (Code.id T a b x y).ty s t) := hκ.regular.2.id_inv.2.1
  have hI : (Code.id (.id T a b x y) s t v ((Code.id T a b x y).move s t q v)).Good :=
    ⟨hU, hv, hU.nice.move_right hq hv⟩
  exact (hU.id_path (hI.nice.move_right hκ (hU.move_path hq hv rfl)) hv).2.symm

end Code

namespace Values

variable {E : EdgeVals S} {Γ : Ctx S} {A B : Ty S} {a b d k p q r s : Tm S} {e : Asg c}
  {v x y : Value c}

/-- The context with a new element of `A` and a path from it to `b`. -/
abbrev toCtx (Γ : Ctx S) (A : Ty S) (b : Tm S) : Ctx S := .id A.wk (.var 0) b.wk :: A :: Γ

/-- The assignment with a new element of `A` and a path from it to `b`. -/
noncomputable abbrev toAsg (E : EdgeVals S) (A : Ty S) (b : Tm S) (e : Asg c) (a q : Tm S)
    (x : Value c) : Asg c :=
  (e.cons a x (code E A e)).cons q (.path ((val E b e).res c.pr))
    (code E (.id A.wk (.var 0) b.wk) (e.cons a x (code E A e)))

theorem toAsg_subst {k' : Kind} (t : Exp S k') : t.wk.wk.subst (toAsg E A b e a q x).tm =
    t.subst e.tm := (wk_subst_cons _ _ _).trans (wk_subst_cons _ _ _)

theorem toAsg_sem {k' : Kind} (t : Exp S k') : sem E t.wk.wk (toAsg E A b e a q x) = sem E t e :=
  (sem_wk ..).trans (sem_wk ..)

theorem toAsg_code (T : Ty S) : code E T.wk.wk (toAsg E A b e a q x) = code E T e :=
  congrArg Prod.snd (toAsg_sem T)

theorem toAsg_val (t : Tm S) : val E t.wk.wk (toAsg E A b e a q x) = val E t e :=
  congrArg Prod.fst (toAsg_sem t)

theorem toAsg_one : val E (.var 1) (toAsg E A b e a q x) = x := by rw [val, sem_var]; rfl

variable (hb : TmSound E Γ b A) (F : Fits E Γ e)
include hb

theorem TmSound.toTy : TySound E (A :: Γ) (.id A.wk (.var 0) b.wk) :=
  .id (.var_zero hb.ty) (hb.wk hb.ty)

include F

theorem Fits.to (ha : (code E A e).Rt c (.id c) a x)
    (hq : c.world.Has q (.id (A.subst e.tm) a (b.subst e.tm)))
    (h : (code E A e).move a (b.subst e.tm) q x = val E b e) :
    Fits E (toCtx Γ A b) (toAsg E A b e a q x) := by
  have F₁ := F.cons (hb.ty.2 F) ha
  refine F₁.cons (hb.toTy.2 F₁) ?_
  have e₁ : code E A.wk (e.cons a x (code E A e)) = code E A e := congrArg Prod.snd (sem_wk ..)
  have e₂ : val E b.wk (e.cons a x (code E A e)) = val E b e := congrArg Prod.fst (sem_wk ..)
  have e₃ : code E (.id A.wk (.var 0) b.wk) (e.cons a x (code E A e)) =
      .id (code E A e) a (b.subst e.tm) x (val E b e) := by
    refine (congrArg Prod.snd (sem_id E _ _ _ _)).trans ?_
    rw [e₁, e₂, val, sem_var]
    exact Code.id_congr rfl rfl (wk_subst_cons _ _ _) rfl rfl
  rw [e₃]
  exact (hb.ty.2 F).good.move_path (by rwa [(hb.ty.2 F).ty]) ha h

end Values

/-- `A` is a type of paths. -/
def Exp.IsId (A : Ty S) : Prop := ∃ P l r, A = .id P l r

theorem Exp.IsId.wk {A : Ty S} : A.IsId → A.wk.IsId := by
  rintro ⟨P, l, r, rfl⟩; exact ⟨P.wk, l.wk, r.wk, rfl⟩

namespace Values

variable {E : EdgeVals S} {Γ : Ctx S} {A B : Ty S} {a b d k q r s κ : Tm S} {e : Asg c}
  {x y : Value c}

theorem Exp.IsId.code (hA : A.IsId) (E : EdgeVals S) (e : Asg c) :
    ∃ T l r v w, code E A e = .id T l r v w := by
  obtain ⟨P, l, r, rfl⟩ := hA
  exact ⟨_, _, _, _, _, congrArg Prod.snd (sem_id E _ _ _ _)⟩

/-- The value of a path between paths, at an assignment. -/
theorem TmSound.moves (hA : A.IsId) (h : TmSound E Γ q (.id A s d)) (F : Fits E Γ e) :
    (code E A e).move (s.subst e.tm) (d.subst e.tm) (q.subst e.tm) (val E s e) = val E d e := by
  have k := h.2 F
  have r := k.right
  have g := k.ty.good
  rw [show code E (.id A s d) e = _ from congrArg Prod.snd (sem_id E _ _ _ _)] at r g
  obtain ⟨T, l, l', v, w, eT⟩ := Exp.IsId.code hA E e
  rw [eT] at r g ⊢
  exact (g.1.id_path r g.2.1).2

/-- A substitution into a longer context. -/
theorem SubSound.wk {Δ : Ctx S} {τ : Nat → Tm S} (h : SubSound E Γ Δ τ) (hB : TySound E Δ B) :
    SubSound E Γ (B :: Δ) fun i => (τ i).wk := by
  refine ⟨fun i C l => ?_, fun c e F => ?_⟩
  · have := (h.1 i C l).wk_tm (hB.ctx.cons hB.1)
    rwa [Exp.wk, Exp.wk, Exp.ren_subst] at this
  obtain ⟨n, g⟩ := h.2 F.1
  refine ⟨fun i c' ρ => ?_, ?_⟩
  · rw [val, code, Exp.wk, sem_ren, sem_ren]; exact n i ρ
  · refine cast (congrArg (Fits E Γ) (Asg.ext ?_ ?_ ?_)) g
    · funext i; exact (Exp.subst_ren (τ i) Nat.succ e.tm).symm
    · funext i; exact (congrArg Prod.fst (sem_ren E (τ i) Nat.succ e)).symm
    · funext i; exact (congrArg Prod.snd (sem_ren E (τ i) Nat.succ e)).symm

/-- The term `k` in the context of a path induction, over a new element and a path from it. -/
abbrev farVar (k : Tm S) : Tm S := k.subst (cons (.var 1) fun i => .var (i + 4))

theorem farVar_inst₂ (k y z : Tm S) :
    (farVar k).subst (inst₂ y z) = k.subst (cons y fun i => .var (i + 2)) := by
  rw [Exp.subst_subst]
  exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)

theorem TmSound.farVar (hb : TmSound E Γ b A) (hk : TmSound E (A :: Γ) k B.wk) :
    TmSound E (pathCtx (toCtx Γ A b) A.wk.wk (.var 1)) (farVar k) B.wk.wk.wk.wk := by
  have h₁ : TmSound E (toCtx Γ A b) (.var 1) A.wk.wk := (TmSound.var_zero hb.ty).wk hb.toTy
  have hs := (((SubSound.id hb.ctx).wk hb.ty).wk hb.toTy).wk h₁.ty |>.wk h₁.pathTy
  have e4 : ∀ {k' : Kind} (t : Exp S k'),
      t.subst (fun i => (Exp.var i : Tm S).wk.wk.wk.wk) = t.wk.wk.wk.wk := fun t => by
    simp only [Exp.wk, Exp.ren_ren, Exp.ren]; exact (Exp.ren_eq_subst t _).symm
  have := hk.subst (hs.cons hb.ty (a := .var 1) (by rw [e4]; exact h₁.endVar)) h₁.endVar.ctx
  rwa [wk_subst_cons, e4] at this

variable (hA : A.IsId) (hb : TmSound E Γ b A) (F : Fits E Γ e)
include hA hb F

/-- Connected paths move a value in the same way. -/
theorem TmSound.move_conn (hκ : c.world.Has κ (.id (.id (A.subst e.tm) a (b.subst e.tm)) q r))
    (ha : (code E A e).Rt c (.id c) a x) : (code E A e).move a (b.subst e.tm) q x =
      (code E A e).move a (b.subst e.tm) r x := by
  have g := (hb.ty.2 F).good
  rw [← (hb.ty.2 F).ty] at hκ
  obtain ⟨T, l, l', v, w, eT⟩ := Exp.IsId.code hA E e
  rw [eT] at g ha hκ ⊢
  exact g.move_conn hκ ha

section Move

variable (ha : (code E A e).Rt c (.id c) a x)
  (hq : c.world.Has q (.id (A.subst e.tm) a (b.subst e.tm)))
  (h : (code E A e).move a (b.subst e.tm) q x = val E b e)
include ha hq h

/-- **Moving along a composite.** -/
theorem TmSound.move_trans (hd : TmSound E Γ d A) (hr : TmSound E Γ s (.id A b d)) :
    (code E A e).move a (d.subst e.tm) (Tm.trans (A.subst e.tm) a (b.subst e.tm) (d.subst e.tm) q
      (s.subst e.tm)) x = val E d e := by
  have K := F.to hb ha hq h
  have hT := hb.toTy
  have := (TmSound.trans ((TmSound.var_zero hb.ty).wk hT) ((hb.wk hb.ty).wk hT)
    ((hd.wk hb.ty).wk hT) (.var_zero hT) ((hr.wk hb.ty).wk hT)).moves hA.wk.wk K
  rw [Tm.trans_subst, toAsg_code, toAsg_val, toAsg_subst, toAsg_subst, toAsg_subst, toAsg_subst]
    at this
  exact (congrArg _ toAsg_one).symm.trans this

/-- **Moving along a reversed path.** -/
theorem TmSound.move_symm : (code E A e).move (b.subst e.tm) a
    (Tm.symm (A.subst e.tm) a (b.subst e.tm) q) (val E b e) = x := by
  have K := F.to hb ha hq h
  have hT := hb.toTy
  have := (TmSound.symm ((TmSound.var_zero hb.ty).wk hT) ((hb.wk hb.ty).wk hT)
    (.var_zero hT)).moves hA.wk.wk K
  rw [Tm.symm_subst, toAsg_code, toAsg_val, toAsg_subst, toAsg_subst] at this
  exact this.trans toAsg_one

omit hq in
/-- Values that move to the same value along connected paths are equal. -/
theorem TmSound.move_inj
    (hκ : c.world.Has κ (.id (.id (A.subst e.tm) a (b.subst e.tm)) q r))
    (hy : (code E A e).Rt c (.id c) a y)
    (h' : (code E A e).move a (b.subst e.tm) r y = val E b e) : x = y := by
  have hr : c.world.Has r _ := hκ.regular.2.id_inv.2.2
  rw [hb.move_conn hA F hκ ha] at h
  rw [← hb.move_symm hA F ha hr h, ← hb.move_symm hA F hy hr h']

omit hA in
/-- **A term with one variable moves its values** along the path that it gives. -/
theorem TmSound.move_map (hB : B.IsId) (hk : TmSound E (A :: Γ) k B.wk) :
    (code E B e).move (k.subst (cons a e.tm)) (k.subst (cons (b.subst e.tm) e.tm))
      (Tm.map (B.subst e.tm) (k.subst (cons (.var 1) fun i => (e.tm i).wk.wk)) a (b.subst e.tm) q)
        (val E k (e.cons a x (code E A e))) = val E (k.subst (inst b)) e := by
  have K := F.to hb ha hq h
  have hT := hb.toTy
  have h₁ : TmSound E (toCtx Γ A b) (.var 1) A.wk.wk := (TmSound.var_zero hb.ty).wk hT
  have := (TmSound.map h₁ ((hb.wk hb.ty).wk hT) (.var_zero hT) (hb.farVar hk)).moves hB.wk.wk K
  rw [farVar_inst₂, farVar_inst₂, Tm.map_subst, toAsg_code, toAsg_subst, toAsg_subst] at this
  have ev : val E (k.subst (cons (.var 1) fun i => .var (i + 2))) (toAsg E A b e a q x) =
      val E k (e.cons a x (code E A e)) := by
    refine congrArg Prod.fst ((sem_subst k ?_).trans (congrArg (sem E k) (Asg.ext ?_ ?_ ?_)))
    · rintro (_ | i) <;> exact .var _ _ _
    · funext i; cases i <;> rfl
    · funext i; cases i <;> exact congrArg Prod.fst (sem_var _ _ _)
    · funext i
      cases i <;> exact (congrArg (fun r : Value c × Code c => r.2) (sem_var E _ _)).trans rfl
  have eb : k.subst (cons b.wk.wk fun i => .var (i + 2)) = (k.subst (inst b)).wk.wk := by
    have w : ∀ t : Tm S, t.wk.wk = t.ren fun i => i + 2 := fun t => Exp.ren_ren ..
    rw [w, w, Exp.ren_subst]
    exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
  rw [ev, eb, toAsg_val, toAsg_subst, Exp.subst_subst, Exp.subst_subst, Exp.subst_subst] at this
  have e₁ : k.subst (fun i => (cons (.var 1) (fun i => .var (i + 2)) i : Tm S).subst
      (toAsg E A b e a q x).tm) = k.subst (cons a e.tm) :=
    Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
  have e₂ : k.subst (fun i => (inst b i).subst e.tm) = k.subst (cons (b.subst e.tm) e.tm) :=
    Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
  have e₃ : k.subst (fun i => (cons (.var 1) (fun i => .var (i + 4)) i : Tm S).subst
      (lift (lift (toAsg E A b e a q x).tm))) =
        k.subst (cons (.var 1) fun i => (e.tm i).wk.wk) :=
    Exp.subst_congr _ (by rintro (_ | i) <;> rfl)
  rw [e₁, e₂, e₃] at this
  exact this

end Move

end Values

end ComputationalPaths.DependentPath
