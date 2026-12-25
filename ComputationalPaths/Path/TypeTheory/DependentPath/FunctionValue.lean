/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.SoundRules
import ComputationalPaths.Path.TypeTheory.DependentPath.UniqueTypes

/-!
# The values of functions

The values of `lam A B b`, of an application and of the computation rule `lamBeta` are defined in
`TermValue.lean`.  Here they are right and commute with restriction.

The value of `lam A B b` at the argument `a` can't be the value of `b[a]`, which is a value of
another term.  It is that value, moved back along the computation rule, and the link of the move
is the value of the computation rule.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement
open DependentPath (cons inst)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' c'' : Stage S}

theorem Exp.lift_cons {k : Kind} (t : Exp S k) (σ : Nat → Tm S) (a : Tm S) :
    (t.subst (lift σ)).subst (inst a) = t.subst (cons a σ) := by
  rw [Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i)
  · rfl
  · exact Exp.wk_inst _ _

theorem Exp.lift_cons_res {k : Kind} (t : Exp S k) (σ τ : Nat → Tm S) (a : Tm S) :
    (t.subst (cons a σ)).subst τ = t.subst (cons (a.subst τ) fun i => (σ i).subst τ) := by
  rw [Exp.subst_subst]
  exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)

/-! ## Moving back gives a value of the path -/

theorem IsBack.id_right {T : Code c} (hT : T.Good) {a b q : Tm S} {x y : Value c}
    {l : Value c.sq} (hq : c.world.Has q (.id T.ty a b)) (hy : T.Rt c (.id c) b y)
    (H : IsBack T a b q y x l) : (Code.id T a b x y).Rt c (.id c) q (.path l) := by
  obtain ⟨hx, hl, h₀, h₁⟩ := H.spec hT.nice hq hy
  exact Code.right_id.2 ⟨hq, l, rfl, hl, h₁, by rw [h₀]; exact hT.move_spec hq hx⟩

/-! ## Application -/

section Ap

variable {A : Code c} {B₀ : Ty S} {F : SndCode c} {f a : Tm S} {x v : Value c}
  (H : (Code.pi A B₀ F).Rt c (.id c) f x) (hv : A.Rt c (.id c) a v)
include H hv

omit hv in
theorem Value.ap_eq {w : Value c} (h : x.App c (.id c) a v w) : x.ap a v = w :=
  Value.the_eq h fun _ h' => H.fn_unique h' h

theorem Value.ap_spec : x.App c (.id c) a v (x.ap a v) ∧
    (F c (.id c) a v).Rt c (.id c) (.app f a) (x.ap a v) := by
  obtain ⟨w, h, r⟩ := H.fn_exists (ρ := .id c) hv
  rw [Value.ap_eq H h]
  exact ⟨h, by rwa [Map.subst_id] at r⟩

theorem Value.ap_res (hT : (Code.pi A B₀ F).Good) (ρ : Map c' c) :
    (x.res ρ).ap (a.subst ρ.sub) (v.res ρ) = (x.ap a v).res ρ := by
  have K := hT.res_right H ρ
  refine Value.ap_eq K (Value.app_res.2 ?_)
  rw [Map.comp_id]; exact H.fn_res (Value.ap_spec H hv).1 ρ

end Ap

/-! ## Abstraction -/

/-- The data for the value of `lam T.ty B₀ b`: the values `y` of `b` at each argument. -/
structure LamVals (T : Code c) (B₀ : Ty S) (F : SndCode c) (b : Tm S)
    (y : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Value c') : Prop where
  /-- The calculus has functions. -/
  functions : S.Functions
  /-- The code of the function type is good. -/
  good : (Code.pi T B₀ F).Good
  /-- The type of the arguments is a type. -/
  dom : Derivable X.rel (.ty c.world.ctx T.ty)
  /-- The term is typed. -/
  typed : Derivable X.rel (.tm (T.ty :: c.world.ctx) b B₀)
  /-- The values are right. -/
  right : ∀ {c' : Stage S} {ρ : Map c' c} {a : Tm S} {v : Value c'}, T.Rt c' ρ a v →
    (F c' ρ a v).Rt c' (.id c') (b.subst (cons a ρ.sub)) (y c' ρ a v)
  /-- The values commute with restriction. -/
  res : ∀ {c' c'' : Stage S} {ρ : Map c' c} {a : Tm S} {v : Value c'}, T.Rt c' ρ a v →
    ∀ τ : Map c'' c', y c'' (ρ.comp τ) (a.subst τ.sub) (v.res τ) = (y c' ρ a v).res τ

theorem Tm.lamOf_eq {Δ : World S X.rel} {A B C : Ty S} {b a : Tm S}
    (h : Δ.Has (.lamBeta b a) (.id C (.app (.lam A B b) a) (b.subst (inst a)))) :
    Tm.lamOf Δ b a = .lam A B b := by
  obtain ⟨C', h'⟩ := Classical.epsilon_spec
    (p := fun p => ∃ C, Δ.Has (.lamBeta b a) (.id C (.app p a) (b.subst (inst a)))) ⟨_, C, h⟩
  have e := h'.unique h
  injection e with _ e₁ _
  injection e₁

namespace LamVals

variable {T : Code c} {B₀ : Ty S} {F : SndCode c} {b : Tm S}
  {y : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Value c'} (L : LamVals T B₀ F b y)
include L

/-- The computation rule at an argument. -/
theorem beta_has {ρ : Map c' c} {a : Tm S} {v : Value c'} (hv : T.Rt c' ρ a v) :
    c'.world.Has (.lamBeta (b.subst (lift ρ.sub)) a) (.id (F c' ρ a v).ty
      (.app ((Exp.lam T.ty B₀ b).subst ρ.sub) a) (b.subst (cons a ρ.sub))) := by
  have hA := L.dom
  have ok := Derivable.cons c'.world.ok (hA.subStable _ _ c'.world.ok ρ.map.ok)
  have hl := ρ.map.ok.lift ok
  have := Derivable.lamBeta (R := X.rel) L.functions (hA.subStable _ _ c'.world.ok ρ.map.ok)
    (L.typed.regular.2.subStable _ _ ok hl) (L.typed.subStable _ _ ok hl) hv.has
  rw [Exp.lift_cons, Exp.lift_cons] at this
  rw [(L.good.2 _ _ _ _ hv).2.1]
  exact this

omit L in
theorem lam_eq : lamVal T B₀ F T.ty b y = .fn T.ty.valShape B₀.valShape fun c' ρ a v w =>
    T.Rt c' ρ a v ∧ ∃ l, IsBack (F c' ρ a v) (.app ((Exp.lam T.ty B₀ b).subst ρ.sub) a)
      (b.subst (cons a ρ.sub)) (.lamBeta (b.subst (lift ρ.sub)) a) (y c' ρ a v) w l := rfl

/-- **The value of `lam` is right.** -/
theorem lam_right :
    (Code.pi T B₀ F).Rt c (.id c) (.lam T.ty B₀ b) (lamVal T B₀ F T.ty b y) := by
  have hA := L.dom
  refine L.good.fn_right ?_ (fun h => h.1) (fun {c' ρ a v} hv => ?_) (fun h h' => ?_)
    fun {c' c'' ρ a v w} h τ => ?_
  · rw [Map.subst_id]
    exact (.lam L.functions hA L.typed.regular.2 L.typed)
  · obtain ⟨w, l, H, r, -⟩ := IsBack.exists (L.good.2 _ _ _ _ hv).1.nice (L.beta_has hv)
      (L.right hv)
    exact ⟨w, ⟨hv, l, H⟩, r⟩
  · obtain ⟨hv, l, H⟩ := h
    obtain ⟨-, l', H'⟩ := h'
    exact (H.unique (L.good.2 _ _ _ _ hv).1.nice H').1
  · obtain ⟨hv, l, H⟩ := h
    refine ⟨L.good.1.mono hv τ, l.res τ.sq, ?_⟩
    have := H.res (L.good.2 _ _ _ _ hv).1.nice τ
    rw [← (L.good.2 _ _ _ _ hv).2.2, ← L.res hv, Exp.lift_cons_res] at this
    simp only [Exp.subst, Exp.subst_subst, Exp.lift_subst] at this ⊢
    exact this

/-- The value of `lam` at an argument, with the link of the computation rule. -/
theorem beta_spec {a : Tm S} {v : Value c} (hv : T.Rt c (.id c) a v) :
    ∃ l, IsBack (F c (.id c) a v) (.app (.lam T.ty B₀ b) a) (b.subst (inst a)) (.lamBeta b a)
      (y c (.id c) a v) ((lamVal T B₀ F T.ty b y).ap a v) l := by
  have := (Value.ap_spec L.lam_right hv).1
  rw [lam_eq] at this
  obtain ⟨-, l, H⟩ := (Value.app_fn.1 this).2.2
  have e : lift (Map.id c).sub = (.var : Nat → Tm S) := by funext i; cases i <;> rfl
  refine ⟨l, ?_⟩
  rw [Map.subst_id, e, Exp.subst_var] at H
  exact H

theorem betaVals_eq {a : Tm S} {v : Value c} (hv : T.Rt c (.id c) a v) {l : Value c.sq}
    (H : IsBack (F c (.id c) a v) (.app (.lam T.ty B₀ b) a) (b.subst (inst a)) (.lamBeta b a)
      (y c (.id c) a v) ((lamVal T B₀ F T.ty b y).ap a v) l) :
    betaVals (F c (.id c) a v) b a (y c (.id c) a v) = ((lamVal T B₀ F T.ty b y).ap a v, l) := by
  have e : Tm.lamOf c.world b a = .lam T.ty B₀ b := by
    have := L.beta_has hv
    have e : lift (Map.id c).sub = (.var : Nat → Tm S) := by funext i; cases i <;> rfl
    rw [Map.subst_id, e, Exp.subst_var] at this
    exact Tm.lamOf_eq this
  have K := Classical.epsilon_spec (p := fun r : Value c × Value c.sq =>
    IsBack (F c (.id c) a v) (.app (Tm.lamOf c.world b a) a) (b.subst (inst a)) (.lamBeta b a)
      (y c (.id c) a v) r.1 r.2) ⟨((lamVal T B₀ F T.ty b y).ap a v, l), by rw [e]; exact H⟩
  change IsBack _ _ _ _ _ (betaVals _ _ _ _).1 (betaVals _ _ _ _).2 at K
  rw [e] at K
  obtain ⟨e₁, e₂⟩ := K.unique (L.good.2 _ _ _ _ hv).1.nice H
  exact Prod.ext e₁ e₂

end LamVals

theorem lamVal_res (T : Code c) (B₀ : Ty S) (F : SndCode c) (A : Ty S) (b : Tm S)
    (y : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Value c') (ρ : Map c' c) :
    lamVal (T.res ρ) (B₀.subst (lift ρ.sub)) (fun _ τ => F _ (ρ.comp τ)) (A.subst ρ.sub)
      (b.subst (lift ρ.sub)) (fun _ τ => y _ (ρ.comp τ)) = (lamVal T B₀ F A b y).res ρ := by
  have h : (T.res ρ).ty.valShape = T.ty.valShape := by rw [Code.ty_res, Exp.valShape_subst]
  have h' : (B₀.subst (lift ρ.sub)).valShape = B₀.valShape := Exp.valShape_subst _ _
  refine Value.fn_ext (s := T.ty.valShape) (t := B₀.valShape) (by rw [← h, ← h']; rfl) rfl ?_
  intro c'' τ a v w
  rw [Value.app_res, lamVal, lamVal, Value.app_fn, Value.app_fn, h, h']
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have e : (b.subst (lift ρ.sub)).subst (lift τ.sub) = b.subst (lift (ρ.comp τ).sub) := by
    rw [Exp.subst_subst, Exp.lift_subst]; rfl
  have e' : (b.subst (lift ρ.sub)).subst (cons a τ.sub) = b.subst (cons a (ρ.comp τ).sub) := by
    rw [← Exp.lift_cons, e, Exp.lift_cons]
  have e'' : (Exp.lam (A.subst ρ.sub) (B₀.subst (lift ρ.sub)) (b.subst (lift ρ.sub))).subst τ.sub =
      (Exp.lam A B₀ b).subst (ρ.comp τ).sub := Exp.subst_subst (.lam A B₀ b) _ _
  rw [e, e', e'', Code.rt_res]

end ComputationalPaths.DependentPath
