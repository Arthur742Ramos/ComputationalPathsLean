/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.CoefficientModel

/-!
# Soundness of the model with coefficients

`Derivable.coef`: in a calculus without functions, universe and the rule for sets, every
derivable judgement holds in the model of `CoefficientModel.lean`, provided that the data respect
the relations (`Data.Respects`).

* `GoodTy`: arrows carry points of a type to points and respect the differential, and the
  differential of a differential is zero.
* `GoodTm`: a term gives a point at each point of the context and an arrow over each arrow, and
  its value commutes with both.
* `GoodTm.J`: path induction.
* `eval_quote`: the denotation of a base path is its holonomy and its weight.
-/

namespace ComputationalPaths.DependentPath

open TypedPath hiding push
open Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G}
variable {H K : Type u} [Group H] [AddCommGroup K] [DistribMulAction H K]

namespace Coef

open Chain (Val Env push pop)

variable (W : Data G H K)

/-! ## Contexts -/

/-- The arrows of a context. -/
def ArCtx : Ctx S → Pts H → Prop
  | [], _ => True
  | A :: Γ, φ => (eval W A).ar (φ 0) ∧ ArCtx Γ (tail φ)

/-- The points of a context. -/
def ObCtx : Ctx S → Pts H → Prop
  | [], _ => True
  | A :: Γ, γ => (eval W A).ob (tail γ) (γ 0) ∧ ObCtx Γ (tail γ)

/-- The end of an arrow of a context. -/
def tgtCtx : Ctx S → Pts H → Pts H → Pts H
  | [], _, γ => γ
  | A :: Γ, φ, γ => cons ((eval W A).tgt (tail φ) (φ 0) (γ 0)) (tgtCtx Γ (tail φ) (tail γ))

/-- The multiplier of an arrow of a context. -/
def mCtx : Ctx S → Pts H → Pts H
  | [], _ => 1
  | A :: Γ, φ => cons ((eval W A).m (tail φ) (φ 0)) (mCtx Γ (tail φ))

/-- The boundary of an environment of values, at a point of the context. -/
def bd : Ctx S → Pts H → Env K → Env K
  | [], _, _ => 0
  | A :: Γ, γ, e => push ((eval W A).D (tail γ) (γ 0) (pop e, e.2 0)) (bd Γ (tail γ) (pop e))

variable {W}

omit [Group H] in
theorem cons_tail (γ : Pts H) : cons (γ 0) (tail γ) = γ := by
  funext i; cases i <;> rfl

theorem ArCtx.one : ∀ Γ : Ctx S, ArCtx W Γ 1
  | [] => trivial
  | A :: Γ => ⟨(lawful W A).ar_one, ArCtx.one Γ⟩

theorem tgtCtx_one : ∀ (Γ : Ctx S) (γ : Pts H), tgtCtx W Γ 1 γ = γ
  | [], _ => rfl
  | A :: Γ, γ =>
      (congrArg₂ cons ((lawful W A).tgt_one _) (tgtCtx_one Γ (tail γ))).trans (cons_tail γ)

theorem mCtx_one : ∀ Γ : Ctx S, mCtx W Γ (1 : Pts H) = 1
  | [] => rfl
  | A :: Γ => (congrArg₂ cons (lawful W A).m_one (mCtx_one Γ)).trans cons_one

theorem bd_zero : ∀ (Γ : Ctx S) (γ : Pts H), bd W Γ γ (0 : Env K) = 0
  | [], _ => rfl
  | A :: Γ, γ =>
      (congrArg₂ push (map_zero ((eval W A).D _ _)) (bd_zero Γ (tail γ))).trans Chain.push_zero

theorem bd_fst : ∀ (Γ : Ctx S) (γ : Pts H) (e : Env K), (bd W Γ γ e).1 = 0
  | [], _, _ => rfl
  | _ :: Γ, γ, e => bd_fst Γ (tail γ) (pop e)

variable (W)

/-! ## Good types and terms -/

/-- What soundness says about a type. -/
structure GoodTy (Γ : Ctx S) (A : Ty S) : Prop where
  ob : ∀ {γ φ a α}, ObCtx W Γ γ → ArCtx W Γ φ → (eval W A).ob γ a → (eval W A).ar α →
    (eval W A).ob (tgtCtx W Γ φ γ) ((eval W A).tgt φ α a)
  nat : ∀ {γ φ a α}, ObCtx W Γ γ → ArCtx W Γ φ → (eval W A).ob γ a → (eval W A).ar α → ∀ e x,
    (eval W A).D γ a (act (mCtx W Γ φ) e, (eval W A).m φ α • x) =
      (eval W A).m φ α • (eval W A).D (tgtCtx W Γ φ γ) ((eval W A).tgt φ α a) (e, x)
  bd : ∀ {γ a}, ObCtx W Γ γ → (eval W A).ob γ a → ∀ e x,
    (eval W A).D γ a (bd W Γ γ e, (eval W A).D γ a (e, x)) = 0

/-- What soundness says about a term. -/
structure GoodTm (Γ : Ctx S) (t : Tm S) (A : Ty S) : Prop where
  ob : ∀ {γ}, ObCtx W Γ γ → (eval W A).ob γ ((eval W t).ob γ)
  ar : ∀ {φ}, ArCtx W Γ φ → (eval W A).ar ((eval W t).ar φ)
  tgt : ∀ {γ φ}, ObCtx W Γ γ → ArCtx W Γ φ →
    (eval W t).ob (tgtCtx W Γ φ γ) = (eval W A).tgt φ ((eval W t).ar φ) ((eval W t).ob γ)
  nat : ∀ {γ φ}, ObCtx W Γ γ → ArCtx W Γ φ → ∀ e, (eval W t).ch γ (act (mCtx W Γ φ) e) =
    (eval W A).m φ ((eval W t).ar φ) • (eval W t).ch (tgtCtx W Γ φ γ) e
  bd : ∀ {γ}, ObCtx W Γ γ → ∀ e, (eval W A).D γ ((eval W t).ob γ) (e, (eval W t).ch γ e) =
    (eval W t).ch γ (bd W Γ γ e)

/-- A change of the environment that respects the contexts `Δ` and `Γ`. -/
structure GoodChange (E : Change H K) (Δ Γ : Ctx S) : Prop where
  ob : ∀ {γ}, ObCtx W Δ γ → ObCtx W Γ (E.o γ)
  ar : ∀ {φ}, ArCtx W Δ φ → ArCtx W Γ (E.r φ)
  tgt : ∀ {γ φ}, ObCtx W Δ γ → ArCtx W Δ φ →
    E.o (tgtCtx W Δ φ γ) = tgtCtx W Γ (E.r φ) (E.o γ)
  nat : ∀ {γ φ}, ObCtx W Δ γ → ArCtx W Δ φ → ∀ e,
    E.c γ (act (mCtx W Δ φ) e) = act (mCtx W Γ (E.r φ)) (E.c (tgtCtx W Δ φ γ) e)
  bd : ∀ {γ}, ObCtx W Δ γ → ∀ e, E.c γ (bd W Δ γ e) = bd W Γ (E.o γ) (E.c γ e)

variable {W} {Γ Δ : Ctx S} {A A' B C : Ty S} {a b d p s t t' : Tm S} {E : Change H K}

theorem GoodTy.pull (hE : GoodChange W E Δ Γ) (h : TyPull E (eval W A) (eval W A'))
    (hA : GoodTy W Γ A) : GoodTy W Δ A' where
  ob hγ hφ ha hα := by
    rw [h.ob, h.tgt, hE.tgt hγ hφ]
    exact hA.ob (hE.ob hγ) (hE.ar hφ) ((h.ob _ _).1 ha) ((h.ar _).1 hα)
  nat hγ hφ ha hα e x := by
    rw [h.D, h.D, h.m, h.tgt, hE.nat hγ hφ, hE.tgt hγ hφ]
    exact hA.nat (hE.ob hγ) (hE.ar hφ) ((h.ob _ _).1 ha) ((h.ar _).1 hα) _ _
  bd hγ ha e x := by
    rw [h.D, h.D, hE.bd hγ]
    exact hA.bd (hE.ob hγ) ((h.ob _ _).1 ha) _ _

theorem GoodTm.pull (hE : GoodChange W E Δ Γ) (h : TyPull E (eval W A) (eval W A'))
    (k : TmPull E (eval W t) (eval W t')) (ht : GoodTm W Γ t A) : GoodTm W Δ t' A' where
  ob hγ := by rw [h.ob, k.ob]; exact ht.ob (hE.ob hγ)
  ar hφ := by rw [h.ar, k.ar]; exact ht.ar (hE.ar hφ)
  tgt hγ hφ := by rw [h.tgt, k.ob, k.ob, k.ar, hE.tgt hγ hφ]; exact ht.tgt (hE.ob hγ) (hE.ar hφ)
  nat hγ hφ e := by
    rw [h.m, k.ch, k.ch, k.ar, hE.nat hγ hφ, hE.tgt hγ hφ]
    exact ht.nat (hE.ob hγ) (hE.ar hφ) _
  bd hγ e := by rw [h.D, k.ob, k.ch, k.ch, hE.bd hγ]; exact ht.bd (hE.ob hγ) _

/-! ### Weakening -/

theorem goodChange_wk : GoodChange W (renChange H K Nat.succ) (B :: Γ) Γ :=
  ⟨fun h => h.2, fun h => h.2, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem GoodTy.wk (h : GoodTy W Γ A) : GoodTy W (B :: Γ) A.wk := h.pull goodChange_wk (wk_ty W A)

theorem GoodTm.wk (h : GoodTm W Γ t A) : GoodTm W (B :: Γ) t.wk A.wk :=
  h.pull goodChange_wk (wk_ty W A) (wk_tm W t)

theorem GoodTm.var_zero : GoodTm W (A :: Γ) (.var 0) A.wk where
  ob h := ((wk_ty W A).ob _ _).2 h.1
  ar h := ((wk_ty W A).ar _).2 h.1
  tgt _ _ := ((wk_ty W A).tgt _ _ _).symm
  nat {γ φ} _ _ e := by rw [(wk_ty W A).m]; rfl
  bd _ _ := (wk_ty W A).D _ _ _ _

/-! ### Substitution -/

/-- Fill in a term for the newest variable. -/
def Change.snoc (E : Change H K) (t : TmDen H K) : Change H K where
  o γ := cons (t.ob γ) (E.o γ)
  r φ := cons (t.ar φ) (E.r φ)
  c γ e := push (t.ch γ e) (E.c γ e)
  r_one := by rw [map_one, E.r_one, cons_one]
  c_zero γ := by rw [map_zero, E.c_zero, Chain.push_zero]

theorem subChange_cons (σ : Nat → Tm S) (t : Tm S) :
    subChange W (cons t σ) = (subChange W σ).snoc (eval W t) := by
  refine Change.ext (funext fun γ => funext fun i => ?_) (funext fun γ => funext fun i => ?_)
    (funext fun γ => funext fun e => Prod.ext rfl (funext fun i => ?_))
  all_goals cases i <;> rfl

theorem goodChange_var : GoodChange W (subChange (S := S) W .var) Γ Γ :=
  ⟨fun h => h, fun h => h, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem GoodChange.snoc (hE : GoodChange W E Δ Γ) (h : TyPull E (eval W A) (eval W A'))
    (ht : GoodTm W Δ t A') : GoodChange W (E.snoc (eval W t)) Δ (A :: Γ) where
  ob hγ := ⟨(h.ob _ _).1 (ht.ob hγ), hE.ob hγ⟩
  ar hφ := ⟨(h.ar _).1 (ht.ar hφ), hE.ar hφ⟩
  tgt hγ hφ := congrArg₂ cons ((ht.tgt hγ hφ).trans (h.tgt _ _ _)) (hE.tgt hγ hφ)
  nat hγ hφ e := by
    refine (congrArg₂ push ((ht.nat hγ hφ e).trans ?_) (hE.nat hγ hφ e)).trans
      (act_push _ _ _ _).symm
    rw [h.m]; rfl
  bd hγ e := congrArg₂ push ((ht.bd hγ e).symm.trans (h.D _ _ _ _)) (hE.bd hγ e)

theorem pull_inst (k : Kind) (t : Exp S k) (a : Tm S) :
    Pull ((subChange (S := S) W .var).snoc (eval W a)) (eval W t) (eval W (t.subst (inst a))) := by
  rw [← subChange_cons]; exact pull_subst W t _

theorem goodChange_inst (ha : GoodTm W Γ a A) :
    GoodChange W ((subChange (S := S) W .var).snoc (eval W a)) Γ (A :: Γ) := by
  refine goodChange_var.snoc ?_ ha
  have := sub_ty W A .var
  rwa [Exp.subst_var] at this

theorem goodChange_inst₂ (hb : GoodTm W Γ b A) (hp : GoodTm W Γ p (.id A a b)) :
    GoodChange W (((subChange (S := S) W .var).snoc (eval W b)).snoc (eval W p)) Γ
      (pathCtx Γ A a) := by
  refine (goodChange_inst hb).snoc ?_ hp
  have : TyPull _ _ _ := pull_inst (W := W) .ty (.id A.wk a.wk (.var 0)) b
  simpa only [Exp.subst, Exp.wk_inst, cons_zero] using this

theorem pull_inst₂ (k : Kind) (t : Exp S k) (b p : Tm S) :
    Pull (((subChange (S := S) W .var).snoc (eval W b)).snoc (eval W p)) (eval W t)
      (eval W (t.subst (inst₂ b p))) := by
  rw [← subChange_cons, ← subChange_cons]; exact pull_subst W t _

theorem GoodTy.inst (hB : GoodTy W (A :: Γ) B) (ha : GoodTm W Γ a A) :
    GoodTy W Γ (B.subst (inst a)) := hB.pull (goodChange_inst ha) (pull_inst .ty B a)

theorem GoodTy.inst₂ (hC : GoodTy W (pathCtx Γ A a) C) (hb : GoodTm W Γ b A)
    (hp : GoodTm W Γ p (.id A a b)) : GoodTy W Γ (C.subst (inst₂ b p)) :=
  hC.pull (goodChange_inst₂ hb hp) (pull_inst₂ .ty C b p)

/-! ## The type formers -/

theorem goodTy_base (d : K →+ K) (hs : ∀ (h : H) (k : K), d (h • k) = h • d k)
    (hd : ∀ k, d (d k) = 0) (h : eval W A = base d) : GoodTy W Γ A := by
  constructor <;> rw [h]
  · exact fun _ _ _ _ => trivial
  · exact fun _ _ _ _ _ x => funext fun f => hs _ (x f)
  · exact fun _ _ _ x => funext fun f => hd (x f)

theorem GoodTy.sig (hA : GoodTy W Γ A) (hB : GoodTy W (A :: Γ) B) : GoodTy W Γ (.sig A B) where
  ob {γ φ a α} hγ hφ ha hα := ⟨hA.ob hγ hφ ha.1 hα.1,
    hB.ob (γ := cons (Chain.fst a) γ) (φ := cons (Chain.fst α) φ) ⟨ha.1, hγ⟩ ⟨hα.1, hφ⟩ ha.2 hα.2⟩
  nat {γ φ a α} hγ hφ ha hα e x := by
    have := hB.nat (γ := cons (Chain.fst a) γ) (φ := cons (Chain.fst α) φ) ⟨ha.1, hγ⟩
      ⟨hα.1, hφ⟩ ha.2 hα.2 (push (Chain.fst x) e) (Chain.snd x)
    rw [show mCtx W (A :: Γ) (cons (Chain.fst α) φ) =
      cons ((eval W A).m φ (Chain.fst α)) (mCtx W Γ φ) from rfl, act_push] at this
    exact (congrArg₂ Chain.pair (hA.nat hγ hφ ha.1 hα.1 e (Chain.fst x)) this).trans
      (pair_smul _ _ _ _)
  bd {γ a} hγ ha e x :=
    (congrArg₂ Chain.pair (hA.bd hγ ha.1 e (Chain.fst x))
      (hB.bd (γ := cons (Chain.fst a) γ) ⟨ha.1, hγ⟩ ha.2 (push (Chain.fst x) e)
        (Chain.snd x))).trans Chain.pair_zero

/-- Along a path the differential changes by the multiplier of the path. -/
theorem GoodTy.path (hA : GoodTy W Γ A) {γ : Pts H} {a b q : Val H} (hγ : ObCtx W Γ γ)
    (ha : (eval W A).ob γ a) (hq : (eval W A).ar q) (e : (eval W A).tgt 1 q a = b) (x : Env K)
    (y : Val K) : (eval W A).D γ a (x, (eval W A).m 1 q • y) =
      (eval W A).m 1 q • (eval W A).D γ b (x, y) := by
  have := hA.nat hγ (ArCtx.one Γ) ha hq x y
  rwa [mCtx_one, act_one, tgtCtx_one, e] at this

theorem split (f : Env K × Val K →+ Val K) (e : Env K) (x y : Val K) :
    f (0, x - y) = f (e, x) - f (e, y) := by
  rw [← map_sub, Prod.mk_sub_mk, sub_self]

/-- The value of a path from `a` to `b`, moved by the differential. -/
theorem id_boundary (hA : GoodTy W Γ A) (ha : GoodTm W Γ a A) (hb : GoodTm W Γ b A) {γ q}
    (hγ : ObCtx W Γ γ) (hq : (eval W (.id A a b)).ob γ q) (e : Env K) :
    (eval W A).D γ ((eval W a).ob γ)
        (0, (eval W A).m 1 q • (eval W b).ch γ e - (eval W a).ch γ e) =
      (eval W A).m 1 q • (eval W b).ch γ (bd W Γ γ e) - (eval W a).ch γ (bd W Γ γ e) := by
  rw [split _ e, hA.path hγ (ha.ob hγ) hq.1 hq.2, hb.bd hγ, ha.bd hγ]

theorem GoodTy.id (hA : GoodTy W Γ A) (ha : GoodTm W Γ a A) (hb : GoodTm W Γ b A) :
    GoodTy W Γ (.id A a b) where
  ob {γ φ q α} hγ hφ hq _ := by
    have L := lawful W A
    have hα := ha.ar hφ
    have hβ := hb.ar hφ
    refine ⟨L.ar_mul (L.ar_mul (L.ar_inv hα) hq.1) hβ, ?_⟩
    change (eval W A).tgt 1 (((eval W a).ar φ)⁻¹ * q * (eval W b).ar φ) _ = _
    rw [ha.tgt hγ hφ, hb.tgt hγ hφ, ← L.tgt_mul, ← hq.2, ← L.tgt_mul, mul_one, one_mul,
      mul_assoc, mul_inv_cancel_left]
  nat {γ φ q α} hγ hφ hq _ e x := by
    have L := lawful W A
    have k := hA.nat hγ hφ (ha.ob hγ) (ha.ar hφ) 0 x
    rw [act_zero, ← ha.tgt hγ hφ] at k
    change (eval W A).m 1 q • (eval W b).ch γ _ - (eval W a).ch γ _ -
      (eval W A).D γ ((eval W a).ob γ) (0, (eval W A).m φ ((eval W a).ar φ) • x) =
      (eval W A).m φ ((eval W a).ar φ) • ((eval W A).m 1 (((eval W a).ar φ)⁻¹ * q *
        (eval W b).ar φ) • (eval W b).ch (tgtCtx W Γ φ γ) e - (eval W a).ch (tgtCtx W Γ φ γ) e -
          (eval W A).D (tgtCtx W Γ φ γ) ((eval W a).ob (tgtCtx W Γ φ γ)) (0, x))
    rw [k, ha.nat hγ hφ, hb.nat hγ hφ, smul_sub, smul_sub, smul_smul, smul_smul, ← L.m_mul,
      ← L.m_mul, mul_one, one_mul, mul_assoc, mul_inv_cancel_left]
  bd {γ q} hγ hq e x := by
    change (eval W A).m 1 q • (eval W b).ch γ (Coef.bd W Γ γ e) -
      (eval W a).ch γ (Coef.bd W Γ γ e) - (eval W A).D γ ((eval W a).ob γ) (0,
        (eval W A).m 1 q • (eval W b).ch γ e - (eval W a).ch γ e -
          (eval W A).D γ ((eval W a).ob γ) (0, x)) = 0
    have k := hA.bd hγ (ha.ob hγ) 0 x
    rw [bd_zero] at k
    rw [split _ 0, k, sub_zero, id_boundary hA ha hb hγ hq, sub_self]

/-! ## The terms -/

omit [DistribMulAction H K] in
theorem TmDen.ext {s t : TmDen H K} (h₁ : s.ob = t.ob) (h₂ : s.ar = t.ar)
    (h₃ : s.ch = t.ch) : s = t := by
  cases s; cases t; cases h₁; cases h₂; cases h₃; rfl

/-- Along a trivial path nothing changes. -/
theorem eval_J_unit (h : eval W p = unit) : eval W (.J C a d b p) = eval W d := by
  have L := lawful W C
  have e : along (1 : Val H) = 1 := by rw [along, cons_one, cons_one]
  refine TmDen.ext (funext fun γ => ?_) rfl (funext fun γ => AddMonoidHom.ext fun x => ?_)
  · change (eval W C).tgt (along ((eval W p).ob γ)) 1 _ = _
    rw [h]
    change (eval W C).tgt (along 1) 1 _ = _
    rw [e, L.tgt_one]
  · change ((eval W C).m (along ((eval W p).ob γ)) 1)⁻¹ • ((eval W d).ch γ x +
      (eval W C).D _ _ (edgeEnv ((eval W p).ch γ x), 0)) = _
    rw [h]
    change ((eval W C).m (along 1) 1)⁻¹ • (_ + (eval W C).D _ _ (edgeEnv 0, 0)) = _
    rw [e, L.m_one, inv_one, one_smul, edgeEnv, Chain.push_zero, Chain.push_zero,
      ← Prod.zero_eq_mk, map_zero, add_zero]

/-- In a type like the base transport does nothing. -/
theorem eval_J_base {d' : K →+ K} (h : eval W C = base d') :
    eval W (.J C a d b p) = eval W d := by
  refine TmDen.ext (funext fun γ => ?_) rfl (funext fun γ => AddMonoidHom.ext fun x => ?_)
  · change (eval W C).tgt _ 1 _ = _
    rw [h]; rfl
  · change ((eval W C).m _ 1)⁻¹ • ((eval W d).ch γ x + (eval W C).D _ _ (_, 0)) = _
    rw [h]
    change (1 : Val H)⁻¹ • ((eval W d).ch γ x + fun _ => d' 0) = _
    rw [map_zero, inv_one, one_smul]
    exact add_zero _

theorem eval_fst_pair (B : Ty S) : eval W (.fst (.pair B a b)) = eval W a := rfl

theorem eval_snd_pair (B : Ty S) : eval W (.snd (.pair B a b)) = eval W b := rfl

/-- A computation step: a trivial path between terms with the same denotation. -/
theorem GoodTm.step (h : eval W t = unit) (e : eval W a = eval W b) :
    GoodTm W Γ t (.id A a b) := by
  have L := lawful W A
  have m : (eval W A).m 1 1 = 1 := L.m_one
  have z : ∀ (γ : Pts H) (c : Val H) , (eval W A).D γ c (0, 0) = 0 := fun γ c =>
    map_zero ((eval W A).D γ c)
  constructor <;> rw [h]
  · exact fun _ => ⟨L.ar_one, by rw [← e]; exact L.tgt_one _⟩
  · exact fun _ => rfl
  · intro γ φ _ _
    change 1 = ((eval W a).ar φ)⁻¹ * 1 * (eval W b).ar φ
    rw [e, mul_one, inv_mul_cancel]
  · exact fun _ _ _ => (smul_zero _).symm
  · intro γ _ x
    change (eval W A).m 1 1 • (eval W b).ch γ x - (eval W a).ch γ x - (eval W A).D _ _ (0, 0) = 0
    rw [m, one_smul, e, z, sub_self, sub_zero]

theorem GoodTm.congr (e : eval W t = eval W a) (ha : GoodTm W Γ a A) : GoodTm W Γ t A := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ha
  constructor <;> rw [e] <;> assumption

theorem GoodTm.refl : GoodTm W Γ (.refl a) (.id A a a) := .step rfl rfl

theorem GoodTm.pair (ha : GoodTm W Γ a A) (hb : GoodTm W Γ b (B.subst (DependentPath.inst a))) :
    GoodTm W Γ (.pair B a b) (.sig A B) := by
  have T : TyPull _ _ _ := pull_inst (W := W) .ty B a
  exact
  { ob := fun hγ => ⟨ha.ob hγ, (T.ob _ _).1 (hb.ob hγ)⟩
    ar := fun hφ => ⟨ha.ar hφ, (T.ar _).1 (hb.ar hφ)⟩
    tgt := fun hγ hφ => congrArg₂ Chain.pair (ha.tgt hγ hφ) ((hb.tgt hγ hφ).trans (T.tgt _ _ _))
    nat := fun hγ hφ e => (congrArg₂ Chain.pair (ha.nat hγ hφ e)
      ((hb.nat hγ hφ e).trans (by rw [T.m]; rfl))).trans (pair_smul _ _ _ _)
    bd := fun hγ e => congrArg₂ Chain.pair (ha.bd hγ e)
      ((T.D _ _ _ _).symm.trans (hb.bd hγ e)) }

theorem GoodTm.fst (hs : GoodTm W Γ s (.sig A B)) : GoodTm W Γ (.fst s) A where
  ob hγ := (hs.ob hγ).1
  ar hφ := (hs.ar hφ).1
  tgt hγ hφ := congrArg Chain.fst (hs.tgt hγ hφ)
  nat hγ hφ e := congrArg Chain.fst (hs.nat hγ hφ e)
  bd hγ e := congrArg Chain.fst (hs.bd hγ e)

theorem GoodTm.snd (hs : GoodTm W Γ s (.sig A B)) :
    GoodTm W Γ (.snd s) (B.subst (DependentPath.inst (.fst s))) := by
  have T : TyPull _ _ _ := pull_inst (W := W) .ty B (.fst s)
  exact
  { ob := fun hγ => (T.ob _ _).2 (hs.ob hγ).2
    ar := fun hφ => (T.ar _).2 (hs.ar hφ).2
    tgt := fun hγ hφ => (congrArg Chain.snd (hs.tgt hγ hφ)).trans (T.tgt _ _ _).symm
    nat := fun hγ hφ e => (congrArg Chain.snd (hs.nat hγ hφ e)).trans (by rw [T.m]; rfl)
    bd := fun hγ e => (T.D _ _ _ _).trans (congrArg Chain.snd (hs.bd hγ e)) }

/-- **Path induction.** -/
theorem GoodTm.J (ha : GoodTm W Γ a A) (hb : GoodTm W Γ b A)
    (hC : GoodTy W (pathCtx Γ A a) C) (hp : GoodTm W Γ p (.id A a b))
    (hd : GoodTm W Γ d (C.subst (DependentPath.inst₂ a (.refl a)))) :
    GoodTm W Γ (.J C a d b p) (C.subst (DependentPath.inst₂ b p)) := by
  have L := lawful W C
  have Ea := goodChange_inst₂ ha .refl
  have Eb := goodChange_inst₂ hb hp
  have Pa : TyPull _ _ _ := pull_inst₂ (W := W) .ty C a (.refl a)
  have Pb : TyPull _ _ _ := pull_inst₂ (W := W) .ty C b p
  -- the arrow along the path, from `(a, refl a)` to `(b, p)`
  have aw (x : Val H) : (eval W a.wk).ar (cons x 1) = 1 :=
    ((wk_tm W a).ar _).trans (map_one (eval W a).ar)
  have hu {γ} (hγ : ObCtx W Γ γ) : ArCtx W (pathCtx Γ A a) (along ((eval W p).ob γ)) :=
    ⟨_root_.rfl, (hp.ob hγ).1, ArCtx.one Γ⟩
  have ho {γ} (hγ : ObCtx W Γ γ) : (eval W C).ob (start ((eval W a).ob γ) γ) ((eval W d).ob γ) :=
    (Pa.ob _ _).1 (hd.ob hγ)
  have tu {γ} (hγ : ObCtx W Γ γ) :
      tgtCtx W (pathCtx Γ A a) (along ((eval W p).ob γ)) (start ((eval W a).ob γ) γ) =
        cons ((eval W p).ob γ) (cons ((eval W b).ob γ) γ) := by
    refine congrArg₂ cons ?_ (congrArg₂ cons (hp.ob hγ).2 (tgtCtx_one Γ γ))
    change ((eval W a.wk).ar (cons _ 1))⁻¹ * 1 * (eval W p).ob γ = _
    rw [aw, inv_one, one_mul, one_mul]
  -- it is natural
  have sq {γ φ} (hγ : ObCtx W Γ γ) (hφ : ArCtx W Γ φ) :
      (cons 1 (cons ((eval W a).ar φ) φ) : Pts H) * along ((eval W p).ob (tgtCtx W Γ φ γ)) =
        along ((eval W p).ob γ) * cons ((eval W p).ar φ) (cons ((eval W b).ar φ) φ) := by
    have e : (eval W p).ob (tgtCtx W Γ φ γ) =
      ((eval W a).ar φ)⁻¹ * (eval W p).ob γ * (eval W b).ar φ := hp.tgt hγ hφ
    have e' : (eval W p).ar φ = 1 := hp.ar hφ
    rw [e, e', along, along, ← cons_mul, ← cons_mul, ← cons_mul, ← cons_mul, mul_one, one_mul,
      mul_assoc, mul_inv_cancel_left, mul_one]
  constructor
  · intro γ hγ
    rw [Pb.ob]
    have := hC.ob (Ea.ob hγ) (hu hγ) (ho hγ) L.ar_one
    exact (congrArg (fun γ => (eval W C).ob γ _) (tu hγ)).mp this
  · exact fun hφ => (Pb.ar _).2 ((Pa.ar _).1 (hd.ar hφ))
  · intro γ φ hγ hφ
    rw [Pb.tgt]
    change (eval W C).tgt (along ((eval W p).ob (tgtCtx W Γ φ γ))) 1
      ((eval W d).ob (tgtCtx W Γ φ γ)) = (eval W C).tgt (cons ((eval W p).ar φ)
        (cons ((eval W b).ar φ) φ)) ((eval W d).ar φ)
          ((eval W C).tgt (along ((eval W p).ob γ)) 1 ((eval W d).ob γ))
    rw [hd.tgt hγ hφ, Pa.tgt, ← L.tgt_mul, ← L.tgt_mul, one_mul, mul_one]
    exact congrArg (fun φ => (eval W C).tgt φ _ _) (sq hγ hφ)
  · intro γ φ hγ hφ e
    have k := hC.nat (Ea.ob hγ) (Ea.ar hφ) (ho hγ) ((Pa.ar _).1 (hd.ar hφ))
      (edgeEnv ((eval W p).ch (tgtCtx W Γ φ γ) e)) 0
    rw [← Ea.tgt hγ hφ, ← Pa.tgt, ← hd.tgt hγ hφ, smul_zero] at k
    have c : act (mCtx W (pathCtx Γ A a) (cons 1 (cons ((eval W a).ar φ) φ)))
        (edgeEnv ((eval W p).ch (tgtCtx W Γ φ γ) e)) =
          edgeEnv ((eval W p).ch γ (act (mCtx W Γ φ) e)) := by
      rw [hp.nat hγ hφ e]
      refine (act_push _ _ _ _).trans (congrArg₂ push (smul_zero _) ?_)
      exact (act_push _ _ _ _).trans (congrArg (push _) (act_zero _))
    have k := (congrArg (fun x => (eval W C).D (start ((eval W a).ob γ) γ) ((eval W d).ob γ)
      (x, 0)) c).symm.trans k
    have m := congrArg (fun φ' => (eval W C).m φ' ((eval W d).ar φ)) (sq hγ hφ)
    have m₁ := L.m_mul (cons 1 (cons ((eval W a).ar φ) φ))
      (along ((eval W p).ob (tgtCtx W Γ φ γ))) ((eval W d).ar φ) 1
    have m₂ := L.m_mul (along ((eval W p).ob γ))
      (cons ((eval W p).ar φ) (cons ((eval W b).ar φ) φ)) 1 ((eval W d).ar φ)
    rw [mul_one] at m₁
    rw [one_mul] at m₂
    have m := m₁.symm.trans (m.trans m₂)
    rw [Pb.m]
    change ((eval W C).m (along ((eval W p).ob γ)) 1)⁻¹ • ((eval W d).ch γ (act (mCtx W Γ φ) e) +
      (eval W C).D (start ((eval W a).ob γ) γ) ((eval W d).ob γ)
        (edgeEnv ((eval W p).ch γ (act (mCtx W Γ φ) e)), 0)) =
      (eval W C).m (cons ((eval W p).ar φ) (cons ((eval W b).ar φ) φ)) ((eval W d).ar φ) •
        ((eval W C).m (along ((eval W p).ob (tgtCtx W Γ φ γ))) 1)⁻¹ • (_ + (eval W C).D
          (start ((eval W a).ob (tgtCtx W Γ φ γ)) (tgtCtx W Γ φ γ)) _ (edgeEnv _, 0))
    rw [k, hd.nat hγ hφ, Pa.m, inv_smul_eq_iff, smul_smul, smul_smul]
    have m' : (eval W C).m (along ((eval W p).ob γ)) 1 * (eval W C).m
        (cons ((eval W p).ar φ) (cons ((eval W b).ar φ) φ)) ((eval W d).ar φ) *
          ((eval W C).m (along ((eval W p).ob (tgtCtx W Γ φ γ))) 1)⁻¹ =
        (eval W C).m (cons 1 (cons ((eval W a).ar φ) φ)) ((eval W d).ar φ) :=
      mul_inv_eq_of_eq_mul m.symm
    rw [m', smul_add]; rfl
  · intro γ hγ e
    rw [Pb.D]
    have L' := lawful W A
    -- the value of the path and its boundary
    let P := (eval W p).ch γ e
    let P' := (eval W p).ch γ (Coef.bd W Γ γ e)
    let π := (eval W A).m 1 ((eval W p).ob γ)
    let D := (eval W C).D (start ((eval W a).ob γ) γ) ((eval W d).ob γ)
    let δ := (eval W A).D γ ((eval W a).ob γ) (0, P)
    have hP : π • (eval W b).ch γ e - (eval W a).ch γ e - δ = P' := hp.bd hγ e
    have hD : D (push 0 (push ((eval W a).ch γ e) e), (eval W d).ch γ e) =
        (eval W d).ch γ (Coef.bd W Γ γ e) := (Pa.D _ _ _ _).symm.trans (hd.bd hγ e)
    have aw0 : (eval W a.wk).ch (cons ((eval W a).ob γ) γ) (push P 0) = 0 :=
      ((wk_tm W a).ch _ _).trans (map_zero _)
    have hB : D (push P (push δ 0), D (edgeEnv P, 0)) = 0 := by
      have := hC.bd (Ea.ob hγ) (ho hγ) (edgeEnv P) 0
      refine (congrArg (fun x => D (x, D (edgeEnv P, 0))) ?_).trans this
      refine congrArg₂ push ?_ (congrArg₂ push _root_.rfl (bd_zero Γ γ).symm)
      change P = (eval W A.wk).m 1 1 • P - (eval W a.wk).ch (cons ((eval W a).ob γ) γ) (push P 0) -
        (eval W A.wk).D _ _ (0, 0)
      rw [aw0, (lawful W A.wk).m_one, one_smul, sub_zero, ← Prod.zero_eq_mk, map_zero, sub_zero]
    let y := (eval W (.J C a d b p)).ch γ e
    have hy : (eval W C).m (along ((eval W p).ob γ)) 1 • y =
        (eval W d).ch γ e + D (edgeEnv P, 0) := smul_inv_smul _ _
    have k := hC.nat (Ea.ob hγ) (hu hγ) (ho hγ) L.ar_one
      (push P (push ((eval W b).ch γ e) e)) y
    have k := (congrArg (fun γ' => (eval W C).m (along ((eval W p).ob γ)) 1 •
      (eval W C).D γ' _ _) (tu hγ)).symm.trans k.symm
    change _ = ((eval W C).m (along ((eval W p).ob γ)) 1)⁻¹ •
      ((eval W d).ch γ (Coef.bd W Γ γ e) + D (edgeEnv P', 0))
    refine eq_inv_smul_iff.2 (k.trans ?_)
    have c : act (mCtx W (pathCtx Γ A a) (along ((eval W p).ob γ)))
        (push P (push ((eval W b).ch γ e) e)) = push P (push (π • (eval W b).ch γ e) e) := by
      refine (act_push _ _ _ _).trans (congrArg₂ push ?_ ((act_push _ _ _ _).trans ?_))
      · change (eval W A.wk).m (cons ((eval W p).ob γ) 1) ((eval W a.wk).ar (cons _ 1)) • P = P
        rw [aw, (wk_ty W A).m]
        exact (congrArg (· • P) L'.m_one).trans (one_smul _ P)
      · change push _ (act (mCtx W Γ 1) e) = _
        rw [mCtx_one, act_one]; rfl
    refine (congrArg₂ (fun x y => D (x, y)) c hy).trans ?_
    have s : ((push P (push (π • (eval W b).ch γ e) e), (eval W d).ch γ e + D (edgeEnv P, 0)) :
        Env K × Val K) = (push 0 (push ((eval W a).ch γ e) e), (eval W d).ch γ e) +
          ((edgeEnv P', 0) + (push P (push δ 0), D (edgeEnv P, 0))) := by
      refine Prod.ext ?_ ?_
      · change _ = push 0 (push _ e) + (push 0 (push _ 0) + push P (push δ 0))
        rw [← Chain.push_add, ← Chain.push_add, ← Chain.push_add, ← Chain.push_add, ← hP]
        refine congrArg₂ push (by simp) (congrArg₂ push (by abel) (by simp))
      · change _ = _ + (0 + _)
        rw [zero_add]
    exact (congrArg D s).trans (by rw [map_add, map_add, hD, hB, add_zero])

/-! ## Base paths -/

/-- The holonomy of a base path. -/
def Data.holPath (W : Data G H K) : {v w : G.Vertex} → BasePath G v w → H
  | _, _, .edge e => W.hol e
  | _, _, .refl _ => 1
  | _, _, .symm p => (W.holPath p)⁻¹
  | _, _, .trans p q => W.holPath p * W.holPath q

/-- The weight of a base path.  The weight of a path that comes after `p` is moved by the holonomy
of `p`. -/
def Data.edges (W : Data G H K) : {v w : G.Vertex} → BasePath G v w → K
  | _, _, .edge e => W.edge e
  | _, _, .refl _ => 0
  | _, _, .symm p => - ((W.holPath p)⁻¹ • W.edges p)
  | _, _, .trans p q => W.edges p + W.holPath p • W.edges q

theorem Data.d_edges {v w : G.Vertex} (p : BasePath G v w) : W.d (W.edges p) = 0 := by
  induction p with
  | edge e => exact W.d_edge e
  | refl => exact map_zero _
  | symm p ih => rw [Data.edges, map_neg, W.d_smul, ih, smul_zero, neg_zero]
  | trans p q ih ih' => rw [Data.edges, map_add, W.d_smul, ih, ih', smul_zero, add_zero]

/-- The data respect the relations: the two sides of a relation have the same holonomy, and the
differential of the weight of the relation is the difference of their weights. -/
def Data.Respects (W : Data G H K) (R : Relations G) : Prop :=
  ∀ ⦃v w⦄ ⦃p q : BasePath G v w⦄, R v w p q →
    W.holPath p = W.holPath q ∧ W.d (W.rel p q) = W.edges p - W.edges q

/-- The denotation of a closed path with holonomy `h` and weight `k`. -/
def constDen (h : H) (k : K) : TmDen H K := ⟨fun _ _ => h, 1, fun _ => const k⟩

theorem const_smul (h : H) (k : K) (e : Env K) :
    ((fun _ => h : Val H) • const k e : Val K) = const (h • k) e :=
  funext fun _ => map_zsmul (DistribSMul.toAddMonoidHom K h) e.1 k

/-- **The denotation of a base path** is its holonomy and its weight. -/
theorem eval_quote {v w : G.Vertex} (p : BasePath G v w) :
    eval W (quote S p) = constDen (W.holPath p) (W.edges p) := by
  induction p with
  | edge e => rfl
  | refl v =>
      exact TmDen.ext rfl rfl (funext fun _ => AddMonoidHom.ext fun e => funext fun _ =>
        (zsmul_zero e.1).symm)
  | @symm v w p ih =>
      refine TmDen.ext (funext fun γ => ?_) rfl (funext fun γ => AddMonoidHom.ext fun e => ?_)
      · change ((eval W (quote S p)).ob γ)⁻¹ * 1 * 1 = _
        rw [ih, mul_one, mul_one]; rfl
      · change ((eval W (quote S p)).ob γ)⁻¹ • ((0 : Val K) + ((1 : Val H) • (0 : Val K) -
          (eval W (quote S p)).ch γ e - (base W.d).D _ _ (0, 0))) = _
        rw [ih, ← Prod.zero_eq_mk, map_zero, smul_zero, zero_add, zero_sub, sub_zero, smul_neg]
        refine (congrArg Neg.neg (const_smul (W.holPath p)⁻¹ (W.edges p) e)).trans ?_
        exact funext fun _ => (zsmul_neg _ e.1).symm
  | @trans v w x p q ih ih' =>
      refine TmDen.ext (funext fun γ => ?_) ?_ (funext fun γ => AddMonoidHom.ext fun e => ?_)
      · change (1 : Val H)⁻¹ * (eval W (quote S p)).ob γ * (eval W (quote S q)).ob γ = _
        rw [ih, ih', inv_one, one_mul]; rfl
      · change (eval W (quote S p)).ar = _
        rw [ih]; rfl
      · change (1 : Val H)⁻¹ • ((eval W (quote S p)).ch γ e + ((eval W (quote S p)).ob γ •
          (eval W (quote S q)).ch γ e - 0 - (base W.d).D _ _ (0, 0))) = _
        rw [ih, ih', ← Prod.zero_eq_mk, map_zero, sub_zero, sub_zero, inv_one, one_smul]
        refine (congrArg (_ + ·) (const_smul (W.holPath p) (W.edges q) e)).trans ?_
        exact funext fun _ => (zsmul_add _ _ _).symm

/-- A closed path with holonomy `h` and a weight without boundary is a term of `id base a b`. -/
theorem goodTm_path {v w : G.Vertex} {h : H} {k : K} (hk : W.d k = 0)
    (e : eval W t = constDen h k) : GoodTm W Γ t (.id .base (.vertex v) (.vertex w)) := by
  constructor <;> rw [e]
  · exact fun _ => ⟨trivial, rfl⟩
  · exact fun _ => rfl
  · intro γ φ _ _
    change (fun _ => h) = (1 : Val H)⁻¹ * (fun _ => h) * 1
    rw [inv_one, one_mul, mul_one]
  · exact fun _ _ _ => (one_smul (Val H) _).symm
  · intro γ _ x
    change (_ : Val H) • (0 : Val K) - 0 - (fun _ => W.d (x.1 • k)) =
      fun _ => (bd W Γ γ x).1 • k
    rw [bd_fst, smul_zero, sub_zero, zero_sub]
    refine funext fun _ => ?_
    change - W.d (x.1 • k) = (0 : ℤ) • k
    rw [map_zsmul, hk, zsmul_zero, zero_zsmul, neg_zero]

/-! ## Soundness -/

variable {R : Relations G}

theorem GoodTy.base : GoodTy W Γ (.base : Ty S) := goodTy_base W.d W.d_smul W.d_d rfl

theorem GoodTy.fam {F : S.Sym} : GoodTy W Γ (.fam F a) := goodTy_base W.d W.d_smul W.d_d rfl

/-- A term with trivial denotation in a type like the base. -/
theorem goodTm_unit (hA : eval W A = Coef.base W.d) (ht : eval W t = unit) : GoodTm W Γ t A := by
  constructor <;> rw [ht, hA]
  · exact fun _ => trivial
  · exact fun _ => trivial
  · exact fun _ _ => rfl
  · exact fun _ _ _ => (smul_zero _).symm
  · exact fun _ _ => funext fun _ => map_zero W.d

/-- What soundness says about each judgement. -/
def Good (W : Data G H K) : Judgement S → Prop
  | ctx Γ => ∀ i A, Lookup Γ i A → GoodTy W Γ A ∧ GoodTm W Γ (.var i) A
  | ty Γ A => GoodTy W Γ A
  | tm Γ t A => GoodTy W Γ A ∧ GoodTm W Γ t A

/-- **Soundness.** -/
theorem _root_.ComputationalPaths.DependentPath.Derivable.coef (hS : S.Basic) (hW : W.Respects R)
    {j : Judgement S} (h : Derivable R j) : Good W j := by
  have hq {Γ : Ctx S} {v w : G.Vertex} (p : BasePath G v w) :
      GoodTm W Γ (quote S p) (.id .base (.vertex v) (.vertex w)) :=
    goodTm_path (Data.d_edges p) (eval_quote p)
  have hv {Γ : Ctx S} (v : G.Vertex) : GoodTm W Γ (.vertex v) .base := goodTm_unit rfl rfl
  induction h with
  | nil => exact fun _ _ l => nomatch l
  | cons _ _ iΓ iA =>
      intro i A l
      cases l with
      | zero => exact ⟨GoodTy.wk iA, .var_zero⟩
      | succ l => exact ⟨(iΓ _ _ l).1.wk, (iΓ _ _ l).2.wk⟩
  | base => exact .base
  | fam => exact .fam
  | sig _ _ iA iB => exact GoodTy.sig iA iB
  | id _ _ _ iA ia ib => exact GoodTy.id iA ia.2 ib.2
  | var _ l ih => exact ih _ _ l
  | vertex v => exact ⟨.base, hv v⟩
  | point => exact ⟨.fam, goodTm_unit rfl rfl⟩
  | edge e => exact ⟨.id .base (hv _) (hv _), goodTm_path (W.d_edge e) rfl⟩
  | @rel Γ v w p q _ r =>
      refine ⟨.id (.id .base (hv _) (hv _)) (hq p) (hq q), ?_⟩
      obtain ⟨h, k⟩ := hW r
      constructor
      · intro γ _
        refine ⟨rfl, ?_⟩
        change ((1 : Val H)⁻¹ * (eval W (quote S p)).ob γ * 1) = (eval W (quote S q)).ob γ
        rw [eval_quote, eval_quote, inv_one, one_mul, mul_one]
        exact funext fun _ => h
      · exact fun _ => rfl
      · intro γ φ _ _
        change 1 = ((eval W (quote S p)).ar φ)⁻¹ * 1 * (eval W (quote S q)).ar φ
        rw [eval_quote, eval_quote]
        exact (by simp : (1 : Val H) = 1⁻¹ * 1 * 1)
      · intro γ φ _ _ e
        exact (one_smul (Val H) _).symm
      · intro γ _ e
        change (1 : Val H) • (eval W (quote S q)).ch γ e - (eval W (quote S p)).ch γ e -
          ((_ : Val H) • (0 : Val K) - 0 - (Coef.base W.d).D γ 1 (0, const (W.rel p q) e)) =
            const (W.rel p q) (Coef.bd W Γ γ e)
        rw [eval_quote, eval_quote, one_smul, smul_zero, sub_zero, zero_sub]
        refine funext fun _ => ?_
        change e.1 • W.edges q - e.1 • W.edges p - - W.d (e.1 • W.rel p q) =
          (Coef.bd W Γ γ e).1 • W.rel p q
        rw [bd_fst, map_zsmul, k, zero_zsmul, zsmul_sub]
        abel
  | over => exact ⟨.id .fam (goodTm_unit rfl (eval_J_base rfl)) (goodTm_unit rfl rfl),
      .step rfl (eval_J_base rfl)⟩
  | pair _ _ _ _ iA iB ia ib =>
      exact ⟨GoodTy.sig iA iB, .pair ia.2 ib.2⟩
  | fst _ _ _ iA _ is => exact ⟨iA, .fst is.2⟩
  | snd _ _ _ _ iB is => exact ⟨GoodTy.inst iB (.fst is.2), .snd is.2⟩
  | refl _ _ iA ia => exact ⟨GoodTy.id iA ia.2 ia.2, .refl⟩
  | J _ _ _ _ _ _ iA ia ib ip iC id => exact ⟨iC.inst₂ ib.2 ip.2, .J ia.2 ib.2 iC ip.2 id.2⟩
  | fstBeta _ _ _ _ iA _ ia _ => exact ⟨GoodTy.id iA (.congr (eval_fst_pair _) ia.2) ia.2,
      .step rfl (eval_fst_pair _)⟩
  | sndBeta _ _ _ _ _ _ _ ib =>
      exact ⟨GoodTy.id ib.1 (.congr ((eval_J_unit rfl).trans (eval_snd_pair _)) ib.2) ib.2,
      .step rfl ((eval_J_unit rfl).trans (eval_snd_pair _))⟩
  | @pairEta Γ A B s _ _ _ _ _ is =>
      have e : eval W (.pair B (.fst s) (.snd s)) = eval W s :=
        TmDen.ext (funext fun _ => Chain.pair_eta _) (MonoidHom.ext fun _ => Chain.pair_eta _)
          (funext fun _ => AddMonoidHom.ext fun _ => Chain.pair_eta _)
      exact ⟨GoodTy.id is.1 (.congr e is.2) is.2, .step rfl e⟩
  | jBeta _ _ _ _ _ _ _ id =>
      exact ⟨GoodTy.id id.1 (.congr (eval_J_unit rfl) id.2) id.2, .step rfl (eval_J_unit rfl)⟩
  | triangle _ _ _ _ _ _ _ _ _ _ _ _ _ _ iE iE' =>
      refine ⟨GoodTy.id iE.1 iE.2 iE'.2, .step rfl ?_⟩
      have hs {X : Ty S} {a b p : Tm S} (h : eval W p = unit) :
          eval W (Tm.symm X a b p) = unit := eval_J_unit h
      have hm {X : Ty S} {u a b p : Tm S} (h : eval W p = unit) :
          eval W (Tm.map X u a b p) = unit := eval_J_unit h
      have ht {X : Ty S} {a b c p q : Tm S} (h : eval W p = unit) (h' : eval W q = unit) :
          eval W (Tm.trans X a b c p q) = unit := (eval_J_unit h').trans h
      exact (hm rfl).trans (ht (hs (hm rfl)) (ht (hm rfl) (hm rfl))).symm
  | pi hF => exact absurd hF hS.noFunctions
  | lam hF => exact absurd hF hS.noFunctions
  | app hF => exact absurd hF hS.noFunctions
  | lamBeta hF => exact absurd hF hS.noFunctions
  | fnExt hF => exact absurd hF hS.noFunctions
  | fnExtBeta hF => exact absurd hF hS.noFunctions
  | fnExtRefl hF => exact absurd hF hS.noFunctions
  | fnExtEta hF => exact absurd hF hS.noFunctions
  | fnExtTriangle hF => exact absurd hF hS.noFunctions
  | fnExtReflTriangle hF => exact absurd hF hS.noFunctions
  | univ hU => exact absurd hU hS.noUniverse
  | el hU => exact absurd hU hS.noUniverse
  | code hU => exact absurd hU hS.noUniverse
  | pack hU => exact absurd hU hS.noUniverse
  | unpack hU => exact absurd hU hS.noUniverse
  | unpackPack hU => exact absurd hU hS.noUniverse
  | packUnpack hU => exact absurd hU hS.noUniverse
  | codeTriangle hU => exact absurd hU hS.noUniverse
  | ua hU => exact absurd hU hS.noUniverse
  | uaBeta hU => exact absurd hU hS.noUniverse
  | isSet hT => exact absurd hT hS.noSets
  | nat hN => exact absurd hN hS.noNumbers
  | zero hN => exact absurd hN hS.noNumbers
  | succ hN => exact absurd hN hS.noNumbers
  | natRec hN => exact absurd hN hS.noNumbers
  | zeroBeta hN => exact absurd hN hS.noNumbers
  | succBeta hN => exact absurd hN hS.noNumbers
  | split hP => exact absurd hP hS.noSplit
  | splitBeta hP => exact absurd hP hS.noSplit

end Coef

end ComputationalPaths.DependentPath
