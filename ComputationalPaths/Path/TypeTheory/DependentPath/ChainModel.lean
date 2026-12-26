/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Typing
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel

/-!
# A model in abelian groups with a differential

In the groupoid model two paths between the same paths are always equal, so it says
nothing about paths between paths.  This file gives a second model which does.  It
forgets the loops of the base and gives each relation a *weight* in an abelian group.
The carried points of families get weights too.

An environment and a value are elements of abelian groups.  A type `A` denotes an
additive map `D`, the differential of the total space: a value `x` over the
environment `γ` has the boundary `D (γ, x)`.  A term denotes an additive map that
commutes with the differentials (`GoodTm`).  This is the model of type theory in
chain complexes, written without degrees.

* The base has differential `0`.
* The identity type of `a` and `b` in `A` has the values of `A`, and `D (γ, q)` is
  `b γ - a γ - D_A (0, q)`.  So a path from `a` to `b` is a value whose boundary is
  the difference of its ends.
* `refl a` is `0`, and so is every computation step.
* The eta step of a pair of points of the base is an exception.  A calculus without the triangle
  rule can give this step a constant weight, and a second weight that depends on the pair.
* Path induction adds to `d` the part of `D` that comes from the path.
* The path of a relation `R p q` is its weight, and so is the path of a carried point.

`Derivable.chain` is soundness.  `PathsBetweenPaths.lean` draws the conclusions.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {K : Type u} [AddCommGroup K]

namespace Chain

/-! ## Values and environments -/

/-- Values: elements of `K` indexed by infinite sequences of bits, so that a value is
the same as a pair of values. -/
abbrev Val (K : Type u) : Type u := (Nat → Bool) → K

/-- Put a bit in front of a sequence. -/
def bit (b : Bool) (f : Nat → Bool) : Nat → Bool
  | 0 => b
  | i + 1 => f i

theorem bit_tail (f : Nat → Bool) : bit (f 0) (fun i => f (i + 1)) = f := by
  funext i; cases i <;> rfl

/-- A pair of values. -/
def pair (x y : Val K) : Val K := fun f => bif f 0 then y (f ∘ Nat.succ) else x (f ∘ Nat.succ)

/-- The first component. -/
def fst (x : Val K) : Val K := fun f => x (bit false f)

/-- The second component. -/
def snd (x : Val K) : Val K := fun f => x (bit true f)

omit [AddCommGroup K] in
@[simp] theorem fst_pair (x y : Val K) : fst (pair x y) = x := rfl

omit [AddCommGroup K] in
@[simp] theorem snd_pair (x y : Val K) : snd (pair x y) = y := rfl

omit [AddCommGroup K] in
@[simp] theorem pair_eta (x : Val K) : pair (fst x) (snd x) = x := by
  funext f
  have e := bit_tail f
  simp only [pair, fst, snd]
  cases h : f 0 <;> rw [h] at e <;> exact congrArg x e

omit [AddCommGroup K] in
theorem pair_inj {x y x' y' : Val K} (h : pair x y = pair x' y') : x = x' ∧ y = y' :=
  ⟨congrArg fst h, congrArg snd h⟩

@[simp] theorem fst_add (x y : Val K) : fst (x + y) = fst x + fst y := rfl

@[simp] theorem snd_add (x y : Val K) : snd (x + y) = snd x + snd y := rfl

@[simp] theorem fst_zero : fst (0 : Val K) = 0 := rfl

@[simp] theorem snd_zero : snd (0 : Val K) = 0 := rfl

theorem pair_add (x y x' y' : Val K) : pair (x + x') (y + y') = pair x y + pair x' y' := by
  funext f; simp only [pair, Pi.add_apply]; cases f 0 <;> rfl

@[simp] theorem pair_zero : pair (0 : Val K) 0 = 0 := by
  funext f; simp only [pair]; cases f 0 <;> rfl

/-- Environments: a value for each variable, and an integer that is `1` at the points
of a context and `0` at the boundaries.  Constants are multiples of this integer. -/
abbrev Env (K : Type u) : Type u := Int × (Nat → Val K)

/-- Add a value to an environment. -/
def push (x : Val K) (γ : Env K) : Env K := (γ.1, DependentPath.cons x γ.2)

/-- Forget the most recent value. -/
def pop (γ : Env K) : Env K := (γ.1, fun i => γ.2 (i + 1))

theorem push_add (x y : Val K) (γ δ : Env K) : push (x + y) (γ + δ) = push x γ + push y δ :=
  Prod.ext rfl (funext fun i => by cases i <;> rfl)

@[simp] theorem push_zero : push (0 : Val K) 0 = 0 :=
  Prod.ext rfl (funext fun i => by cases i <;> rfl)

omit [AddCommGroup K] in
@[simp] theorem pop_push (x : Val K) (γ : Env K) : pop (push x γ) = γ := rfl

omit [AddCommGroup K] in
@[simp] theorem push_pop (γ : Env K) : push (γ.2 0) (pop γ) = γ :=
  Prod.ext rfl (funext fun i => by cases i <;> rfl)

@[simp] theorem pop_zero : pop (0 : Env K) = 0 := rfl

/-! ## The denotation -/

/-- Weights: elements of `K` for the paths that the presentation gives. -/
structure Weight (S : Families.{u} G) (K : Type u) [AddCommGroup K] where
  /-- The weight of a relation between two base paths. -/
  rel : ∀ v w : G.Vertex, BasePath G v w → BasePath G v w → K
  /-- The weight of the path that says that an edge carries one point of a family to another. -/
  over : ∀ {F : S.Sym} {v w : G.Vertex}, G.Edge v w → S.Pt F v → S.Pt F w → K
  /-- The weight of the triangle for a term with values in the base.  A calculus has these only if
  the triangle rule has a path of its own for every term (`Families.TriangleAll`). -/
  triangle : K
  /-- The weight of the step from the pair of the projections of `s` to `s`, for a pair `s` of
  points of the base. -/
  eta : K := 0
  /-- What the same step adds if the pair moves along a path, for the value of the path. -/
  slide : K →+ K := 0
  /-- With the triangle rule the step has no weight, because then its projections are connected to
  the computation steps of a pair. -/
  eta_eq : S.Triangle → eta = 0 ∧ slide = 0 := by exact fun _ => ⟨rfl, rfl⟩

/-- Denotations: a differential for a type, a value for a term. -/
abbrev Den (K : Type u) [AddCommGroup K] : Kind → Type u
  | .ty => Env K × Val K →+ Val K
  | .tm => Env K →+ Val K

/-- The denotation of a raw expression. -/
def eval (W : Weight S K) : {k : Kind} → Exp S k → Den K k
  | _, .sig A B =>
      { toFun := fun x => pair (eval W A (x.1, fst x.2)) (eval W B (push (fst x.2) x.1, snd x.2))
        map_zero' := by simp [← Prod.zero_eq_mk]
        map_add' := fun x y => by
          rw [← pair_add, ← map_add, ← map_add]
          exact congrArg₂ pair rfl (congrArg (eval W B) (Prod.ext (push_add _ _ _ _) rfl)) }
  | _, .id A a b =>
      { toFun := fun x => eval W b x.1 - eval W a x.1 - eval W A (0, x.2)
        map_zero' := by simp [← Prod.zero_eq_mk]
        map_add' := fun x y => by
          have : eval W A (0, x.2 + y.2) = eval W A (0, x.2) + eval W A (0, y.2) := by
            rw [← map_add, Prod.mk_add_mk, add_zero]
          simp only [Prod.fst_add, Prod.snd_add, map_add, this]
          abel }
  | _, .var i => { toFun := fun γ => γ.2 i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  | _, .rel (v := v) (w := w) p q =>
      { toFun := fun γ _ => γ.1 • W.rel v w p q
        map_zero' := funext fun _ => zero_zsmul _
        map_add' := fun _ _ => funext fun _ => add_zsmul _ _ _ }
  | _, .over e x y =>
      { toFun := fun γ _ => γ.1 • W.over e x y
        map_zero' := funext fun _ => zero_zsmul _
        map_add' := fun _ _ => funext fun _ => add_zsmul _ _ _ }
  | _, .triangle _ .base _ _ _ =>
      { toFun := fun γ _ => γ.1 • W.triangle
        map_zero' := funext fun _ => zero_zsmul _
        map_add' := fun _ _ => funext fun _ => add_zsmul _ _ _ }
  | _, .pairEta .base .base s =>
      { toFun := fun γ f => γ.1 • W.eta + W.slide (eval W s γ f)
        map_zero' := by
          funext f
          rw [map_zero]
          exact (congrArg₂ (· + ·) (zero_zsmul _) (map_zero _)).trans (add_zero 0)
        map_add' := fun x y => by
          funext f
          rw [map_add]
          exact (congrArg₂ (· + ·) (add_zsmul _ _ _) (map_add _ _ _)).trans
            (add_add_add_comm _ _ _ _) }
  | _, .pair _ a b =>
      { toFun := fun γ => pair (eval W a γ) (eval W b γ)
        map_zero' := by simp
        map_add' := fun x y => by simp only [map_add, pair_add] }
  | _, .fst s =>
      { toFun := fun γ => fst (eval W s γ), map_zero' := by simp, map_add' := by simp }
  | _, .snd s =>
      { toFun := fun γ => snd (eval W s γ), map_zero' := by simp, map_add' := by simp }
  | _, .J C _ d _ p =>
      { toFun := fun γ => eval W d γ + eval W C (push 0 (push (eval W p γ) 0), 0)
        map_zero' := by simp [← Prod.zero_eq_mk]
        map_add' := fun x y => by
          have e : (push 0 (push (eval W p x + eval W p y) 0) : Env K) =
              push 0 (push (eval W p x) 0) + push 0 (push (eval W p y) 0) := by
            rw [← push_add, ← push_add, add_zero, add_zero]
          have : eval W C (push 0 (push (eval W p x + eval W p y) 0), 0) =
              eval W C (push 0 (push (eval W p x) 0), 0) +
                eval W C (push 0 (push (eval W p y) 0), 0) :=
            (congrArg (eval W C) (Prod.ext e (add_zero _).symm)).trans (map_add (eval W C) _ _)
          rw [map_add (eval W d), map_add (eval W p), this]
          abel }
  | .ty, _ => 0
  | .tm, _ => 0

variable (W : Weight S K)

theorem eval_id (A : Ty S) (a b : Tm S) (γ : Env K) (q : Val K) :
    eval W (.id A a b) (γ, q) = eval W b γ - eval W a γ - eval W A (0, q) := rfl

theorem eval_sig (A B : Ty S) (γ : Env K) (x : Val K) : eval W (.sig A B) (γ, x) =
    pair (eval W A (γ, fst x)) (eval W B (push (fst x) γ, snd x)) := rfl

theorem eval_J (C : Ty S) (a d b p : Tm S) (γ : Env K) : eval W (.J C a d b p) γ =
    eval W d γ + eval W C (push 0 (push (eval W p γ) 0), 0) := rfl

theorem eval_eta (s : Tm S) (γ : Env K) (f : Nat → Bool) :
    eval W (.pairEta .base .base s) γ f = γ.1 • W.eta + W.slide (eval W s γ f) := rfl

/-- With the triangle rule the eta step has the value `0`. -/
theorem eval_pairEta (hT : S.Triangle) (A B : Ty S) (s : Tm S) : eval W (.pairEta A B s) = 0 := by
  cases A <;> cases B <;> try rfl
  refine AddMonoidHom.ext fun γ => funext fun f => ?_
  rw [eval_eta, (W.eta_eq hT).1, (W.eta_eq hT).2, zsmul_zero, zero_add]; rfl

/-! ## Substitution -/

/-- The environment of a substitution. -/
def subEnv (σ : Nat → Tm S) (γ : Env K) : Env K := (γ.1, fun i => eval W (σ i) γ)

theorem subEnv_zero (σ : Nat → Tm S) : subEnv W σ 0 = 0 :=
  Prod.ext rfl (funext fun i => map_zero (eval W (σ i)))

/-- What renaming says about each kind. -/
private def RenOK (W : Weight S K) : {k : Kind} → Exp S k → Prop
  | .ty, A => ∀ ρ γ x, eval W (A.ren ρ) (γ, x) = eval W A ((γ.1, fun i => γ.2 (ρ i)), x)
  | .tm, t => ∀ ρ γ, eval W (t.ren ρ) γ = eval W t (γ.1, fun i => γ.2 (ρ i))

omit [AddCommGroup K] in
private theorem push_ren (x : Val K) (γ : Env K) (ρ : Nat → Nat) :
    ((push x γ).1, fun i => (push x γ).2 (liftRen ρ i)) = push x (γ.1, fun i => γ.2 (ρ i)) :=
  Prod.ext rfl (funext fun i => by cases i <;> rfl)

private theorem zero_ren (ρ : Nat → Nat) :
    (((0 : Env K).1, fun i => (0 : Env K).2 (ρ i)) : Env K) = 0 := rfl

private theorem renOK {k : Kind} (t : Exp S k) : RenOK W t := by
  induction t with
  | sig A B iA iB =>
      intro ρ γ x
      exact congrArg₂ pair (iA ρ γ _) ((iB _ _ _).trans (by rw [push_ren]))
  | id A a b iA ia ib =>
      intro ρ γ x
      exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (ib ρ γ) (ia ρ γ)) (iA ρ 0 _)
  | pair B a b _ ia ib => intro ρ γ; exact congrArg₂ pair (ia ρ γ) (ib ρ γ)
  | fst s ih => intro ρ γ; exact congrArg fst (ih ρ γ)
  | snd s ih => intro ρ γ; exact congrArg snd (ih ρ γ)
  | J C a d b p iC _ id _ ip =>
      intro ρ γ
      exact congrArg₂ (· + ·) (id ρ γ) ((iC _ _ _).trans (by
        rw [push_ren, push_ren, zero_ren, ip ρ γ]))
  | base => intro ρ γ x; rfl
  | fam => intro ρ γ x; rfl
  | pi => intro ρ γ x; rfl
  | univ => intro ρ γ x; rfl
  | el => intro ρ γ x; rfl
  | nat => intro ρ γ x; rfl
  | triangle _ X => intro ρ γ; cases X <;> rfl
  | pairEta A B s _ _ ih =>
      intro ρ γ
      cases A <;> cases B <;> try rfl
      exact funext fun f => congrArg (fun x : Val K => γ.1 • W.eta + W.slide (x f)) (ih ρ γ)
  | _ => intro ρ γ; rfl

theorem eval_wk_ty (A : Ty S) (γ : Env K) (x : Val K) :
    eval W A.wk (γ, x) = eval W A (pop γ, x) := renOK W A Nat.succ γ x

theorem eval_wk_tm (t : Tm S) (γ : Env K) : eval W t.wk γ = eval W t (pop γ) :=
  renOK W t Nat.succ γ

theorem sub_lift (σ : Nat → Tm S) (x : Val K) (γ : Env K) :
    subEnv W (lift σ) (push x γ) = push x (subEnv W σ γ) := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i with
  | zero => rfl
  | succ i => exact eval_wk_tm W (σ i) _

/-- What substitution says about each kind. -/
private def SubOK (W : Weight S K) : {k : Kind} → Exp S k → Prop
  | .ty, A => ∀ σ γ x, eval W (A.subst σ) (γ, x) = eval W A (subEnv W σ γ, x)
  | .tm, t => ∀ σ γ, eval W (t.subst σ) γ = eval W t (subEnv W σ γ)

private theorem subOK {k : Kind} (t : Exp S k) : SubOK W t := by
  induction t with
  | sig A B iA iB =>
      intro σ γ x
      exact congrArg₂ pair (iA σ γ _) ((iB _ _ _).trans (by rw [sub_lift]))
  | id A a b iA ia ib =>
      intro σ γ x
      exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (ib σ γ) (ia σ γ))
        ((iA σ 0 _).trans (by rw [subEnv_zero]))
  | pair B a b _ ia ib => intro σ γ; exact congrArg₂ pair (ia σ γ) (ib σ γ)
  | fst s ih => intro σ γ; exact congrArg fst (ih σ γ)
  | snd s ih => intro σ γ; exact congrArg snd (ih σ γ)
  | J C a d b p iC _ id _ ip =>
      intro σ γ
      exact congrArg₂ (· + ·) (id σ γ) ((iC _ _ _).trans (by
        rw [sub_lift, sub_lift, subEnv_zero, ip σ γ]))
  | base => intro σ γ x; rfl
  | fam => intro σ γ x; rfl
  | pi => intro σ γ x; rfl
  | univ => intro σ γ x; rfl
  | el => intro σ γ x; rfl
  | nat => intro σ γ x; rfl
  | var i => intro σ γ; rfl
  | triangle _ X => intro σ γ; cases X <;> rfl
  | pairEta A B s _ _ ih =>
      intro σ γ
      cases A <;> cases B <;> try rfl
      exact funext fun f => congrArg (fun x : Val K => γ.1 • W.eta + W.slide (x f)) (ih σ γ)
  | _ => intro σ γ; rfl

theorem eval_subst_ty (A : Ty S) (σ : Nat → Tm S) (γ : Env K) (x : Val K) :
    eval W (A.subst σ) (γ, x) = eval W A (subEnv W σ γ, x) := subOK W A σ γ x

theorem eval_subst_tm (t : Tm S) (σ : Nat → Tm S) (γ : Env K) :
    eval W (t.subst σ) γ = eval W t (subEnv W σ γ) := subOK W t σ γ

theorem sub_inst (a : Tm S) (γ : Env K) : subEnv W (inst a) γ = push (eval W a γ) γ :=
  Prod.ext rfl (funext fun i => by cases i <;> rfl)

theorem sub_inst₂ (b p : Tm S) (γ : Env K) :
    subEnv W (inst₂ b p) γ = push (eval W p γ) (push (eval W b γ) γ) :=
  Prod.ext rfl (funext fun i => by rcases i with _ | _ | i <;> rfl)

/-! ## Path operations -/

@[simp] theorem eval_refl (a : Tm S) : eval W (.refl a) = 0 := rfl

theorem eval_transport (B : Ty S) (a b p x : Tm S) (γ : Env K) :
    eval W (Tm.transport B a b p x) γ =
      eval W x γ + eval W B (push (eval W p γ) 0, 0) := by
  rw [Tm.transport, eval_J, eval_wk_ty, pop_push]

/-- The inverse has the opposite value. -/
theorem eval_symm (A : Ty S) (a b p : Tm S) (γ : Env K) :
    eval W (Tm.symm A a b p) γ = - eval W p γ := by
  rw [Tm.symm, eval_J, eval_id, eval_refl, eval_wk_tm, eval_wk_tm, ← Prod.zero_eq_mk]
  change 0 + (eval W a 0 - eval W p γ - eval W A.wk.wk 0) = _
  rw [map_zero, map_zero, zero_add, zero_sub, sub_zero]

/-- The value of a composite is the sum. -/
theorem eval_trans (A : Ty S) (a b c p q : Tm S) (γ : Env K) :
    eval W (Tm.trans A a b c p q) γ = eval W p γ + eval W q γ := by
  rw [Tm.trans, eval_J, eval_id, eval_wk_tm, eval_wk_tm, ← Prod.zero_eq_mk]
  change _ + (eval W q γ - eval W a 0 - eval W A.wk.wk 0) = _
  rw [map_zero, map_zero, sub_zero, sub_zero]

/-- Along a path with value `0` nothing changes. -/
theorem eval_J_zero {C : Ty S} {a d b p : Tm S} {γ : Env K} (h : eval W p γ = 0) :
    eval W (.J C a d b p) γ = eval W d γ := by
  rw [eval_J, h, push_zero, push_zero, ← Prod.zero_eq_mk, map_zero, add_zero]

theorem eval_quote {v w : G.Vertex} (p : BasePath G v w) (γ : Env K) :
    eval W (quote S p) γ = 0 := by
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => rw [quote, eval_symm, ih, neg_zero]
  | trans p q ih ih' => rw [quote, eval_trans, ih, ih', add_zero]

theorem eval_map {X : Ty S} {u a b p : Tm S} {γ : Env K} (h : eval W p γ = 0) :
    eval W (Tm.map X u a b p) γ = 0 := eval_J_zero W h

theorem eval_obsEta (hT : S.Triangle) (A X B : Ty S) (h s : Tm S) (γ : Env K) :
    eval W (Tm.obsEta A X B h s) γ = 0 :=
  eval_map W (DFunLike.congr_fun (eval_pairEta W hT A B s) γ)

theorem eval_obsBeta (X B : Ty S) (h s : Tm S) (γ : Env K) :
    eval W (Tm.obsBeta X B h s) γ = 0 := by
  rw [Tm.obsBeta, Tm.map₂, eval_trans, eval_symm, eval_trans, eval_map W rfl, eval_map W rfl,
    eval_map W rfl]
  simp

/-! ## Soundness -/

/-- The boundary of an environment. -/
def boundary (W : Weight S K) : Ctx S → Env K → Env K
  | [], _ => 0
  | A :: Γ, γ => push (eval W A (pop γ, γ.2 0)) (boundary W Γ (pop γ))

@[simp] theorem boundary_push (A : Ty S) (Γ : Ctx S) (x : Val K) (γ : Env K) :
    boundary W (A :: Γ) (push x γ) = push (eval W A (γ, x)) (boundary W Γ γ) := rfl

theorem boundary_zero : ∀ Γ : Ctx S, boundary W Γ (0 : Env K) = 0
  | [] => rfl
  | A :: Γ => by
      change push (eval W A (0 : Env K × Val K)) (boundary W Γ 0) = 0
      rw [map_zero, boundary_zero Γ, push_zero]

theorem pop_boundary (A : Ty S) (Γ : Ctx S) (γ : Env K) :
    pop (boundary W (A :: Γ) γ) = boundary W Γ (pop γ) := rfl

theorem boundary_fst : ∀ (Γ : Ctx S) (γ : Env K), (boundary W Γ γ).1 = 0
  | [], _ => rfl
  | _ :: Γ, γ => boundary_fst Γ (pop γ)

/-- The boundary of a boundary is zero. -/
def GoodTy (W : Weight S K) (Γ : Ctx S) (A : Ty S) : Prop :=
  ∀ γ x, eval W A (boundary W Γ γ, eval W A (γ, x)) = 0

/-- A term commutes with the boundaries. -/
def GoodTm (W : Weight S K) (Γ : Ctx S) (t : Tm S) (A : Ty S) : Prop :=
  ∀ γ, eval W A (γ, eval W t γ) = eval W t (boundary W Γ γ)

/-- What soundness says about each judgement. -/
def Good (W : Weight S K) : Judgement S → Prop
  | ctx Γ => ∀ i A, Lookup Γ i A → GoodTy W Γ A ∧ GoodTm W Γ (.var i) A
  | ty Γ A => GoodTy W Γ A
  | tm Γ t A => GoodTy W Γ A ∧ GoodTm W Γ t A

variable {W} {Γ : Ctx S} {A B C : Ty S} {a b d p : Tm S}

theorem split (f : Env K × Val K →+ Val K) (γ δ : Env K) (x y : Val K) :
    f (γ + δ, x + y) = f (γ, x) + f (δ, y) := map_add f (γ, x) (δ, y)

theorem GoodTy.wk (h : GoodTy W Γ A) : GoodTy W (B :: Γ) A.wk := fun γ x => by
  rw [eval_wk_ty, eval_wk_ty]; exact h _ _

theorem GoodTy.sig (hA : GoodTy W Γ A) (hB : GoodTy W (A :: Γ) B) : GoodTy W Γ (.sig A B) :=
  fun γ x => by
    rw [eval_sig, eval_sig, fst_pair, snd_pair, hA, ← boundary_push, hB, pair_zero]

/-- A difference of two terms of the same type has the difference as boundary. -/
theorem GoodTm.sub (ha : GoodTm W Γ a A) (hb : GoodTm W Γ b A) (γ : Env K) :
    eval W A (0, eval W b γ - eval W a γ) =
      eval W b (boundary W Γ γ) - eval W a (boundary W Γ γ) := by
  rw [← ha γ, ← hb γ, ← map_sub, Prod.mk_sub_mk, sub_self]

theorem GoodTy.at_zero (hA : GoodTy W Γ A) (x : Val K) : eval W A (0, eval W A (0, x)) = 0 := by
  have := hA 0 x
  rwa [boundary_zero] at this

theorem GoodTy.id (hA : GoodTy W Γ A) (ha : GoodTm W Γ a A) (hb : GoodTm W Γ b A) :
    GoodTy W Γ (.id A a b) := fun γ x => by
  have e : eval W A (0, eval W b γ - eval W a γ - eval W A (0, x)) =
      eval W A (0, eval W b γ - eval W a γ) - eval W A (0, eval W A (0, x)) := by
    rw [← map_sub, Prod.mk_sub_mk, sub_zero]
  rw [eval_id, eval_id, e, ha.sub hb, hA.at_zero, sub_zero, sub_self]

theorem goodTy_subst {σ : Nat → Tm S} {Δ : Ctx S} (hA : GoodTy W Γ A)
    (hσ : ∀ γ, subEnv W σ (boundary W Δ γ) = boundary W Γ (subEnv W σ γ)) :
    GoodTy W Δ (A.subst σ) := fun γ x => by
  rw [eval_subst_ty, eval_subst_ty, hσ]; exact hA _ _

theorem sub_inst_boundary (ha : GoodTm W Γ a A) (γ : Env K) :
    subEnv W (inst a) (boundary W Γ γ) = boundary W (A :: Γ) (subEnv W (inst a) γ) := by
  rw [sub_inst, sub_inst, boundary_push, ha]

theorem sub_inst₂_boundary (hb : GoodTm W Γ b A) (hp : GoodTm W Γ p (.id A a b)) (γ : Env K) :
    subEnv W (inst₂ b p) (boundary W Γ γ) =
      boundary W (pathCtx Γ A a) (subEnv W (inst₂ b p) γ) := by
  rw [sub_inst₂, sub_inst₂, boundary_push, boundary_push, hb, ← hp γ, eval_id, eval_id,
    eval_wk_tm, eval_wk_ty]
  rfl

theorem GoodTy.inst (hB : GoodTy W (A :: Γ) B) (ha : GoodTm W Γ a A) :
    GoodTy W Γ (B.subst (inst a)) := goodTy_subst hB (sub_inst_boundary ha)

theorem GoodTy.inst₂ (hC : GoodTy W (pathCtx Γ A a) C) (hb : GoodTm W Γ b A)
    (hp : GoodTm W Γ p (.id A a b)) : GoodTy W Γ (C.subst (inst₂ b p)) :=
  goodTy_subst hC (sub_inst₂_boundary hb hp)

theorem GoodTm.refl : GoodTm W Γ (.refl a) (.id A a a) := fun γ => by
  rw [eval_id, eval_refl]
  change _ - _ - eval W A (0 : Env K × Val K) = 0
  rw [map_zero, sub_self, sub_zero]

/-- A computation step: a path of value `0` between terms with the same value. -/
theorem GoodTm.step {t : Tm S} (h : eval W t = 0) (e : ∀ γ, eval W a γ = eval W b γ) :
    GoodTm W Γ t (.id A a b) := fun γ => by
  rw [eval_id, h, e]
  change _ - _ - eval W A (0 : Env K × Val K) = 0
  rw [map_zero, sub_self, sub_zero]

theorem GoodTm.congr {t : Tm S} (e : ∀ γ, eval W t γ = eval W a γ) (ha : GoodTm W Γ a A) :
    GoodTm W Γ t A := fun γ => by rw [e, e, ha]

/-- **Path induction.** -/
theorem GoodTm.J (hC : GoodTy W (pathCtx Γ A a) C) (hp : GoodTm W Γ p (.id A a b))
    (hd : GoodTm W Γ d (C.subst (DependentPath.inst₂ a (.refl a)))) :
    GoodTm W Γ (.J C a d b p) (C.subst (DependentPath.inst₂ b p)) := fun γ => by
  -- the boundary of the arrow in the context of the motive
  have k := hC (push 0 (push (eval W p γ) 0)) 0
  have hp' := hp γ
  have hd' := hd γ
  rw [boundary_push, boundary_push, boundary_zero, eval_id, eval_wk_tm, eval_wk_ty, pop_push] at k
  rw [eval_id] at hp'
  rw [eval_subst_ty, sub_inst₂] at hd'
  change eval W C (push (eval W p γ - eval W a 0 - eval W A (0 : Env K × Val K)) _, _) = 0 at k
  rw [map_zero, map_zero, sub_zero, sub_zero] at k
  have e : (push (eval W p γ) (push (eval W b γ) γ) : Env K) =
      push (eval W (.refl a) γ) (push (eval W a γ) γ) + (push (eval W p γ)
        (push (eval W A (0, eval W p γ)) 0) + push 0 (push (eval W p (boundary W Γ γ)) 0)) := by
    rw [← push_add, ← push_add, ← push_add, ← push_add, ← hp', eval_refl]
    congr 2 <;> simp
  rw [eval_subst_ty, sub_inst₂, eval_J, eval_J, e, split, hd',
    ← add_zero (eval W C (push 0 (push (eval W p γ) 0), 0)), split, k, zero_add]

end Chain

open Chain

/-- **Soundness.**  Every derivable judgement holds in the model, for all weights. -/
theorem Derivable.chain (hS : S.Basic) {R : Relations G} {j : Judgement S}
    (W : Weight S K) (h : Derivable R j) : Chain.Good W j := by
  have quoteOK : ∀ {Γ : Ctx S} {v w : G.Vertex} (p : BasePath G v w),
      GoodTm W Γ (quote S p) (.id .base (.vertex v) (.vertex w)) := fun p =>
    .step (AddMonoidHom.ext (eval_quote W p)) fun _ => rfl
  induction h with
  | nil => exact fun _ _ l => nomatch l
  | cons _ _ ih ih' =>
      intro i B l
      cases l with
      | zero => exact ⟨ih'.wk, fun γ => by rw [eval_wk_ty]; rfl⟩
      | succ l =>
          refine ⟨(ih _ _ l).1.wk, fun γ => ?_⟩
          rw [eval_wk_ty]
          exact (ih _ _ l).2 (pop γ)
  | base => exact fun _ _ => rfl
  | fam => exact fun _ _ => rfl
  | sig _ _ iA iB => exact iA.sig iB
  | id _ _ _ iA ia ib => exact iA.id ia.2 ib.2
  | var _ l ih => exact ih _ _ l
  | vertex => exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | point => exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | edge e =>
      exact ⟨GoodTy.id (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl, .step rfl fun _ => rfl⟩
  | @rel Γ v w p q _ _ _ =>
      refine ⟨GoodTy.id (GoodTy.id (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl) (quoteOK p)
        (quoteOK q), fun γ => ?_⟩
      rw [eval_id, eval_id, eval_quote, eval_quote]
      change (0 : Val K) - 0 - (0 - 0 - 0) = fun _ => (boundary W Γ γ).1 • W.rel v w p q
      rw [boundary_fst]
      simp only [sub_zero, zero_zsmul]; rfl
  | @over Γ F v w e x y =>
      have h : ∀ γ, eval W (Tm.transport (.fam F (.var 0)) (.vertex v) (.vertex w) (.edge e)
          (.point (S := S) x)) γ = 0 := fun γ => eval_J_zero W rfl
      refine ⟨GoodTy.id (fun _ _ => rfl) (fun γ => (h _).symm) fun _ => rfl, fun γ => ?_⟩
      rw [eval_id, h]
      change (0 : Val K) - 0 - 0 = fun _ => (boundary W Γ γ).1 • W.over e x y
      rw [boundary_fst]
      simp only [sub_zero, zero_zsmul]; rfl
  | pair _ _ _ _ iA iB ia ib =>
      refine ⟨iA.sig iB, fun γ => ?_⟩
      have := ib.2 γ
      rw [eval_subst_ty, sub_inst] at this
      exact congrArg₂ Chain.pair (ia.2 γ) this
  | fst _ _ _ iA _ is => exact ⟨iA, fun γ => congrArg Chain.fst (is.2 γ)⟩
  | @snd Γ A B s _ _ _ _ iB is =>
      have h₁ : GoodTm W Γ (.fst s) A := fun γ => congrArg Chain.fst (is.2 γ)
      refine ⟨iB.inst h₁, fun γ => ?_⟩
      rw [eval_subst_ty, sub_inst]
      exact congrArg Chain.snd (is.2 γ)
  | refl _ _ iA ia => exact ⟨iA.id ia.2 ia.2, .refl⟩
  | J _ _ _ _ _ _ iA ia ib ip iC id => exact ⟨iC.inst₂ ib.2 ip.2, .J iC ip.2 id.2⟩
  | fstBeta _ _ _ _ iA _ ia _ =>
      exact ⟨iA.id (fun γ => ia.2 γ) ia.2, .step rfl fun _ => rfl⟩
  | @sndBeta Γ A B a b _ _ _ _ _ _ _ ib =>
      have e : ∀ γ, eval W (Tm.transport B (.fst (.pair B a b)) a (.fstBeta B a b)
          (.snd (.pair B a b))) γ = eval W b γ := fun γ => eval_J_zero W rfl
      exact ⟨ib.1.id (.congr e ib.2) ib.2, .step rfl e⟩
  | @pairEta Γ A B s _ _ _ _ _ is =>
      have e : ∀ γ, eval W (.pair B (.fst s) (.snd s)) γ = eval W s γ := fun γ => pair_eta _
      refine ⟨is.1.id (.congr e is.2) is.2, ?_⟩
      cases A <;> cases B <;> try exact .step rfl e
      refine fun γ => funext fun f => ?_
      have k : eval W s (boundary W Γ γ) = 0 := (is.2 γ).symm.trans pair_zero
      rw [eval_id, e, sub_self, eval_eta, k, boundary_fst, zero_zsmul, zero_add]
      exact ((congrFun (congrArg (fun x => 0 - x) (pair_zero (K := K))) f).trans
        (sub_zero _)).trans (map_zero W.slide).symm
  | @jBeta Γ A C a d _ _ _ _ _ _ _ id =>
      have e : ∀ γ, eval W (.J C a d a (.refl a)) γ = eval W d γ := fun γ => eval_J_zero W rfl
      exact ⟨id.1.id (.congr e id.2) id.2, .step rfl e⟩
  | @triangle _ _ _ X _ _ hT _ _ _ _ _ _ _ _ _ _ _ _ _ iE iE' =>
      refine ⟨iE.1.id iE.2 iE'.2, ?_⟩
      cases X with
      | base =>
          refine fun γ => ?_
          rw [eval_id, eval_id, eval_obsEta _ hT, eval_obsBeta, map_zero, map_zero]
          change (0 : Val K) - 0 - (0 - 0 - 0) = fun _ => (boundary W _ γ).1 • W.triangle
          rw [boundary_fst, zero_zsmul, sub_zero, sub_zero, sub_zero]; rfl
      | _ => exact .step rfl fun γ => by rw [eval_obsEta _ hT, eval_obsBeta]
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

end ComputationalPaths.DependentPath
