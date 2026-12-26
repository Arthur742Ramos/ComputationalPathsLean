/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ChainModel

/-!
# A model in groups with a universe

`ChainModel.lean` reads types as groups with a differential, and gives weights to the relations.  It
has no universe.  This file gives such a model for calculi with a universe and without functions.

The elements `el a` of a point `a` of the universe are a type, so `a` has to carry a
differential.  It has two parts.  The value of `a` says how the differential depends on the
environment.  How it depends on the element is an endomorphism of the group of values, and this
part, the *shape* of `a`, can't be a value.  So every term gets a shape besides its value, and
shapes don't change along paths.

* `Shaped.eval w`: the denotation.  For given shapes of the variables a type is a differential and
  a term is a shape with a value.
* `Shaped.Fits`: the shapes that the points of a type have.  For a point of the universe the
  endomorphism is a differential, and points of a type with a code have the shape `0`.
* `Shaped.Weight`: the values of three steps, for terms with values in the base.  They are the steps
  that a triangle rule is about: `packUnpack` for paths between points of the base, the eta step for
  pairs of points of the base, and the triangle that a calculus may have for every term.  The first
  two are `0` if the calculus has the triangle rule for them.  All other steps have the value `0`.
* `Derivable.shaped`: **soundness**, for all such weights, in calculi without functions and without
  the rule for sets.
* `Shaped.weight`: the value of a closed term.

`UniverseLoops.lean` and `ShapeCrossing.lean` draw the conclusions: a calculus with a universe that
lacks one of the two triangle rules has new paths between paths.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {K : Type u} [AddCommGroup K]

namespace Shaped

open Chain (Val Env push pop pair fst snd fst_pair snd_pair pair_eta)

/-! ## Shapes and the denotation -/

/-- Shapes: endomorphisms of the values, indexed like values, so that a shape is the same as a pair
of shapes. -/
abbrev Shape (K : Type u) [AddCommGroup K] : Type u := Val (Val K →+ Val K)

/-- The shapes of the variables. -/
abbrev Shapes (K : Type u) [AddCommGroup K] : Type u := Nat → Shape K

/-- The endomorphism of a shape, for a point of the universe. -/
def lin (s : Shape K) : Val K →+ Val K := s fun _ => false

/-- Denotations.  Shapes come first.  For given shapes a type is a differential and a term a
value. -/
abbrev Den (K : Type u) [AddCommGroup K] : Kind → Type u
  | .ty => Shapes K → Shape K → (Env K × Val K →+ Val K)
  | .tm => Shapes K → Shape K × (Env K →+ Val K)

/-- The constant value `w`. -/
def const (w : K) : Env K →+ Val K where
  toFun := fun γ _ => γ.1 • w
  map_zero' := funext fun _ => zero_zsmul _
  map_add' := fun _ _ => funext fun _ => add_zsmul _ _ _

/-- Weights: elements of `K` for the steps that a triangle rule is about. -/
structure Weight (S : Families.{u} G) (K : Type u) [AddCommGroup K] where
  /-- The weight of the step `packUnpack` for paths between points of the base. -/
  code : K := 0
  /-- The weight of the eta step for pairs of points of the base. -/
  eta : K := 0
  /-- How the weight of the eta step changes along a path. -/
  slide : K →+ K := 0
  /-- The weight of the triangle for a term with values in the base.  A calculus has these only if
  the triangle rule has a path of its own for every term (`Families.TriangleAll`). -/
  triangle : K := 0
  /-- With the triangle rule for the universe the first weight is `0`. -/
  code_eq : S.CodeTriangle → code = 0 := by exact fun _ => rfl
  /-- With the triangle rule for pairs the other weights are `0`. -/
  eta_eq : S.Triangle → eta = 0 ∧ slide = 0 := by exact fun _ => ⟨rfl, rfl⟩

/-- The denotation of a raw expression, for given weights of the steps. -/
def eval (w : Weight S K) : {k : Kind} → Exp S k → Den K k
  | _, .sig A B => fun σ s =>
      { toFun := fun x => pair (eval w A σ (fst s) (x.1, fst x.2))
          (eval w B (cons (fst s) σ) (snd s) (push (fst x.2) x.1, snd x.2))
        map_zero' := by simp [← Prod.zero_eq_mk]
        map_add' := fun x y => by
          rw [← Chain.pair_add, ← map_add, ← map_add]
          exact congrArg₂ pair rfl (congrArg (eval w B _ _)
            (Prod.ext (Chain.push_add _ _ _ _) rfl)) }
  | _, .id A a b => fun σ _ =>
      ((eval w b σ).2 - (eval w a σ).2).comp (AddMonoidHom.fst _ _) -
        ((eval w A σ (eval w a σ).1).comp (AddMonoidHom.inr _ _)).comp (AddMonoidHom.snd _ _)
  | _, .univ => fun _ s => (-lin s).comp (AddMonoidHom.snd _ _)
  | _, .el a => fun σ _ => (eval w a σ).2.comp (AddMonoidHom.fst _ _) +
      (lin (eval w a σ).1).comp (AddMonoidHom.snd _ _)
  | _, .var i => fun σ => (σ i, { toFun := fun γ => γ.2 i, map_zero' := rfl
                                  map_add' := fun _ _ => rfl })
  | _, .pair _ a b => fun σ => (pair (eval w a σ).1 (eval w b σ).1,
      { toFun := fun γ => pair ((eval w a σ).2 γ) ((eval w b σ).2 γ)
        map_zero' := by simp
        map_add' := fun x y => by simp only [map_add, Chain.pair_add] })
  | _, .fst s => fun σ => (fst (eval w s σ).1,
      { toFun := fun γ => fst ((eval w s σ).2 γ), map_zero' := by simp, map_add' := by simp })
  | _, .snd s => fun σ => (snd (eval w s σ).1,
      { toFun := fun γ => snd ((eval w s σ).2 γ), map_zero' := by simp, map_add' := by simp })
  | _, .J C _ d b p => fun σ => ((eval w d σ).1,
      { toFun := fun γ => (eval w d σ).2 γ + eval w C (cons 0 (cons (eval w b σ).1 σ))
          (eval w d σ).1 (push 0 (push ((eval w p σ).2 γ) 0), 0)
        map_zero' := by simp [← Prod.zero_eq_mk]
        map_add' := fun x y => by
          have e : (push 0 (push ((eval w p σ).2 x + (eval w p σ).2 y) 0) : Env K) =
              push 0 (push ((eval w p σ).2 x) 0) + push 0 (push ((eval w p σ).2 y) 0) := by
            rw [← Chain.push_add, ← Chain.push_add, add_zero, add_zero]
          rw [map_add (eval w d σ).2, map_add (eval w p σ).2, e,
            show (0 : Val K) = 0 + 0 from (add_zero 0).symm, ← Prod.mk_add_mk, map_add]
          simp only [add_zero]
          abel })
  | _, .split _ _ _ c s => fun σ =>
      let σ' := cons (snd (eval w s σ).1) (cons (fst (eval w s σ).1) σ)
      ((eval w c σ').1,
        { toFun := fun γ => (eval w c σ').2
            (push (snd ((eval w s σ).2 γ)) (push (fst ((eval w s σ).2 γ)) γ))
          map_zero' := by simp
          map_add' := fun x y => by
            rw [map_add (eval w s σ).2, Chain.snd_add, Chain.fst_add, Chain.push_add,
              Chain.push_add,
              map_add (eval w c σ').2] })
  | _, .code A => fun σ => (fun _ => (eval w A σ 0).comp (AddMonoidHom.inr _ _),
      (eval w A σ 0).comp (AddMonoidHom.inl _ _))
  | _, .pack _ a => fun σ => (0, (eval w a σ).2)
  | _, .unpack _ x => fun σ => (0, (eval w x σ).2)
  | _, .packUnpack (.id .base _ _) _ => fun _ => (0, const w.code)
  | _, .triangle _ .base _ _ _ => fun _ => (0, const w.triangle)
  | _, .pairEta .base .base s => fun σ => (0,
      { toFun := fun γ f => γ.1 • w.eta + w.slide ((eval w s σ).2 γ f)
        map_zero' := by
          funext f
          rw [map_zero]
          exact (congrArg₂ _ (zero_zsmul _) (map_zero w.slide)).trans (add_zero _)
        map_add' := fun x y => by
          funext f
          rw [map_add]
          exact (congrArg₂ _ (add_zsmul _ _ _) (map_add w.slide _ _)).trans
            (add_add_add_comm _ _ _ _) })
  | .ty, _ => fun _ _ => 0
  | .tm, _ => fun _ => (0, 0)

variable (w : Weight S K)

/-- The shape of a term. -/
abbrev shape (t : Tm S) (σ : Shapes K) : Shape K := (eval w t σ).1

/-- The value of a term. -/
abbrev val (t : Tm S) (σ : Shapes K) : Env K →+ Val K := (eval w t σ).2

theorem eval_id (A : Ty S) (a b : Tm S) (σ : Shapes K) (s : Shape K) (γ : Env K) (q : Val K) :
    eval w (.id A a b) σ s (γ, q) =
      val w b σ γ - val w a σ γ - eval w A σ (shape w a σ) (0, q) := rfl

theorem eval_sig (A B : Ty S) (σ : Shapes K) (s : Shape K) (γ : Env K) (x : Val K) :
    eval w (.sig A B) σ s (γ, x) = pair (eval w A σ (fst s) (γ, fst x))
      (eval w B (cons (fst s) σ) (snd s) (push (fst x) γ, snd x)) := rfl

theorem eval_univ (σ : Shapes K) (s : Shape K) (γ : Env K) (x : Val K) :
    eval w (.univ : Ty S) σ s (γ, x) = - lin s x := rfl

theorem eval_el (a : Tm S) (σ : Shapes K) (s : Shape K) (γ : Env K) (x : Val K) :
    eval w (.el a) σ s (γ, x) = val w a σ γ + lin (shape w a σ) x := rfl

theorem val_J (C : Ty S) (a d b p : Tm S) (σ : Shapes K) (γ : Env K) :
    val w (.J C a d b p) σ γ = val w d σ γ + eval w C (cons 0 (cons (shape w b σ) σ))
      (shape w d σ) (push 0 (push (val w p σ γ) 0), 0) := rfl

theorem shape_split (A B C : Ty S) (c s : Tm S) (σ : Shapes K) :
    shape w (.split A B C c s) σ =
      shape w c (cons (snd (shape w s σ)) (cons (fst (shape w s σ)) σ)) :=
  rfl

theorem val_split (A B C : Ty S) (c s : Tm S) (σ : Shapes K) (γ : Env K) :
    val w (.split A B C c s) σ γ = val w c (cons (snd (shape w s σ)) (cons (fst (shape w s σ)) σ))
      (push (snd (val w s σ γ)) (push (fst (val w s σ γ)) γ)) := rfl

theorem val_eta (s : Tm S) (σ : Shapes K) (γ : Env K) (f : Nat → Bool) :
    val w (.pairEta .base .base s) σ γ f = γ.1 • w.eta + w.slide (val w s σ γ f) := rfl

theorem shape_pairEta (A B : Ty S) (s : Tm S) (σ : Shapes K) :
    shape w (.pairEta A B s) σ = 0 := by
  cases A <;> cases B <;> rfl

/-- With the triangle rule the eta step has the value `0`. -/
theorem val_pairEta (hT : S.Triangle) (A B : Ty S) (s : Tm S) (σ : Shapes K) (γ : Env K) :
    val w (.pairEta A B s) σ γ = 0 := by
  cases A <;> cases B <;> try rfl
  funext f
  rw [val_eta, (w.eta_eq hT).1, (w.eta_eq hT).2, zsmul_zero, zero_add]; rfl

/-- With the triangle rule for the universe the step `packUnpack` has the value `0`. -/
theorem val_packUnpack (hC : S.CodeTriangle) (A : Ty S) (x : Tm S) (σ : Shapes K) (γ : Env K) :
    val w (.packUnpack A x) σ γ = 0 := by
  cases A with
  | id A =>
      cases A <;> try rfl
      exact funext fun _ => (congrArg (γ.1 • ·) (w.code_eq hC)).trans (zsmul_zero _)
  | _ => rfl

theorem val_code (A : Ty S) (σ : Shapes K) (γ : Env K) :
    val w (.code A) σ γ = eval w A σ 0 (γ, 0) := rfl

theorem lin_code (A : Ty S) (σ : Shapes K) (x : Val K) :
    lin (shape w (.code A) σ) x = eval w A σ 0 (0, x) := rfl

/-! ## Substitution -/

omit [AddCommGroup K] in
theorem cons_ren {X : Type u} (x : X) (σ : Nat → X) (ρ : Nat → Nat) :
    (fun i => cons x σ (liftRen ρ i)) = cons x fun i => σ (ρ i) :=
  funext fun i => by cases i <;> rfl

private def RenOK (w : Weight S K) : {k : Kind} → Exp S k → Prop
  | .ty, A => ∀ ρ σ s γ x, eval w (A.ren ρ) σ s (γ, x) =
      eval w A (fun i => σ (ρ i)) s ((γ.1, fun i => γ.2 (ρ i)), x)
  | .tm, t => ∀ ρ σ, shape w (t.ren ρ) σ = shape w t (fun i => σ (ρ i)) ∧
      ∀ γ, val w (t.ren ρ) σ γ = val w t (fun i => σ (ρ i)) (γ.1, fun i => γ.2 (ρ i))

omit [AddCommGroup K] in
private theorem push_ren (x : Val K) (γ : Env K) (ρ : Nat → Nat) :
    ((push x γ).1, fun i => (push x γ).2 (liftRen ρ i)) = push x (γ.1, fun i => γ.2 (ρ i)) :=
  Prod.ext rfl (funext fun i => by cases i <;> rfl)

private theorem zero_ren (ρ : Nat → Nat) :
    (((0 : Env K).1, fun i => (0 : Env K).2 (ρ i)) : Env K) = 0 := rfl

private theorem renOK {k : Kind} (t : Exp S k) : RenOK w t := by
  induction t with
  | sig A B iA iB =>
      intro ρ σ s γ x
      exact congrArg₂ pair (iA ρ σ _ γ _) ((iB _ _ _ _ _).trans (by rw [push_ren, cons_ren]))
  | id A a b iA ia ib =>
      intro ρ σ s γ x
      rw [Exp.ren, eval_id, eval_id, (ib ρ σ).2, (ia ρ σ).2, (ia ρ σ).1, iA, zero_ren]
  | el a ia => intro ρ σ s γ x; rw [Exp.ren, eval_el, eval_el, (ia ρ σ).2, (ia ρ σ).1]
  | pair B a b _ ia ib =>
      exact fun ρ σ => ⟨congrArg₂ pair (ia ρ σ).1 (ib ρ σ).1,
        fun γ => congrArg₂ pair ((ia ρ σ).2 γ) ((ib ρ σ).2 γ)⟩
  | fst s ih =>
      exact fun ρ σ => ⟨congrArg fst (ih ρ σ).1, fun γ => congrArg fst ((ih ρ σ).2 γ)⟩
  | snd s ih =>
      exact fun ρ σ => ⟨congrArg snd (ih ρ σ).1, fun γ => congrArg snd ((ih ρ σ).2 γ)⟩
  | J C a d b p iC _ id ib ip =>
      refine fun ρ σ => ⟨(id ρ σ).1, fun γ => ?_⟩
      rw [Exp.ren, val_J, val_J, (id ρ σ).2, (id ρ σ).1, (ib ρ σ).1, (ip ρ σ).2, iC, push_ren,
        push_ren, zero_ren, cons_ren, cons_ren]
  | split A B C c s _ _ _ ic is =>
      refine fun ρ σ => ⟨?_, fun γ => ?_⟩
      · rw [Exp.ren, shape_split, shape_split, (is ρ σ).1, (ic _ _).1, cons_ren, cons_ren]
      · rw [Exp.ren, val_split, val_split, (is ρ σ).1, (is ρ σ).2, (ic _ _).2, cons_ren, cons_ren,
          push_ren, push_ren]
  | code A iA =>
      exact fun ρ σ => ⟨funext fun _ => AddMonoidHom.ext fun x => iA ρ σ 0 0 x,
        fun γ => iA ρ σ 0 γ 0⟩
  | pack A a _ ia => exact fun ρ σ => ⟨rfl, (ia ρ σ).2⟩
  | unpack A x _ ix => exact fun ρ σ => ⟨rfl, (ix ρ σ).2⟩
  | pairEta A B s _ _ is =>
      intro ρ σ
      cases A <;> cases B <;> try exact ⟨rfl, fun _ => rfl⟩
      exact ⟨rfl, fun γ => funext fun f =>
        congrArg (fun x : Val K => γ.1 • w.eta + w.slide (x f)) ((is ρ σ).2 γ)⟩
  | triangle A X => intro ρ σ; cases X <;> exact ⟨rfl, fun _ => rfl⟩
  | packUnpack A x =>
      intro ρ σ
      cases A with
      | id A => cases A <;> exact ⟨rfl, fun _ => rfl⟩
      | _ => exact ⟨rfl, fun _ => rfl⟩
  | base => intro ρ σ s γ x; rfl
  | fam => intro ρ σ s γ x; rfl
  | pi => intro ρ σ s γ x; rfl
  | univ => intro ρ σ s γ x; rfl
  | nat => intro ρ σ s γ x; rfl
  | _ => intro ρ σ; exact ⟨rfl, fun _ => rfl⟩

/-- Drop the first shape. -/
abbrev tail (σ : Shapes K) : Shapes K := fun i => σ (i + 1)

theorem eval_wk (A : Ty S) (σ : Shapes K) (s : Shape K) (γ : Env K) (x : Val K) :
    eval w A.wk σ s (γ, x) = eval w A (tail σ) s (pop γ, x) := renOK w A Nat.succ σ s γ x

theorem shape_wk (t : Tm S) (σ : Shapes K) : shape w t.wk σ = shape w t (tail σ) :=
  (renOK w t Nat.succ σ).1

theorem val_wk (t : Tm S) (σ : Shapes K) (γ : Env K) :
    val w t.wk σ γ = val w t (tail σ) (pop γ) := (renOK w t Nat.succ σ).2 γ

/-- The shapes of a substitution. -/
def subShapes (τ : Nat → Tm S) (σ : Shapes K) : Shapes K := fun i => shape w (τ i) σ

/-- The environment of a substitution. -/
def subEnv (τ : Nat → Tm S) (σ : Shapes K) (γ : Env K) : Env K := (γ.1, fun i => val w (τ i) σ γ)

theorem subEnv_zero (τ : Nat → Tm S) (σ : Shapes K) : subEnv w τ σ 0 = 0 :=
  Prod.ext rfl (funext fun _ => map_zero _)

theorem subShapes_lift (τ : Nat → Tm S) (s : Shape K) (σ : Shapes K) :
    subShapes w (lift τ) (cons s σ) = cons s (subShapes w τ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact shape_wk w (τ i) _

theorem subEnv_lift (τ : Nat → Tm S) (s : Shape K) (σ : Shapes K) (x : Val K) (γ : Env K) :
    subEnv w (lift τ) (cons s σ) (push x γ) = push x (subEnv w τ σ γ) := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i with
  | zero => rfl
  | succ i => exact val_wk w (τ i) _ _

private def SubOK (w : Weight S K) : {k : Kind} → Exp S k → Prop
  | .ty, A => ∀ τ σ s γ x, eval w (A.subst τ) σ s (γ, x) =
      eval w A (subShapes w τ σ) s (subEnv w τ σ γ, x)
  | .tm, t => ∀ τ σ, shape w (t.subst τ) σ = shape w t (subShapes w τ σ) ∧
      ∀ γ, val w (t.subst τ) σ γ = val w t (subShapes w τ σ) (subEnv w τ σ γ)

private theorem subOK {k : Kind} (t : Exp S k) : SubOK w t := by
  induction t with
  | sig A B iA iB =>
      intro τ σ s γ x
      exact congrArg₂ pair (iA τ σ _ γ _)
        ((iB _ _ _ _ _).trans (by rw [subEnv_lift, subShapes_lift]))
  | id A a b iA ia ib =>
      intro τ σ s γ x
      rw [Exp.subst, eval_id, eval_id, (ib τ σ).2, (ia τ σ).2, (ia τ σ).1, iA, subEnv_zero]
  | el a ia => intro τ σ s γ x; rw [Exp.subst, eval_el, eval_el, (ia τ σ).2, (ia τ σ).1]
  | pair B a b _ ia ib =>
      exact fun τ σ => ⟨congrArg₂ pair (ia τ σ).1 (ib τ σ).1,
        fun γ => congrArg₂ pair ((ia τ σ).2 γ) ((ib τ σ).2 γ)⟩
  | fst s ih =>
      exact fun τ σ => ⟨congrArg fst (ih τ σ).1, fun γ => congrArg fst ((ih τ σ).2 γ)⟩
  | snd s ih =>
      exact fun τ σ => ⟨congrArg snd (ih τ σ).1, fun γ => congrArg snd ((ih τ σ).2 γ)⟩
  | J C a d b p iC _ id ib ip =>
      refine fun τ σ => ⟨(id τ σ).1, fun γ => ?_⟩
      rw [Exp.subst, val_J, val_J, (id τ σ).2, (id τ σ).1, (ib τ σ).1, (ip τ σ).2, iC,
        subEnv_lift, subEnv_lift, subEnv_zero, subShapes_lift, subShapes_lift]
  | split A B C c s _ _ _ ic is =>
      refine fun τ σ => ⟨?_, fun γ => ?_⟩
      · rw [Exp.subst, shape_split, shape_split, (is τ σ).1, (ic _ _).1, subShapes_lift,
          subShapes_lift]
      · rw [Exp.subst, val_split, val_split, (is τ σ).1, (is τ σ).2, (ic _ _).2, subShapes_lift,
          subShapes_lift, subEnv_lift, subEnv_lift]
  | code A iA =>
      refine fun τ σ => ⟨funext fun _ => AddMonoidHom.ext fun x => ?_, fun γ => iA τ σ 0 γ 0⟩
      exact (iA τ σ 0 0 x).trans (by rw [subEnv_zero]; rfl)
  | pack A a _ ia => exact fun τ σ => ⟨rfl, (ia τ σ).2⟩
  | unpack A x _ ix => exact fun τ σ => ⟨rfl, (ix τ σ).2⟩
  | pairEta A B s _ _ is =>
      intro τ σ
      cases A <;> cases B <;> try exact ⟨rfl, fun _ => rfl⟩
      exact ⟨rfl, fun γ => funext fun f =>
        congrArg (fun x : Val K => γ.1 • w.eta + w.slide (x f)) ((is τ σ).2 γ)⟩
  | triangle A X => intro τ σ; cases X <;> exact ⟨rfl, fun _ => rfl⟩
  | packUnpack A x =>
      intro τ σ
      cases A with
      | id A => cases A <;> exact ⟨rfl, fun _ => rfl⟩
      | _ => exact ⟨rfl, fun _ => rfl⟩
  | var i => exact fun τ σ => ⟨rfl, fun _ => rfl⟩
  | base => intro τ σ s γ x; rfl
  | fam => intro τ σ s γ x; rfl
  | pi => intro τ σ s γ x; rfl
  | univ => intro τ σ s γ x; rfl
  | nat => intro τ σ s γ x; rfl
  | _ => intro τ σ; exact ⟨rfl, fun _ => rfl⟩

theorem eval_subst (A : Ty S) (τ : Nat → Tm S) (σ : Shapes K) (s : Shape K) (γ : Env K)
    (x : Val K) : eval w (A.subst τ) σ s (γ, x) =
      eval w A (subShapes w τ σ) s (subEnv w τ σ γ, x) := subOK w A τ σ s γ x

theorem shape_subst (t : Tm S) (τ : Nat → Tm S) (σ : Shapes K) :
    shape w (t.subst τ) σ = shape w t (subShapes w τ σ) := (subOK w t τ σ).1

theorem val_subst (t : Tm S) (τ : Nat → Tm S) (σ : Shapes K) (γ : Env K) :
    val w (t.subst τ) σ γ = val w t (subShapes w τ σ) (subEnv w τ σ γ) := (subOK w t τ σ).2 γ

theorem subShapes_inst (a : Tm S) (σ : Shapes K) :
    subShapes w (inst a) σ = cons (shape w a σ) σ := funext fun i => by cases i <;> rfl

theorem subEnv_inst (a : Tm S) (σ : Shapes K) (γ : Env K) :
    subEnv w (inst a) σ γ = push (val w a σ γ) γ :=
  Prod.ext rfl (funext fun i => by cases i <;> rfl)

theorem subShapes_inst₂ (b p : Tm S) (σ : Shapes K) :
    subShapes w (inst₂ b p) σ = cons (shape w p σ) (cons (shape w b σ) σ) :=
  funext fun i => by rcases i with _ | _ | i <;> rfl

theorem subEnv_inst₂ (b p : Tm S) (σ : Shapes K) (γ : Env K) :
    subEnv w (inst₂ b p) σ γ = push (val w p σ γ) (push (val w b σ γ) γ) :=
  Prod.ext rfl (funext fun i => by rcases i with _ | _ | i <;> rfl)

/-! ## The shapes of a type -/

/-- The shapes that the points of a type have. -/
def Fits (w : Weight S K) : {k : Kind} → Exp S k → Shapes K → Shape K → Prop
  | _, .sig A B, σ, s => Fits w A σ (fst s) ∧ Fits w B (cons (fst s) σ) (snd s)
  | _, .id _ a b, σ, s => s = 0 ∧ shape w b σ = shape w a σ
  | _, .univ, _, s => ∀ x, lin s (lin s x) = 0
  | _, _, _, s => s = 0

theorem fits_subst (A : Ty S) : ∀ (τ : Nat → Tm S) (σ : Shapes K) (s : Shape K),
    Fits w (A.subst τ) σ s ↔ Fits w A (subShapes w τ σ) s := by
  have h : ∀ {k : Kind} (t : Exp S k), match k, t with
      | .ty, A => ∀ (τ : Nat → Tm S) (σ : Shapes K) (s : Shape K),
        Fits w (A.subst τ) σ s ↔ Fits w A (subShapes w τ σ) s
      | .tm, _ => True := by
    intro k t
    induction t with
    | sig A B iA iB =>
        intro τ σ s
        rw [Exp.subst, Fits, Fits, iA, iB, subShapes_lift]
    | id A a b _ _ _ => intro τ σ s; rw [Exp.subst, Fits, Fits, shape_subst, shape_subst]
    | base => intro τ σ s; rfl
    | fam => intro τ σ s; rfl
    | pi => intro τ σ s; rfl
    | univ => intro τ σ s; rfl
    | el => intro τ σ s; rfl
    | nat => intro τ σ s; rfl
    | _ => trivial
  exact h A

theorem fits_wk (A : Ty S) (σ : Shapes K) (s : Shape K) :
    Fits w A.wk σ s ↔ Fits w A (tail σ) s := by
  rw [Exp.wk, Exp.ren_eq_subst, fits_subst]; rfl

/-- The shapes of the variables fit their types. -/
def FitsCtx (w : Weight S K) : Ctx S → Shapes K → Prop
  | [], _ => True
  | A :: Γ, σ => FitsCtx w Γ (tail σ) ∧ Fits w A (tail σ) (σ 0)

/-- The boundary of an environment. -/
def boundary (w : Weight S K) : Ctx S → Shapes K → Env K → Env K
  | [], _, _ => 0
  | A :: Γ, σ, γ => push (eval w A (tail σ) (σ 0) (pop γ, γ.2 0)) (boundary w Γ (tail σ) (pop γ))

theorem boundary_push (A : Ty S) (Γ : Ctx S) (s : Shape K) (σ : Shapes K) (x : Val K) (γ : Env K) :
    boundary w (A :: Γ) (cons s σ) (push x γ) =
      push (eval w A σ s (γ, x)) (boundary w Γ σ γ) := rfl

theorem boundary_zero : ∀ (Γ : Ctx S) (σ : Shapes K), boundary w Γ σ (0 : Env K) = 0
  | [], _ => rfl
  | A :: Γ, σ => by
      change push (eval w A _ _ (0 : Env K × Val K)) (boundary w Γ _ 0) = 0
      rw [map_zero, boundary_zero Γ, Chain.push_zero]

theorem boundary_fst : ∀ (Γ : Ctx S) (σ : Shapes K) (γ : Env K), (boundary w Γ σ γ).1 = 0
  | [], _, _ => rfl
  | _ :: Γ, _, γ => boundary_fst Γ _ (pop γ)

theorem isSmall_subst (A : Ty S) (τ : Nat → Tm S) : (A.subst τ).IsSmall ↔ A.IsSmall := by
  have h : ∀ {k : Kind} (t : Exp S k) (τ : Nat → Tm S), match k, t with
      | .ty, A => (A.subst τ).IsSmall ↔ A.IsSmall
      | .tm, _ => True := by
    intro k t
    induction t with
    | sig A B iA iB => exact fun τ => and_congr (iA τ) (iB _)
    | pi A B iA iB => exact fun τ => and_congr (iA τ) (iB _)
    | id A a b iA _ _ => exact fun τ => iA τ
    | _ => intro τ; trivial
  exact h A τ

theorem hasCode_subst (A : Ty S) (τ : Nat → Tm S) : (A.subst τ).HasCode ↔ A.HasCode := by
  have h : ∀ {k : Kind} (t : Exp S k) (τ : Nat → Tm S), match k, t with
      | .ty, A => (A.subst τ).HasCode ↔ A.HasCode
      | .tm, _ => True := by
    intro k t
    induction t with
    | sig A B iA iB => exact fun τ => and_congr (iA τ) (iB _)
    | pi A B _ iB => exact fun τ => and_congr (isSmall_subst A τ) (iB _)
    | id A a b _ _ _ => exact fun τ => isSmall_subst A τ
    | _ => intro τ; trivial
  exact h A τ

theorem isSmall_wk (A : Ty S) : A.wk.IsSmall ↔ A.IsSmall := by
  rw [Exp.wk, Exp.ren_eq_subst]; exact isSmall_subst A _

theorem hasCode_wk (A : Ty S) : A.wk.HasCode ↔ A.HasCode := by
  rw [Exp.wk, Exp.ren_eq_subst]; exact hasCode_subst A _

/-! ## Soundness -/

/-- For all shapes that fit, the boundary of a boundary is zero.  Points of a type with a code have
the shape `0`. -/
structure GoodTy (w : Weight S K) (Γ : Ctx S) (A : Ty S) : Prop where
  square : ∀ {σ}, FitsCtx w Γ σ → ∀ {s}, Fits w A σ s → ∀ γ x,
    eval w A σ s (boundary w Γ σ γ, eval w A σ s (γ, x)) = 0
  code : A.HasCode → ∀ {σ}, FitsCtx w Γ σ → Fits w A σ 0
  small : A.IsSmall → ∀ {σ}, FitsCtx w Γ σ → ∀ {s}, Fits w A σ s → s = 0

/-- The shape of a term fits its type, and the term commutes with the boundaries. -/
def GoodTm (w : Weight S K) (Γ : Ctx S) (t : Tm S) (A : Ty S) : Prop :=
  ∀ ⦃σ⦄, FitsCtx w Γ σ → Fits w A σ (shape w t σ) ∧
    ∀ γ, eval w A σ (shape w t σ) (γ, val w t σ γ) = val w t σ (boundary w Γ σ γ)

/-- What soundness says about each judgement. -/
def Good (w : Weight S K) : Judgement S → Prop
  | ctx Γ => ∀ i A, Lookup Γ i A → GoodTy w Γ A ∧ GoodTm w Γ (.var i) A
  | ty Γ A => GoodTy w Γ A
  | tm Γ t A => GoodTy w Γ A ∧ GoodTm w Γ t A

variable {w} {Γ : Ctx S} {A B C : Ty S} {a b d p : Tm S}

theorem GoodTy.wk (h : GoodTy w Γ A) : GoodTy w (B :: Γ) A.wk where
  square := fun hσ s hs γ x => by
    rw [eval_wk, eval_wk]; exact h.square hσ.1 ((fits_wk w A _ _).1 hs) _ _
  code := fun hc σ hσ => (fits_wk w A _ _).2 (h.code ((hasCode_wk A).1 hc) hσ.1)
  small := fun hc σ hσ s hs => h.small ((isSmall_wk A).1 hc) hσ.1 ((fits_wk w A _ _).1 hs)

theorem GoodTy.trivial (e : ∀ σ s, eval w A σ s = 0) (hs : ∀ σ s, Fits w A σ s ↔ s = 0) :
    GoodTy w Γ A :=
  ⟨fun _ _ _ _ _ => by rw [e]; rfl, fun _ σ _ => (hs σ 0).2 rfl, fun _ σ _ s h => (hs σ s).1 h⟩

theorem GoodTy.sig (hA : GoodTy w Γ A) (hB : GoodTy w (A :: Γ) B) : GoodTy w Γ (.sig A B) where
  square := fun {σ} hσ {s} hs γ x => by
    rw [eval_sig, eval_sig, fst_pair, snd_pair, hA.square hσ hs.1, ← boundary_push,
      hB.square (σ := cons (fst s) σ) ⟨hσ, hs.1⟩ hs.2, Chain.pair_zero]
  code := fun hc σ hσ => ⟨hA.code hc.1 hσ, hB.code hc.2 (σ := cons 0 σ) ⟨hσ, hA.code hc.1 hσ⟩⟩
  small := fun hc σ hσ s hs => by
    rw [← pair_eta s, hA.small hc.1 hσ hs.1, hB.small hc.2 (σ := cons (fst s) σ) ⟨hσ, hs.1⟩ hs.2,
      Chain.pair_zero]

theorem GoodTy.at_zero (hA : GoodTy w Γ A) {σ : Shapes K} (hσ : FitsCtx w Γ σ) {s : Shape K}
    (hs : Fits w A σ s) (x : Val K) : eval w A σ s (0, eval w A σ s (0, x)) = 0 := by
  have := hA.square hσ hs 0 x
  rwa [boundary_zero] at this

theorem GoodTy.id (hA : GoodTy w Γ A) (ha : GoodTm w Γ a A) (hb : GoodTm w Γ b A) :
    GoodTy w Γ (.id A a b) where
  square := fun {σ} hσ {s} hs γ x => by
    have e : eval w A σ (shape w a σ)
        (0, val w b σ γ - val w a σ γ - eval w A σ (shape w a σ) (0, x)) =
        eval w A σ (shape w b σ) (γ, val w b σ γ) - eval w A σ (shape w a σ) (γ, val w a σ γ) -
          eval w A σ (shape w a σ) (0, eval w A σ (shape w a σ) (0, x)) := by
      rw [hs.2, ← map_sub, ← map_sub]
      exact congrArg _ (Prod.ext (by simp) rfl)
    rw [eval_id, eval_id, e, (ha hσ).2, (hb hσ).2, hA.at_zero hσ (ha hσ).1, sub_zero, sub_self]
  code := fun hc σ hσ => ⟨rfl, (hA.small hc hσ (hb hσ).1).trans (hA.small hc hσ (ha hσ).1).symm⟩
  small := fun _ _ _ _ hs => hs.1

theorem GoodTy.univ : GoodTy w Γ (.univ : Ty S) where
  square := fun _ s hs γ x => by rw [eval_univ, eval_univ, map_neg, hs]; simp
  code := fun h => h.elim
  small := fun h => h.elim

theorem GoodTy.el (ha : GoodTm w Γ a .univ) : GoodTy w Γ (.el a) where
  square := fun {σ} hσ s _ γ x => by
    obtain ⟨h₁, h₂⟩ := ha hσ
    have := h₂ γ
    rw [eval_univ] at this
    rw [eval_el, eval_el, map_add, h₁, ← this, add_zero, neg_add_cancel]
  code := fun _ _ _ => rfl
  small := fun _ _ _ _ h => h

theorem GoodTm.code (hc : A.HasCode) (hA : GoodTy w Γ A) : GoodTm w Γ (.code A) .univ := by
  refine fun σ hσ => ⟨fun x => ?_, fun γ => ?_⟩
  · rw [lin_code, lin_code]; exact hA.at_zero hσ (hA.code hc hσ) x
  · have h := hA.square hσ (hA.code hc hσ) γ 0
    rw [eval_univ, lin_code, val_code, val_code]
    rw [show ((boundary w Γ σ γ, eval w A σ 0 (γ, 0)) : Env K × Val K) =
      (boundary w Γ σ γ, 0) + (0, eval w A σ 0 (γ, 0)) by simp, map_add] at h
    exact neg_eq_of_add_eq_zero_left h

/-- The elements of the code of `A` have the differential of `A`. -/
theorem eval_el_code (A : Ty S) (σ : Shapes K) (s : Shape K) (γ : Env K) (x : Val K) :
    eval w (.el (.code A)) σ s (γ, x) = eval w A σ 0 (γ, x) := by
  rw [eval_el, val_code, lin_code, ← map_add]
  simp

theorem GoodTy.subst {τ : Nat → Tm S} {Δ : Ctx S} (hA : GoodTy w Γ A)
    (hτ : ∀ {σ}, FitsCtx w Δ σ → FitsCtx w Γ (subShapes w τ σ) ∧
      ∀ γ, subEnv w τ σ (boundary w Δ σ γ) = boundary w Γ (subShapes w τ σ) (subEnv w τ σ γ)) :
    GoodTy w Δ (A.subst τ) where
  square := fun hσ s hs γ x => by
    rw [eval_subst, eval_subst, (hτ hσ).2]
    exact hA.square (hτ hσ).1 ((fits_subst w A _ _ _).1 hs) _ _
  code := fun hc σ hσ =>
    (fits_subst w A _ _ _).2 (hA.code ((hasCode_subst A τ).1 hc) (hτ hσ).1)
  small := fun hc σ hσ s hs =>
    hA.small ((isSmall_subst A τ).1 hc) (hτ hσ).1 ((fits_subst w A _ _ _).1 hs)

theorem GoodTy.inst (hB : GoodTy w (A :: Γ) B) (ha : GoodTm w Γ a A) :
    GoodTy w Γ (B.subst (inst a)) := hB.subst fun {σ} hσ => by
  rw [subShapes_inst]
  refine ⟨⟨hσ, (ha hσ).1⟩, fun γ => ?_⟩
  rw [subEnv_inst, subEnv_inst, boundary_push, (ha hσ).2]

theorem fits_pathCtx {σ : Shapes K} (hσ : FitsCtx w Γ σ) (ha : Fits w A σ (shape w a σ))
    {s : Shape K} (hs : s = shape w a σ) : FitsCtx w (pathCtx Γ A a) (cons 0 (cons s σ)) :=
  ⟨⟨hσ, hs ▸ ha⟩, rfl, hs.trans (shape_wk w a (cons s σ)).symm⟩

theorem GoodTy.inst₂ (hC : GoodTy w (pathCtx Γ A a) C) (ha : GoodTm w Γ a A)
    (hb : GoodTm w Γ b A) (hp : GoodTm w Γ p (.id A a b)) :
    GoodTy w Γ (C.subst (inst₂ b p)) := hC.subst fun {σ} hσ => by
  rw [subShapes_inst₂, (hp hσ).1.1]
  refine ⟨fits_pathCtx hσ (ha hσ).1 (hp hσ).1.2, fun γ => ?_⟩
  rw [subEnv_inst₂, subEnv_inst₂, boundary_push, boundary_push, (hb hσ).2, ← (hp hσ).2,
    (hp hσ).1.1, eval_id, eval_id, val_wk, eval_wk, shape_wk]
  rfl

/-- A step: a path of value and shape `0` between terms with the same value and shape. -/
theorem GoodTm.step {t : Tm S} (h : ∀ σ, shape w t σ = 0) (h' : ∀ σ γ, val w t σ γ = 0)
    (e : ∀ {σ}, FitsCtx w Γ σ → shape w b σ = shape w a σ ∧ ∀ γ, val w b σ γ = val w a σ γ) :
    GoodTm w Γ t (.id A a b) := fun σ hσ => ⟨⟨h σ, (e hσ).1⟩, fun γ => by
  rw [eval_id, h', h', (e hσ).2]
  change _ - _ - eval w A σ _ (0 : Env K × Val K) = 0
  rw [map_zero, sub_self, sub_zero]⟩

theorem GoodTm.congr {t : Tm S} (ha : GoodTm w Γ a A)
    (e : ∀ {σ}, FitsCtx w Γ σ → shape w a σ = shape w t σ ∧ ∀ γ, val w a σ γ = val w t σ γ) :
    GoodTm w Γ t A := fun _ hσ => ⟨(e hσ).1 ▸ (ha hσ).1, fun γ => by
  rw [← (e hσ).1, ← (e hσ).2, ← (e hσ).2, (ha hσ).2]⟩

/-- **Path induction.** -/
theorem GoodTm.J (hC : GoodTy w (pathCtx Γ A a) C) (ha : GoodTm w Γ a A) (_hb : GoodTm w Γ b A)
    (hp : GoodTm w Γ p (.id A a b))
    (hd : GoodTm w Γ d (C.subst (DependentPath.inst₂ a (.refl a)))) :
    GoodTm w Γ (.J C a d b p) (C.subst (DependentPath.inst₂ b p)) := fun σ hσ => by
  obtain ⟨⟨p₀, ab⟩, hp'⟩ := hp hσ
  obtain ⟨d₀, hd'⟩ := hd hσ
  rw [fits_subst, subShapes_inst₂, show shape w (.refl a) σ = 0 from rfl] at d₀
  refine ⟨?_, fun γ => ?_⟩
  · rw [fits_subst, subShapes_inst₂, p₀, ab]; exact d₀
  have k := hC.square (fits_pathCtx hσ (ha hσ).1 rfl) d₀ (push 0 (push (val w p σ γ) 0)) 0
  have hp' := hp' γ
  have hd' := hd' γ
  rw [boundary_push, boundary_push, boundary_zero, eval_id, val_wk, eval_wk, shape_wk,
    Chain.pop_push] at k
  rw [eval_id] at hp'
  rw [eval_subst, subShapes_inst₂, subEnv_inst₂, show shape w (.refl a) σ = 0 from rfl] at hd'
  change eval w C _ _ (push (val w p σ γ - val w a σ 0 - eval w A σ _ (0 : Env K × Val K)) _,
    _) = 0 at k
  rw [map_zero, map_zero, sub_zero, sub_zero] at k
  have e : (push (val w p σ γ) (push (val w b σ γ) γ) : Env K) =
      push (val w (.refl a) σ γ) (push (val w a σ γ) γ) + (push (val w p σ γ)
        (push (eval w A σ (shape w a σ) (0, val w p σ γ)) 0) +
          push 0 (push (val w p σ (boundary w Γ σ γ)) 0)) := by
    rw [← Chain.push_add, ← Chain.push_add, ← Chain.push_add, ← Chain.push_add, ← hp',
      show val w (.refl a) σ γ = 0 from rfl]
    congr 2 <;> simp
  rw [eval_subst, subShapes_inst₂, subEnv_inst₂, val_J, val_J, p₀, ab, e,
    show shape w (.J C a d b p) σ = shape w d σ from rfl, Chain.split, hd',
    ← add_zero (eval w C _ _ (push 0 (push (val w p σ γ) 0), 0)), Chain.split, k, zero_add]

/-! ## The elimination rule of pairs -/

section Split

variable {c s : Tm S} (hc : GoodTm w (B :: A :: Γ) c (C.atPair B))
include hc

/-- **Elimination of a pair.** -/
theorem GoodTm.split (hs : GoodTm w Γ s (.sig A B)) :
    GoodTm w Γ (.split A B C c s) (C.subst (DependentPath.inst s)) := fun σ hσ => by
  obtain ⟨⟨h₁, h₂⟩, h⟩ := hs hσ
  obtain ⟨k₁, k₂⟩ := hc (σ := cons (snd (shape w s σ)) (cons (fst (shape w s σ)) σ)) ⟨⟨hσ, h₁⟩, h₂⟩
  have e : ∀ x y : Shape K, subShapes w (cons (Tm.pairVars B) fun i => .var (i + 2))
      (cons y (cons x σ)) = cons (pair x y) σ := fun x y => funext fun i => by cases i <;> rfl
  have e' : ∀ (x y : Shape K) (u v : Val K) (γ : Env K),
      subEnv w (cons (Tm.pairVars B) fun i => .var (i + 2)) (cons y (cons x σ))
        (push v (push u γ)) = push (pair u v) γ := fun x y u v γ =>
    Prod.ext rfl (funext fun i => by cases i <;> rfl)
  rw [Exp.atPair, fits_subst, e, pair_eta] at k₁
  refine ⟨by rw [fits_subst, subShapes_inst]; exact k₁, fun γ => ?_⟩
  have := k₂ (push (snd (val w s σ γ)) (push (fst (val w s σ γ)) γ))
  rw [Exp.atPair, eval_subst, e, e', pair_eta, pair_eta, boundary_push, boundary_push] at this
  rw [eval_subst, subShapes_inst, subEnv_inst, shape_split, val_split, val_split, this, ← h,
    eval_sig, fst_pair, snd_pair]

omit hc in
/-- The elimination rule computes at a pair, without a change of values. -/
theorem split_pair (c a b : Tm S) (σ : Shapes K) :
    shape w (Tm.at₂ c a b) σ = shape w (.split A B C c (.pair B a b)) σ ∧
      ∀ γ, val w (Tm.at₂ c a b) σ γ = val w (.split A B C c (.pair B a b)) σ γ := by
  have e : shape w (.pair B a b) σ = pair (shape w a σ) (shape w b σ) := rfl
  refine ⟨?_, fun γ => ?_⟩
  · rw [Tm.at₂, shape_subst, subShapes_inst₂, shape_split, e, fst_pair, snd_pair]
  · rw [Tm.at₂, val_subst, subShapes_inst₂, subEnv_inst₂, val_split, e, fst_pair, snd_pair,
      show val w (.pair B a b) σ γ = pair (val w a σ γ) (val w b σ γ) from rfl, fst_pair, snd_pair]

end Split

/-! ## Path operations -/

theorem val_J_zero {σ : Shapes K} {γ : Env K} (h : val w p σ γ = 0) :
    val w (.J C a d b p) σ γ = val w d σ γ := by
  rw [val_J, h, Chain.push_zero, Chain.push_zero, ← Prod.zero_eq_mk, map_zero, add_zero]

theorem val_symm (A : Ty S) (a b p : Tm S) (σ : Shapes K) (γ : Env K) :
    val w (Tm.symm A a b p) σ γ = - val w p σ γ := by
  rw [Tm.symm, val_J, eval_id, val_wk, val_wk, ← Prod.zero_eq_mk]
  change 0 + (val w a _ 0 - val w p σ γ - eval w A.wk.wk _ _ 0) = _
  rw [map_zero, map_zero, zero_add, zero_sub, sub_zero]

theorem val_trans (A : Ty S) (a b c p q : Tm S) (σ : Shapes K) (γ : Env K) :
    val w (Tm.trans A a b c p q) σ γ = val w p σ γ + val w q σ γ := by
  rw [Tm.trans, val_J, eval_id, val_wk, val_wk, ← Prod.zero_eq_mk]
  change _ + (val w q σ γ - val w a _ 0 - eval w A.wk.wk _ _ 0) = _
  rw [map_zero, map_zero, sub_zero, sub_zero]

theorem val_quote {v v' : G.Vertex} (p : BasePath G v v') (σ : Shapes K) (γ : Env K) :
    val w (quote S p) σ γ = 0 := by
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => rw [quote, val_symm, ih, neg_zero]
  | trans p q ih ih' => rw [quote, val_trans, ih, ih', add_zero]

theorem shape_quote {v v' : G.Vertex} (p : BasePath G v v') (σ : Shapes K) :
    shape w (quote S p) σ = 0 := by
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => rfl
  | trans p q ih ih' => exact ih

theorem val_map {X : Ty S} {u : Tm S} {σ : Shapes K} {γ : Env K} (h : val w p σ γ = 0) :
    val w (Tm.map X u a b p) σ γ = 0 := val_J_zero h

theorem val_obsEta (hT : S.Triangle) (A X B : Ty S) (h s : Tm S) (σ : Shapes K) (γ : Env K) :
    val w (Tm.obsEta A X B h s) σ γ = 0 := val_map (val_pairEta w hT A B s σ γ)

theorem val_obsBeta (X B : Ty S) (h s : Tm S) (σ : Shapes K) (γ : Env K) :
    val w (Tm.obsBeta X B h s) σ γ = 0 := by
  rw [Tm.obsBeta, Tm.map₂, val_trans, val_symm, val_trans, val_map rfl, val_map rfl, val_map rfl]
  simp

variable (w)

/-- The weight of a closed term. -/
def weight (t : Tm S) : K := val w t 0 (1, 0) fun _ => false

theorem val_map_eq (X : Ty S) (t a b p : Tm S) (σ : Shapes K) (γ : Env K) :
    val w (Tm.map X t a b p) σ γ = val w t (cons 0 (cons (shape w b σ) σ))
      (Chain.push 0 (Chain.push (val w p σ γ) 0)) := by
  rw [Tm.map, val_J, eval_id, val_wk, val_wk]
  change 0 + (_ - val w _ _ 0 - eval w X.wk.wk _ _ 0) = _
  rw [map_zero, map_zero, sub_zero, sub_zero, zero_add]

theorem weight_trans (A : Ty S) (a b c p q : Tm S) :
    weight w (Tm.trans A a b c p q) = weight w p + weight w q :=
  congrFun (val_trans A a b c p q _ _) _

theorem weight_symm (A : Ty S) (a b p : Tm S) : weight w (Tm.symm A a b p) = - weight w p :=
  congrFun (val_symm A a b p _ _) _

/-- A term applied to a path with the value zero has the value zero. -/
theorem val_map_zero {X : Ty S} {t a b p : Tm S} {σ : Shapes K} {γ : Env K}
    (h : val w p σ γ = 0) : val w (Tm.map X t a b p) σ γ = 0 := by
  rw [val_map_eq, h, Chain.push_zero, Chain.push_zero, map_zero]

end Shaped

open Shaped

/-- **Soundness.**  In a calculus without functions, without the rule for sets and without numbers
every derivable judgement holds in the model, for all weights. -/
theorem Derivable.shaped (hF : ¬ S.Functions) (hT : ¬ S.Sets) (hN : ¬ S.Numbers)
    {R : Relations G} {j : Judgement S} (w : Weight S K) (h : Derivable R j) : Shaped.Good w j := by
  have base : ∀ {Γ : Ctx S}, GoodTy w Γ (.base : Ty S) :=
    .trivial (fun _ _ => rfl) fun _ _ => Iff.rfl
  have fam : ∀ {Γ : Ctx S} {F a}, GoodTy w Γ (.fam F a : Ty S) :=
    .trivial (fun _ _ => rfl) fun _ _ => Iff.rfl
  have vertex : ∀ {Γ : Ctx S} {v}, GoodTm w Γ (.vertex v) (.base : Ty S) :=
    fun _ => ⟨rfl, fun _ => rfl⟩
  have point : ∀ {Γ : Ctx S} {F v} {x : S.Pt F v} {a}, GoodTm w Γ (.point x) (.fam F a : Ty S) :=
    fun _ => ⟨rfl, fun _ => rfl⟩
  have quoteOK : ∀ {Γ : Ctx S} {v v' : G.Vertex} (p : BasePath G v v'),
      GoodTm w Γ (quote S p) (.id .base (.vertex v) (.vertex v')) := fun p =>
    .step (shape_quote p) (val_quote p) fun _ => ⟨rfl, fun _ => rfl⟩
  induction h with
  | nil => exact fun _ _ l => nomatch l
  | cons _ _ ih ih' =>
      intro i B l
      cases l with
      | zero =>
          refine ⟨ih'.wk, fun _ hσ => ⟨(fits_wk w _ _ _).2 hσ.2, fun γ => ?_⟩⟩
          rw [eval_wk]; rfl
      | succ l =>
          refine ⟨(ih _ _ l).1.wk, fun _ hσ => ?_⟩
          obtain ⟨h₁, h₂⟩ := (ih _ _ l).2 hσ.1
          refine ⟨(fits_wk w _ _ _).2 h₁, fun γ => ?_⟩
          rw [eval_wk]; exact h₂ (Chain.pop γ)
  | base => exact base
  | fam => exact fam
  | sig _ _ iA iB => exact iA.sig iB
  | id _ _ _ iA ia ib => exact iA.id ia.2 ib.2
  | var _ l ih => exact ih _ _ l
  | vertex => exact ⟨base, vertex⟩
  | point => exact ⟨fam, point⟩
  | edge e =>
      exact ⟨base.id vertex vertex, .step (fun _ => rfl) (fun _ _ => rfl)
        fun _ => ⟨rfl, fun _ => rfl⟩⟩
  | @rel Γ v w' p q _ _ _ =>
      refine ⟨(base.id vertex vertex).id (quoteOK p) (quoteOK q), .step (fun _ => rfl)
        (fun _ _ => rfl) fun _ => ⟨?_, fun _ => ?_⟩⟩
      · rw [shape_quote, shape_quote]
      · rw [val_quote, val_quote]
  | @over Γ F v w' e x y =>
      have h : ∀ {σ : Shapes K} {γ}, val w (Tm.transport (.fam F (.var 0)) (.vertex v) (.vertex w')
          (.edge e) (.point (S := S) x)) σ γ = 0 := val_J_zero rfl
      exact ⟨fam.id (point.congr fun _ => ⟨rfl, fun _ => h.symm⟩) point,
        .step (fun _ => rfl) (fun _ _ => rfl) fun _ => ⟨rfl, fun _ => h.symm⟩⟩
  | @pair Γ A B a b _ _ _ _ iA iB ia ib =>
      refine ⟨iA.sig iB, fun σ hσ => ?_⟩
      obtain ⟨h₁, h₂⟩ := ib.2 hσ
      rw [fits_subst, subShapes_inst] at h₁
      refine ⟨⟨(ia.2 hσ).1, h₁⟩, fun γ => ?_⟩
      have := h₂ γ
      rw [eval_subst, subShapes_inst, subEnv_inst] at this
      exact congrArg₂ Chain.pair ((ia.2 hσ).2 γ) this
  | fst _ _ _ iA _ is =>
      exact ⟨iA, fun _ hσ => ⟨(is.2 hσ).1.1, fun γ => congrArg Chain.fst ((is.2 hσ).2 γ)⟩⟩
  | @snd Γ A B s _ _ _ _ iB is =>
      have h₁ : GoodTm w Γ (.fst s) A :=
        fun _ hσ => ⟨(is.2 hσ).1.1, fun γ => congrArg Chain.fst ((is.2 hσ).2 γ)⟩
      refine ⟨iB.inst h₁, fun _ hσ => ⟨?_, fun γ => ?_⟩⟩
      · rw [fits_subst, subShapes_inst]; exact (is.2 hσ).1.2
      · rw [eval_subst, subShapes_inst, subEnv_inst]
        exact congrArg Chain.snd ((is.2 hσ).2 γ)
  | refl _ _ iA ia => exact ⟨iA.id ia.2 ia.2, .step (fun _ => rfl) (fun _ _ => rfl)
      fun _ => ⟨rfl, fun _ => rfl⟩⟩
  | J _ _ _ _ _ _ iA ia ib ip iC id =>
      exact ⟨iC.inst₂ ia.2 ib.2 ip.2, .J iC ia.2 ib.2 ip.2 id.2⟩
  | fstBeta _ _ _ _ iA _ ia _ =>
      exact ⟨iA.id (ia.2.congr fun _ => ⟨rfl, fun _ => rfl⟩) ia.2, .step (fun _ => rfl)
        (fun _ _ => rfl) fun _ => ⟨rfl, fun _ => rfl⟩⟩
  | @sndBeta Γ A B a b _ _ _ _ _ _ _ ib =>
      have e : ∀ {σ : Shapes K}, FitsCtx w Γ σ → shape w b σ = shape w (Tm.transport B
          (.fst (.pair B a b)) a (.fstBeta B a b) (.snd (.pair B a b))) σ ∧ ∀ γ, val w b σ γ =
            val w (Tm.transport B (.fst (.pair B a b)) a (.fstBeta B a b)
              (.snd (.pair B a b))) σ γ :=
        fun {σ} _ => ⟨rfl, fun γ => by
          have : val w (Tm.transport B (.fst (.pair B a b)) a (.fstBeta B a b)
            (.snd (.pair B a b))) σ γ = val w (.snd (.pair B a b)) σ γ := val_J_zero rfl
          exact this.symm⟩
      exact ⟨ib.1.id (ib.2.congr e) ib.2, .step (fun _ => rfl) (fun _ _ => rfl) e⟩
  | @pairEta Γ A B s _ _ _ _ _ is =>
      have e : ∀ {σ : Shapes K}, FitsCtx w Γ σ →
          shape w s σ = shape w (.pair B (.fst s) (.snd s)) σ ∧
            ∀ γ, val w s σ γ = val w (.pair B (.fst s) (.snd s)) σ γ :=
        fun _ => ⟨(Chain.pair_eta _).symm, fun γ => (Chain.pair_eta _).symm⟩
      refine ⟨is.1.id (is.2.congr e) is.2, ?_⟩
      cases A <;> cases B <;> try exact .step (fun _ => rfl) (fun _ _ => rfl) e
      refine fun σ hσ => ⟨⟨rfl, (e hσ).1⟩, fun γ => funext fun f => ?_⟩
      have k : val w s σ (boundary w Γ σ γ) = 0 := ((is.2 hσ).2 γ).symm.trans Chain.pair_zero
      rw [eval_id, (e hσ).2, sub_self, val_eta, k, boundary_fst, zero_zsmul, zero_add]
      exact ((congrFun (congrArg (fun x => 0 - x) (Chain.pair_zero (K := K))) f).trans
        (sub_zero _)).trans (map_zero w.slide).symm
  | @jBeta Γ A C a d _ _ _ _ _ _ _ id =>
      have e : ∀ {σ : Shapes K}, FitsCtx w Γ σ → shape w d σ = shape w (.J C a d a (.refl a)) σ ∧
          ∀ γ, val w d σ γ = val w (.J C a d a (.refl a)) σ γ :=
        fun _ => ⟨rfl, fun γ => (val_J_zero (γ := γ) rfl).symm⟩
      exact ⟨id.1.id (id.2.congr e) id.2, .step (fun _ => rfl) (fun _ _ => rfl) e⟩
  | @triangle Γ A B X h s hS _ _ _ _ _ _ _ _ _ _ _ _ _ iE iE' =>
      have e : ∀ {σ : Shapes K}, FitsCtx w Γ σ →
          shape w (Tm.obsBeta X B h s) σ = shape w (Tm.obsEta A X B h s) σ ∧
            ∀ γ, val w (Tm.obsBeta X B h s) σ γ = val w (Tm.obsEta A X B h s) σ γ :=
        fun hσ => ⟨by rw [(iE.2 hσ).1.1, (iE'.2 hσ).1.1], fun γ => by
          rw [val_obsEta hS, val_obsBeta]⟩
      refine ⟨iE.1.id iE.2 iE'.2, ?_⟩
      cases X with
      | base =>
          refine fun σ hσ => ⟨⟨rfl, (e hσ).1⟩, fun γ => ?_⟩
          rw [eval_id, (e hσ).2, sub_self, eval_id, map_zero, map_zero]
          change (0 : Chain.Val K) - (0 - 0 - 0) = fun _ => (boundary w Γ σ γ).1 • w.triangle
          rw [boundary_fst, zero_zsmul]; simp; rfl
      | _ => exact .step (fun _ => rfl) (fun _ _ => rfl) e
  | pi h => exact absurd h hF
  | lam h => exact absurd h hF
  | app h => exact absurd h hF
  | lamBeta h => exact absurd h hF
  | fnExt h => exact absurd h hF
  | fnExtBeta h => exact absurd h hF
  | fnExtRefl h => exact absurd h hF
  | fnExtEta h => exact absurd h hF
  | fnExtTriangle h => exact absurd h hF
  | fnExtReflTriangle h => exact absurd h hF
  | univ => exact .univ
  | el _ _ ia => exact .el ia.2
  | code _ hc _ iA => exact ⟨.univ, .code hc iA⟩
  | pack _ hc _ _ iA ia =>
      refine ⟨.el (.code hc iA), fun _ hσ => ⟨rfl, fun γ => ?_⟩⟩
      have := (ia.2 hσ).2 γ
      rw [iA.small hc.isSmall hσ (ia.2 hσ).1] at this
      exact (eval_el_code _ _ _ _ _).trans this
  | unpack _ hc _ _ iA ix =>
      exact ⟨iA, fun _ hσ => ⟨iA.code hc hσ, fun γ =>
        (eval_el_code _ _ _ _ _).symm.trans ((ix.2 hσ).2 γ)⟩⟩
  | @unpackPack Γ A a _ hc _ _ iA ia =>
      have e : ∀ {σ : Shapes K}, FitsCtx w Γ σ → shape w a σ = shape w (.unpack A (.pack A a)) σ ∧
          ∀ γ, val w a σ γ = val w (.unpack A (.pack A a)) σ γ :=
        fun hσ => ⟨iA.small hc.isSmall hσ (ia.2 hσ).1, fun γ => rfl⟩
      exact ⟨iA.id (ia.2.congr e) ia.2, .step (fun _ => rfl) (fun _ _ => rfl) e⟩
  | @packUnpack Γ A x _ hc _ _ iA ix =>
      have e : ∀ {σ : Shapes K}, FitsCtx w Γ σ → shape w x σ = shape w (.pack A (.unpack A x)) σ ∧
          ∀ γ, val w x σ γ = val w (.pack A (.unpack A x)) σ γ :=
        fun hσ => ⟨(ix.2 hσ).1, fun γ => rfl⟩
      refine ⟨ix.1.id (ix.2.congr e) ix.2, ?_⟩
      cases A with
      | id A a b =>
          cases A with
          | base =>
              refine fun σ hσ => ⟨⟨rfl, (e hσ).1⟩, fun γ => ?_⟩
              rw [eval_id, (e hσ).2, sub_self, eval_el_code, eval_id, map_zero, map_zero]
              change (0 : Chain.Val K) - (0 - 0 - 0) = fun _ => (boundary w Γ σ γ).1 • w.code
              rw [boundary_fst, zero_zsmul]; simp; rfl
          | _ => exact .step (fun _ => rfl) (fun _ _ => rfl) e
      | _ => exact .step (fun _ => rfl) (fun _ _ => rfl) e
  | codeTriangle _ hC _ _ _ _ _ _ _ iv iv' =>
      refine ⟨iv.1.id iv.2 iv'.2, .step (fun _ => rfl) (fun _ _ => rfl) fun hσ => ⟨?_, fun γ => ?_⟩⟩
      · rw [(iv.2 hσ).1.1, (iv'.2 hσ).1.1]
      · exact (val_map (val_packUnpack w hC _ _ _ _)).symm
  | ua _ h => exact absurd h hF
  | uaBeta _ h => exact absurd h hF
  | isSet h => exact absurd h hT
  | nat h => exact absurd h hN
  | zero h => exact absurd h hN
  | succ h => exact absurd h hN
  | natRec h => exact absurd h hN
  | zeroBeta h => exact absurd h hN
  | succBeta h => exact absurd h hN
  | split _ _ _ _ _ _ iA iB iC ic is => exact ⟨iC.inst is.2, .split ic.2 is.2⟩
  | @splitBeta Γ A B C c a b _ _ _ _ _ _ _ iA iB iC ic ia ib =>
      have hp : GoodTm w Γ (.pair B a b) (.sig A B) := fun σ hσ => by
        obtain ⟨h₁, h₂⟩ := ib.2 hσ
        rw [fits_subst, subShapes_inst] at h₁
        refine ⟨⟨(ia.2 hσ).1, h₁⟩, fun γ => ?_⟩
        have := h₂ γ
        rw [eval_subst, subShapes_inst, subEnv_inst] at this
        exact congrArg₂ Chain.pair ((ia.2 hσ).2 γ) this
      have hx : GoodTm w Γ (.split A B C c (.pair B a b)) _ := .split ic.2 hp
      have e := fun σ => split_pair (w := w) (A := A) (B := B) (C := C) c a b σ
      exact ⟨(iC.inst hp).id hx (hx.congr fun _ => ⟨(e _).1.symm, fun γ => ((e _).2 γ).symm⟩),
        .step (fun _ => rfl) (fun _ _ => rfl) fun _ => e _⟩

end ComputationalPaths.DependentPath
