/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.TypedPath.Presented

/-!
# Dependent types over a presented groupoid: syntax

`TypedPath` keeps distinct loops distinct, but none of its types depends on a
point.  This file sets up a small dependent type theory over the same data: a
graph `G`, relations `R` between base paths, and families of points over the
base.

* `Families G`: the family symbols.  Each has points over every vertex and says
  which points are carried to which along an edge.
* `Exp S k`: raw types (`k = .ty`) and raw terms (`k = .tm`), with de Bruijn
  variables.
* `ren`, `subst` and the lemmas that relate them.
* `Tm.symm`, `Tm.trans`, `Tm.transport`: inverse, composition and transport,
  defined by path induction.
* `quote p`: the term of a base path `p`.

## How computation of points enters paths

There is no judgement for equality of points or of types.  Each computation rule
is a term of identity type: `fstBeta a b` is a path from `fst (pair a b)` to `a`,
and `jBeta` is a path from path induction at reflexivity to the given term.  So a
type never changes silently.  `snd (pair a b)` lives over `fst (pair a b)` and
not over `a`, and it has to be transported along `fstBeta a b` before it can be
compared with `b`.

The typing rules are in `Typing.lean`.  Dependent functions, universes and the
simply typed functions of `TypedPath` are not included.
-/

namespace ComputationalPaths.DependentPath

open TypedPath

universe u

/-- Families of points over the base.  They are the generators of the dependent
types. -/
structure Families (G : Graph.{u}) where
  /-- The family symbols. -/
  Sym : Type u
  /-- The given points of a family over a vertex. -/
  Pt : Sym → G.Vertex → Type u
  /-- `Over e x y`: the edge `e` carries the point `x` to the point `y`. -/
  Over : ∀ {F : Sym} {v w : G.Vertex}, G.Edge v w → Pt F v → Pt F w → Prop

/-- The two kinds of expression. -/
inductive Kind where
  | ty
  | tm

variable {G : Graph.{u}}

/-- Raw expressions: types and terms. -/
inductive Exp (S : Families.{u} G) : Kind → Type u where
  /-- The base type. -/
  | base : Exp S .ty
  /-- The family `F` at the point `a` of the base. -/
  | fam (F : S.Sym) (a : Exp S .tm) : Exp S .ty
  /-- Dependent pairs.  `B` has one more variable. -/
  | sig (A B : Exp S .ty) : Exp S .ty
  /-- Paths from `a` to `b` in `A`. -/
  | id (A : Exp S .ty) (a b : Exp S .tm) : Exp S .ty
  | var (i : Nat) : Exp S .tm
  | vertex (v : G.Vertex) : Exp S .tm
  | point {F : S.Sym} {v : G.Vertex} (x : S.Pt F v) : Exp S .tm
  | edge {v w : G.Vertex} (e : G.Edge v w) : Exp S .tm
  /-- The path between two base paths that a relation provides. -/
  | rel {v w : G.Vertex} (p q : BasePath G v w) : Exp S .tm
  /-- The dependent path that an edge provides between two points of a family. -/
  | over {F : S.Sym} {v w : G.Vertex} (e : G.Edge v w) (x : S.Pt F v) (y : S.Pt F w) : Exp S .tm
  | refl (a : Exp S .tm) : Exp S .tm
  | pair (a b : Exp S .tm) : Exp S .tm
  | fst (s : Exp S .tm) : Exp S .tm
  | snd (s : Exp S .tm) : Exp S .tm
  /-- Path induction from `a`: the motive `C` has two more variables, an end `y`
  and a path `q` from `a` to `y`.  `d` is the case of `refl a`, and the result is
  for the end `b` and the path `p`. -/
  | J (C : Exp S .ty) (a d b p : Exp S .tm) : Exp S .tm
  /-- `fst (pair a b)` computes to `a`. -/
  | fstBeta (a b : Exp S .tm) : Exp S .tm
  /-- `snd (pair a b)`, transported along `fstBeta a b`, computes to `b`. -/
  | sndBeta (a b : Exp S .tm) : Exp S .tm
  /-- The pair of the projections of `s` computes to `s`. -/
  | pairEta (s : Exp S .tm) : Exp S .tm
  /-- Path induction at `refl a` computes to `d`. -/
  | jBeta (C : Exp S .ty) (a d : Exp S .tm) : Exp S .tm

/-- Raw types. -/
abbrev Ty (S : Families.{u} G) := Exp S .ty

/-- Raw terms. -/
abbrev Tm (S : Families.{u} G) := Exp S .tm

/-- Put `x` in front of a sequence. -/
def cons {X : Type u} (x : X) (f : Nat → X) : Nat → X
  | 0 => x
  | i + 1 => f i

@[simp] theorem cons_zero {X : Type u} (x : X) (f : Nat → X) : cons x f 0 = x := rfl

@[simp] theorem cons_succ {X : Type u} (x : X) (f : Nat → X) (i : Nat) :
    cons x f (i + 1) = f i := rfl

/-- Extend a renaming under a binder. -/
def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ρ i + 1

@[simp] theorem liftRen_zero (ρ : Nat → Nat) : liftRen ρ 0 = 0 := rfl

@[simp] theorem liftRen_succ (ρ : Nat → Nat) (i : Nat) : liftRen ρ (i + 1) = ρ i + 1 := rfl

variable {S : Families.{u} G} {k : Kind}

namespace Exp

/-- Rename the variables. -/
def ren : {k : Kind} → Exp S k → (Nat → Nat) → Exp S k
  | _, base, _ => base
  | _, fam F a, ρ => fam F (a.ren ρ)
  | _, sig A B, ρ => sig (A.ren ρ) (B.ren (liftRen ρ))
  | _, id A a b, ρ => id (A.ren ρ) (a.ren ρ) (b.ren ρ)
  | _, var i, ρ => var (ρ i)
  | _, vertex v, _ => vertex v
  | _, point x, _ => point x
  | _, edge e, _ => edge e
  | _, rel p q, _ => rel p q
  | _, over e x y, _ => over e x y
  | _, refl a, ρ => refl (a.ren ρ)
  | _, pair a b, ρ => pair (a.ren ρ) (b.ren ρ)
  | _, fst s, ρ => fst (s.ren ρ)
  | _, snd s, ρ => snd (s.ren ρ)
  | _, J C a d b p, ρ =>
      J (C.ren (liftRen (liftRen ρ))) (a.ren ρ) (d.ren ρ) (b.ren ρ) (p.ren ρ)
  | _, fstBeta a b, ρ => fstBeta (a.ren ρ) (b.ren ρ)
  | _, sndBeta a b, ρ => sndBeta (a.ren ρ) (b.ren ρ)
  | _, pairEta s, ρ => pairEta (s.ren ρ)
  | _, jBeta C a d, ρ => jBeta (C.ren (liftRen (liftRen ρ))) (a.ren ρ) (d.ren ρ)

/-- Weaken by one variable. -/
abbrev wk (t : Exp S k) : Exp S k := t.ren Nat.succ

end Exp

/-- Extend a substitution under a binder. -/
def lift (σ : Nat → Tm S) : Nat → Tm S := cons (.var 0) fun i => (σ i).wk

@[simp] theorem lift_zero (σ : Nat → Tm S) : lift σ 0 = .var 0 := rfl

@[simp] theorem lift_succ (σ : Nat → Tm S) (i : Nat) : lift σ (i + 1) = (σ i).wk := rfl

/-- Substitute `a` for the most recent variable. -/
abbrev inst (a : Tm S) : Nat → Tm S := cons a .var

/-- Substitute `b` and `p` for the two most recent variables, an end and a path to
it. -/
abbrev inst₂ (b p : Tm S) : Nat → Tm S := cons p (cons b .var)

namespace Exp

/-- Apply a substitution. -/
def subst : {k : Kind} → Exp S k → (Nat → Tm S) → Exp S k
  | _, base, _ => base
  | _, fam F a, σ => fam F (a.subst σ)
  | _, sig A B, σ => sig (A.subst σ) (B.subst (lift σ))
  | _, id A a b, σ => id (A.subst σ) (a.subst σ) (b.subst σ)
  | _, var i, σ => σ i
  | _, vertex v, _ => vertex v
  | _, point x, _ => point x
  | _, edge e, _ => edge e
  | _, rel p q, _ => rel p q
  | _, over e x y, _ => over e x y
  | _, refl a, σ => refl (a.subst σ)
  | _, pair a b, σ => pair (a.subst σ) (b.subst σ)
  | _, fst s, σ => fst (s.subst σ)
  | _, snd s, σ => snd (s.subst σ)
  | _, J C a d b p, σ =>
      J (C.subst (lift (lift σ))) (a.subst σ) (d.subst σ) (b.subst σ) (p.subst σ)
  | _, fstBeta a b, σ => fstBeta (a.subst σ) (b.subst σ)
  | _, sndBeta a b, σ => sndBeta (a.subst σ) (b.subst σ)
  | _, pairEta s, σ => pairEta (s.subst σ)
  | _, jBeta C a d, σ => jBeta (C.subst (lift (lift σ))) (a.subst σ) (d.subst σ)

/-! ### Substitution lemmas -/

theorem lift_var_comp (ρ : Nat → Nat) :
    lift (S := S) (fun i => .var (ρ i)) = fun i => .var (liftRen ρ i) := by
  funext i; cases i <;> rfl

/-- Renaming is substitution of variables. -/
theorem ren_eq_subst (t : Exp S k) : ∀ ρ : Nat → Nat, t.ren ρ = t.subst fun i => .var (ρ i) := by
  induction t <;> intro ρ <;> simp_all only [ren, subst, lift_var_comp]

theorem lift_ren (ρ : Nat → Nat) (σ : Nat → Tm S) :
    (fun i => lift σ (liftRen ρ i)) = lift fun i => σ (ρ i) := by
  funext i; cases i <;> rfl

theorem subst_ren (t : Exp S k) : ∀ (ρ : Nat → Nat) (σ : Nat → Tm S),
    (t.ren ρ).subst σ = t.subst fun i => σ (ρ i) := by
  induction t <;> intro ρ σ <;> simp_all only [ren, subst, lift_ren]

theorem ren_ren (t : Exp S k) (ρ ρ' : Nat → Nat) :
    (t.ren ρ).ren ρ' = t.ren fun i => ρ' (ρ i) := by
  rw [ren_eq_subst (t.ren ρ), subst_ren, ren_eq_subst]

theorem ren_lift (σ : Nat → Tm S) (ρ : Nat → Nat) :
    (fun i => (lift σ i).ren (liftRen ρ)) = lift fun i => (σ i).ren ρ := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [lift_succ, wk, ren_ren]; rfl

theorem ren_subst (t : Exp S k) : ∀ (σ : Nat → Tm S) (ρ : Nat → Nat),
    (t.subst σ).ren ρ = t.subst fun i => (σ i).ren ρ := by
  induction t <;> intro σ ρ <;> simp_all only [ren, subst, ren_lift]

theorem lift_subst (σ τ : Nat → Tm S) :
    (fun i => (lift σ i).subst (lift τ)) = lift fun i => (σ i).subst τ := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [lift_succ, wk, subst_ren, ren_subst]

theorem subst_subst (t : Exp S k) : ∀ σ τ : Nat → Tm S,
    (t.subst σ).subst τ = t.subst fun i => (σ i).subst τ := by
  induction t <;> intro σ τ <;> simp_all only [subst, lift_subst]

theorem subst_var (t : Exp S k) : t.subst .var = t := by
  have h : lift (S := S) .var = .var := by funext i; cases i <;> rfl
  induction t <;> simp_all only [subst]

theorem subst_congr {σ τ : Nat → Tm S} (t : Exp S k) (h : ∀ i, σ i = τ i) :
    t.subst σ = t.subst τ := by
  rw [funext h]

/-- Substituting for a variable that does not occur changes nothing. -/
@[simp] theorem wk_inst (t : Exp S k) (a : Tm S) : t.wk.subst (inst a) = t :=
  (subst_ren t _ _).trans t.subst_var

@[simp] theorem wk_wk_inst₂ (t : Exp S k) (b p : Tm S) : t.wk.wk.subst (inst₂ b p) = t := by
  rw [wk, subst_ren, wk, subst_ren]; exact t.subst_var

/-- The motive of a transport does not use the path. -/
theorem wk_inst₂ (t : Exp S k) (b p : Tm S) : t.wk.subst (inst₂ b p) = t.subst (inst b) :=
  subst_ren t _ _

end Exp

/-- Prove an equation between substitution instances of the same expression, by
composing the substitutions and comparing them variable by variable. -/
macro "subst_tac" : tactic => `(tactic| (
  simp only [Exp.wk, Exp.ren_eq_subst, Exp.subst_subst, Exp.subst, cons_zero, cons_succ, lift]
  try rfl
  all_goals
    try refine Exp.subst_congr _ ?_
    rintro (_ | _ | i) <;>
    simp [Exp.wk, Exp.ren_eq_subst, Exp.subst_subst, Exp.subst, cons, Exp.subst_var]))

/-! ## Path operations defined by path induction -/

namespace Tm

/-- Transport `x : B[a]` along a path `p` from `a` to `b`.  This is path induction
with a motive that does not use the path. -/
def transport (B : Ty S) (a b p x : Tm S) : Tm S := .J B.wk a x b p

/-- The inverse of a path `p` from `a` to `b` in `A`. -/
def symm (A : Ty S) (a b p : Tm S) : Tm S := .J (.id A.wk.wk (.var 1) a.wk.wk) a (.refl a) b p

/-- The composite of a path `p` from `a` to `b` and a path `q` from `b` to `c`. -/
def trans (A : Ty S) (a b c p q : Tm S) : Tm S := .J (.id A.wk.wk a.wk.wk (.var 1)) b p c q

end Tm

/-- The term of a base path. -/
def quote (S : Families.{u} G) : {v w : G.Vertex} → BasePath G v w → Tm S
  | _, _, .edge e => .edge e
  | _, _, .refl v => .refl (.vertex v)
  | _, _, .symm (v := v) (w := w) p => Tm.symm .base (.vertex v) (.vertex w) (quote S p)
  | _, _, .trans (v := v) (w := w) (x := x) p q =>
      Tm.trans .base (.vertex v) (.vertex w) (.vertex x) (quote S p) (quote S q)

theorem quote_subst {v w : G.Vertex} (p : BasePath G v w) (σ : Nat → Tm S) :
    (quote S p).subst σ = quote S p := by
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => simp only [quote, Tm.symm, Exp.subst, Exp.ren, ih]; rfl
  | trans p q ih ih' => simp only [quote, Tm.trans, Exp.subst, Exp.ren, ih, ih']; rfl

@[simp] theorem quote_ren {v w : G.Vertex} (p : BasePath G v w) (ρ : Nat → Nat) :
    (quote S p).ren ρ = quote S p := by
  rw [Exp.ren_eq_subst, quote_subst]

end ComputationalPaths.DependentPath
