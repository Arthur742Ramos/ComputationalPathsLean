/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Syntax

/-!
# The rules of propositional type theory as they are printed: syntax

M. Spadetto (*Relating homotopy equivalences to conservativity in dependent type theories with
computation axioms*, LMCS 21(3:32), 2025, arXiv 2303.05623) lists the rules of a dependent type
theory in which every computation rule is a path: identity types in Figure 3, functions in
Figure 5, and pairs in two forms, with an elimination rule in Figure 7 and with projections in
Figure 9.  The files in this folder take these rules as they are printed.  They do not use the
terms of the calculus in `DependentPath/Syntax.lean`, which differ in several places:

* path induction `J` has two free ends, and the case of the trivial path is a term in one variable;
* the second projection of a pair is compared with a component that is transported *back* along the
  first step;
* the eta step for pairs and the expansion path for extensionality go the other way;
* the value rule of extensionality is one path between two families, not a path for each argument.

`Exp G k` has the types (`k = .ty`) and terms (`k = .tm`) with de Bruijn variables.  The atomic
types and terms, which the theory leaves open, are given by a graph `G`: one atomic type `base`, a
term of it for each vertex, and a path between two such terms for each edge.  A graph with one
vertex and no edge gives one atomic type with one atomic term.

The terms carry the types that the rules need and that the figures leave out.

* `Exp.ren`, `Exp.subst` and their laws.
* `Tm.symm`, `Tm.push`, `Tm.trans`, `Tm.pull`, `Tm.ap`, `Tm.valueAt`: the operations on paths, by
  path induction with two free ends.  An operation with an argument over one end needs functions.
* `quote p`: the term of a base path.
-/

namespace ComputationalPaths.DependentPath.Printed

open TypedPath

universe u

variable {G : Graph.{u}}

/-- Types and terms of the printed rules. -/
inductive Exp (G : Graph.{u}) : Kind → Type u where
  /-- The atomic type. -/
  | base : Exp G .ty
  /-- Dependent pairs.  `B` has one more variable. -/
  | sig (A B : Exp G .ty) : Exp G .ty
  /-- Paths from `a` to `b` in `A`. -/
  | id (A : Exp G .ty) (a b : Exp G .tm) : Exp G .ty
  /-- Dependent functions.  `B` has one more variable. -/
  | pi (A B : Exp G .ty) : Exp G .ty
  | var (i : Nat) : Exp G .tm
  | vertex (v : G.Vertex) : Exp G .tm
  | edge {v w : G.Vertex} (e : G.Edge v w) : Exp G .tm
  /-- The trivial path, `r(a)`. -/
  | refl (a : Exp G .tm) : Exp G .tm
  /-- Path induction for the path `p` from `a` to `b`.  The motive `C` has three more variables, two
  ends `x`, `x'` and a path between them.  The case `q` has one more variable `x`. -/
  | J (C : Exp G .ty) (q a b p : Exp G .tm) : Exp G .tm
  /-- Path induction at the trivial path of `a` computes to `q` at `a`. -/
  | jBeta (C : Exp G .ty) (q a : Exp G .tm) : Exp G .tm
  /-- The function that sends `x : A` to `b : B[x]`. -/
  | lam (A B : Exp G .ty) (b : Exp G .tm) : Exp G .tm
  /-- The value `ev(f, a)`. -/
  | app (f a : Exp G .tm) : Exp G .tm
  /-- The value at `a` of the function that sends `x` to `b` computes to `b[a]`. -/
  | lamBeta (b a : Exp G .tm) : Exp G .tm
  /-- Extensionality: a path from `f` to `g` for a family `h` of paths between their values. -/
  | funext (A B : Exp G .ty) (f g h : Exp G .tm) : Exp G .tm
  /-- The family of the values of `funext h` computes to `h`. -/
  | funextBeta (A B : Exp G .ty) (f g h : Exp G .tm) : Exp G .tm
  /-- A path `p` between functions expands to extensionality for the values of `p`. -/
  | funextEta (A B : Exp G .ty) (f g p : Exp G .tm) : Exp G .tm
  /-- The pair of `a` and `b : B[a]`. -/
  | pair (B : Exp G .ty) (a b : Exp G .tm) : Exp G .tm
  /-- Elimination of the pair `s`.  The motive `C` has one more variable, a pair, and the case `c`
  has two more variables, its components. -/
  | split (A B C : Exp G .ty) (c s : Exp G .tm) : Exp G .tm
  /-- Elimination of the pair of `a` and `b` computes to `c` at `a` and `b`. -/
  | splitBeta (A B C : Exp G .ty) (c a b : Exp G .tm) : Exp G .tm
  | fst (s : Exp G .tm) : Exp G .tm
  | snd (s : Exp G .tm) : Exp G .tm
  /-- The first projection of the pair of `a` and `b` computes to `a`. -/
  | fstBeta (B : Exp G .ty) (a b : Exp G .tm) : Exp G .tm
  /-- The second projection of the pair of `a` and `b` computes to `b`, transported back along the
  step `fstBeta`. -/
  | sndBeta (B : Exp G .ty) (a b : Exp G .tm) : Exp G .tm
  /-- A pair `s` expands to the pair of its projections. -/
  | pairEta (A B : Exp G .ty) (s : Exp G .tm) : Exp G .tm

/-- Types. -/
abbrev Ty (G : Graph.{u}) := Exp G .ty

/-- Terms. -/
abbrev Tm (G : Graph.{u}) := Exp G .tm

variable {k : Kind}

namespace Exp

/-- Rename the variables. -/
def ren : {k : Kind} → Exp G k → (Nat → Nat) → Exp G k
  | _, base, _ => base
  | _, sig A B, ρ => sig (A.ren ρ) (B.ren (liftRen ρ))
  | _, id A a b, ρ => id (A.ren ρ) (a.ren ρ) (b.ren ρ)
  | _, pi A B, ρ => pi (A.ren ρ) (B.ren (liftRen ρ))
  | _, var i, ρ => var (ρ i)
  | _, vertex v, _ => vertex v
  | _, edge e, _ => edge e
  | _, refl a, ρ => refl (a.ren ρ)
  | _, J C q a b p, ρ => J (C.ren (liftRen (liftRen (liftRen ρ)))) (q.ren (liftRen ρ))
      (a.ren ρ) (b.ren ρ) (p.ren ρ)
  | _, jBeta C q a, ρ => jBeta (C.ren (liftRen (liftRen (liftRen ρ)))) (q.ren (liftRen ρ)) (a.ren ρ)
  | _, lam A B b, ρ => lam (A.ren ρ) (B.ren (liftRen ρ)) (b.ren (liftRen ρ))
  | _, app f a, ρ => app (f.ren ρ) (a.ren ρ)
  | _, lamBeta b a, ρ => lamBeta (b.ren (liftRen ρ)) (a.ren ρ)
  | _, funext A B f g h, ρ =>
      funext (A.ren ρ) (B.ren (liftRen ρ)) (f.ren ρ) (g.ren ρ) (h.ren ρ)
  | _, funextBeta A B f g h, ρ =>
      funextBeta (A.ren ρ) (B.ren (liftRen ρ)) (f.ren ρ) (g.ren ρ) (h.ren ρ)
  | _, funextEta A B f g p, ρ =>
      funextEta (A.ren ρ) (B.ren (liftRen ρ)) (f.ren ρ) (g.ren ρ) (p.ren ρ)
  | _, pair B a b, ρ => pair (B.ren (liftRen ρ)) (a.ren ρ) (b.ren ρ)
  | _, split A B C c s, ρ => split (A.ren ρ) (B.ren (liftRen ρ)) (C.ren (liftRen ρ))
      (c.ren (liftRen (liftRen ρ))) (s.ren ρ)
  | _, splitBeta A B C c a b, ρ => splitBeta (A.ren ρ) (B.ren (liftRen ρ)) (C.ren (liftRen ρ))
      (c.ren (liftRen (liftRen ρ))) (a.ren ρ) (b.ren ρ)
  | _, fst s, ρ => fst (s.ren ρ)
  | _, snd s, ρ => snd (s.ren ρ)
  | _, fstBeta B a b, ρ => fstBeta (B.ren (liftRen ρ)) (a.ren ρ) (b.ren ρ)
  | _, sndBeta B a b, ρ => sndBeta (B.ren (liftRen ρ)) (a.ren ρ) (b.ren ρ)
  | _, pairEta A B s, ρ => pairEta (A.ren ρ) (B.ren (liftRen ρ)) (s.ren ρ)

/-- Weaken by one variable. -/
abbrev wk (t : Exp G k) : Exp G k := t.ren Nat.succ

/-- Weaken by one variable, under the newest variable. -/
abbrev wkUnder (t : Exp G k) : Exp G k := t.ren (liftRen Nat.succ)

end Exp

/-- Extend a substitution under a binder. -/
def lift (σ : Nat → Tm G) : Nat → Tm G := cons (.var 0) fun i => (σ i).wk

@[simp] theorem lift_zero (σ : Nat → Tm G) : lift σ 0 = .var 0 := rfl

@[simp] theorem lift_succ (σ : Nat → Tm G) (i : Nat) : lift σ (i + 1) = (σ i).wk := rfl

/-- Substitute `a` for the newest variable. -/
abbrev inst (a : Tm G) : Nat → Tm G := cons a .var

/-- Substitute the components of a pair for the two newest variables. -/
abbrev inst₂ (a b : Tm G) : Nat → Tm G := cons b (cons a .var)

/-- Substitute two ends and a path between them for the three newest variables. -/
abbrev inst₃ (a b p : Tm G) : Nat → Tm G := cons p (cons b (cons a .var))

namespace Exp

/-- Apply a substitution. -/
def subst : {k : Kind} → Exp G k → (Nat → Tm G) → Exp G k
  | _, base, _ => base
  | _, sig A B, σ => sig (A.subst σ) (B.subst (lift σ))
  | _, id A a b, σ => id (A.subst σ) (a.subst σ) (b.subst σ)
  | _, pi A B, σ => pi (A.subst σ) (B.subst (lift σ))
  | _, var i, σ => σ i
  | _, vertex v, _ => vertex v
  | _, edge e, _ => edge e
  | _, refl a, σ => refl (a.subst σ)
  | _, J C q a b p, σ => J (C.subst (lift (lift (lift σ)))) (q.subst (lift σ))
      (a.subst σ) (b.subst σ) (p.subst σ)
  | _, jBeta C q a, σ => jBeta (C.subst (lift (lift (lift σ)))) (q.subst (lift σ)) (a.subst σ)
  | _, lam A B b, σ => lam (A.subst σ) (B.subst (lift σ)) (b.subst (lift σ))
  | _, app f a, σ => app (f.subst σ) (a.subst σ)
  | _, lamBeta b a, σ => lamBeta (b.subst (lift σ)) (a.subst σ)
  | _, funext A B f g h, σ =>
      funext (A.subst σ) (B.subst (lift σ)) (f.subst σ) (g.subst σ) (h.subst σ)
  | _, funextBeta A B f g h, σ =>
      funextBeta (A.subst σ) (B.subst (lift σ)) (f.subst σ) (g.subst σ) (h.subst σ)
  | _, funextEta A B f g p, σ =>
      funextEta (A.subst σ) (B.subst (lift σ)) (f.subst σ) (g.subst σ) (p.subst σ)
  | _, pair B a b, σ => pair (B.subst (lift σ)) (a.subst σ) (b.subst σ)
  | _, split A B C c s, σ => split (A.subst σ) (B.subst (lift σ)) (C.subst (lift σ))
      (c.subst (lift (lift σ))) (s.subst σ)
  | _, splitBeta A B C c a b, σ => splitBeta (A.subst σ) (B.subst (lift σ)) (C.subst (lift σ))
      (c.subst (lift (lift σ))) (a.subst σ) (b.subst σ)
  | _, fst s, σ => fst (s.subst σ)
  | _, snd s, σ => snd (s.subst σ)
  | _, fstBeta B a b, σ => fstBeta (B.subst (lift σ)) (a.subst σ) (b.subst σ)
  | _, sndBeta B a b, σ => sndBeta (B.subst (lift σ)) (a.subst σ) (b.subst σ)
  | _, pairEta A B s, σ => pairEta (A.subst σ) (B.subst (lift σ)) (s.subst σ)

/-! ### Substitution lemmas -/

theorem lift_var_comp (ρ : Nat → Nat) :
    lift (G := G) (fun i => .var (ρ i)) = fun i => .var (liftRen ρ i) := by
  funext i; cases i <;> rfl

/-- Renaming is substitution of variables. -/
theorem ren_eq_subst (t : Exp G k) : ∀ ρ : Nat → Nat, t.ren ρ = t.subst fun i => .var (ρ i) := by
  induction t <;> intro ρ <;> simp_all only [ren, subst, lift_var_comp]

theorem lift_ren (ρ : Nat → Nat) (σ : Nat → Tm G) :
    (fun i => lift σ (liftRen ρ i)) = lift fun i => σ (ρ i) := by
  funext i; cases i <;> rfl

theorem subst_ren (t : Exp G k) : ∀ (ρ : Nat → Nat) (σ : Nat → Tm G),
    (t.ren ρ).subst σ = t.subst fun i => σ (ρ i) := by
  induction t <;> intro ρ σ <;> simp_all only [ren, subst, lift_ren]

theorem ren_ren (t : Exp G k) (ρ ρ' : Nat → Nat) :
    (t.ren ρ).ren ρ' = t.ren fun i => ρ' (ρ i) := by
  rw [ren_eq_subst (t.ren ρ), subst_ren, ren_eq_subst]

theorem ren_lift (σ : Nat → Tm G) (ρ : Nat → Nat) :
    (fun i => (lift σ i).ren (liftRen ρ)) = lift fun i => (σ i).ren ρ := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [lift_succ, wk, ren_ren]; rfl

theorem ren_subst (t : Exp G k) : ∀ (σ : Nat → Tm G) (ρ : Nat → Nat),
    (t.subst σ).ren ρ = t.subst fun i => (σ i).ren ρ := by
  induction t <;> intro σ ρ <;> simp_all only [ren, subst, ren_lift]

theorem lift_subst (σ τ : Nat → Tm G) :
    (fun i => (lift σ i).subst (lift τ)) = lift fun i => (σ i).subst τ := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [lift_succ, wk, subst_ren, ren_subst]

theorem subst_subst (t : Exp G k) : ∀ σ τ : Nat → Tm G,
    (t.subst σ).subst τ = t.subst fun i => (σ i).subst τ := by
  induction t <;> intro σ τ <;> simp_all only [subst, lift_subst]

theorem subst_var (t : Exp G k) : t.subst .var = t := by
  have h : lift (G := G) .var = .var := by funext i; cases i <;> rfl
  induction t <;> simp_all only [subst]

theorem subst_congr {σ τ : Nat → Tm G} (t : Exp G k) (h : ∀ i, σ i = τ i) :
    t.subst σ = t.subst τ := by
  rw [_root_.funext h]

/-- Substituting for a variable that does not occur changes nothing. -/
@[simp] theorem wk_inst (t : Exp G k) (a : Tm G) : t.wk.subst (inst a) = t :=
  (subst_ren t _ _).trans t.subst_var

end Exp

/-! ## Operations on paths -/

namespace Tm

/-- The inverse of a path `p` from `a` to `b` in `A`. -/
def symm (A : Ty G) (a b p : Tm G) : Tm G :=
  .J (.id A.wk.wk.wk (.var 1) (.var 2)) (.refl (.var 0)) a b p

/-- Transport along `p` from `a` to `b`, as a function from `B[a]` to `B[b]`. -/
def pushFn (B : Ty G) (a b p : Tm G) : Tm G :=
  .J (.pi B.wk.wk B.wkUnder.wk.wk) (.lam B B.wk (.var 0)) a b p

/-- Transport `x : B[a]` along a path `p` from `a` to `b`. -/
def push (B : Ty G) (a b p x : Tm G) : Tm G := .app (pushFn B a b p) x

/-- Transport back along `p` from `a` to `b`, as a function from `B[b]` to `B[a]`. -/
def pullFn (B : Ty G) (a b p : Tm G) : Tm G :=
  .J (.pi B.wkUnder.wk B.wk.wk.wk) (.lam B B.wk (.var 0)) a b p

/-- Transport `y : B[b]` back along a path `p` from `a` to `b`: the term `p^* y`. -/
def pull (B : Ty G) (a b p y : Tm G) : Tm G := .app (pullFn B a b p) y

/-- The composite of a path `p` from `a` to `b` and a path `q` from `b` to `c`: transport of `p`
along `q`. -/
def trans (A : Ty G) (a b c p q : Tm G) : Tm G := push (.id A.wk a.wk (.var 0)) b c q p

/-- The path from `u[a]` to `u[b]` for a term `u : X` with one more variable. -/
def ap (X : Ty G) (u a b p : Tm G) : Tm G :=
  .J (.id X.wk.wk.wk u.wk.wk u.wkUnder.wk) (.refl u) a b p

/-- The value at `a` of a path `p` from `f` to `g`: the term `ev(p, a)`. -/
def valueAt (B : Ty G) (f g p a : Tm G) : Tm G :=
  ap (B.subst (inst a)) (.app (.var 0) a.wk) f g p

/-- The family of the values of a path from `f` to `g`: the term `λx.ev(p, x)`. -/
def values (A B : Ty G) (f g p : Tm G) : Tm G :=
  .lam A (.id B (.app f.wk (.var 0)) (.app g.wk (.var 0)))
    (valueAt B.wkUnder f.wk g.wk p.wk (.var 0))

end Tm

/-- The type of the families of paths from `f x` to `g x`. -/
abbrev Ty.pointwise (A B : Ty G) (f g : Tm G) : Ty G :=
  .pi A (.id B (.app f.wk (.var 0)) (.app g.wk (.var 0)))

/-- The term of a base path. -/
def quote (G : Graph.{u}) : {v w : G.Vertex} → BasePath G v w → Tm G
  | _, _, .edge e => .edge e
  | _, _, .refl v => .refl (.vertex v)
  | _, _, .symm (v := v) (w := w) p => Tm.symm .base (.vertex v) (.vertex w) (quote G p)
  | _, _, .trans (v := v) (w := w) (x := x) p q =>
      Tm.trans .base (.vertex v) (.vertex w) (.vertex x) (quote G p) (quote G q)

end ComputationalPaths.DependentPath.Printed
