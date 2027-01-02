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
is a term of identity type: `fstBeta B a b` is a path from `fst (pair a b)` to `a`,
and `jBeta` is a path from path induction at reflexivity to the given term.  So a
type never changes silently.  `snd (pair a b)` lives over `fst (pair a b)` and
not over `a`, and it has to be transported along `fstBeta B a b` before it can be
compared with `b`.

The typing rules are in `Typing.lean`.  The families say whether the calculus has the
triangle rule for pairs (`Families.Triangle`), dependent functions
(`Families.Functions`), a universe (`Families.Universe`) and natural numbers
(`Families.Numbers`).

## The universe

The points `a` of the type `univ` have elements `el a`.  A type `A` has a point `code A` if
its form passes the test `Exp.HasCode`: families, numbers, the elements of a point, identity types,
and pairs and functions of such types.  The groupoid model reads all of these as sets, and
`univ` as the groupoid of sets and bijections.  The base type has no code, because it may
have loops, and `univ` has none itself.

The elements of `code A` are not the points of `A`, but `pack` and `unpack` go from one to
the other, and the two round trips are terms of identity type like every other computation.
In a calculus with functions the universe is univalent: `ua` turns a function with an inverse
into a path, and `uaBeta` says that transport along this path applies the function.  These paths
are all the paths of `univ`, and a path is determined by its transport (`univ_connected_iff`).
-/

-- Lean 4.37's sparse matcher depends on choice through core bitwise arithmetic.
-- Use ordinary constructor splitting to retain constructive axiom dependencies.
set_option backward.match.sparseCases false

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
  /-- Whether the calculus has the triangle rule for pairs, `Derivable.triangle`.
  Without it the calculus has closed loops that are not base paths
  (`etaLoop_not_connected`), and with it there are none in a calculus without dependent
  functions and without a universe (`exists_connected_quote`).  With dependent functions
  see `ExtBeta`. -/
  Triangle : Prop := False
  /-- Whether the triangle rule has a path of its own for every term that depends on the
  components of a pair (`Families.Observes`).  By default it has one only for the pair of the
  components.  That already connects the two computations of every other term
  (`Connected.triangle`).  With this field each term has its own path between them, and some of
  these paths come from no relation (`infinite_twoPath`). -/
  TriangleAll : Prop := False
  /-- Whether the calculus has dependent functions, with extensionality.  They add
  closed loops too (`extLoop_not_connected`). -/
  Functions : Prop := False
  /-- Whether the values of extensionality paths compute, `Derivable.fnExtBeta`.  Without this
  rule dependent functions add closed loops (`extLoop_not_connected`), and with it they add
  none (`Families.Coherent.exists_connected_quote`). -/
  ExtBeta : Prop := False
  /-- Whether the calculus has a universe for types without loops at their points.  If it has
  functions too, the universe is univalent. -/
  Universe : Prop := False
  /-- Whether the two steps that connect `unpack (pack (unpack x))` with `unpack x` agree,
  `Derivable.codeTriangle`.  Without this rule a calculus with a universe has new paths between
  paths. -/
  CodeTriangle : Prop := False
  /-- Whether any two paths between the same points of a type with a code are connected,
  `Derivable.isSet`.  The types with a code (`Exp.HasCode`) are families, identity types over the
  base, and what pairs and functions make of them.  Without this rule they can have loops
  (`rel_not_connected_refl`, `liftLoop_not_refl`). -/
  Sets : Prop := False
  /-- Whether the calculus has a type of natural numbers with its recursion.  The two computation
  rules of recursion are paths (`Derivable.zeroBeta`, `Derivable.succBeta`), like all others. -/
  Numbers : Prop := False
  /-- Whether extensionality of the trivial family of paths is the trivial path,
  `Derivable.fnExtRefl`.  This simple value rule can take the place of `ExtBeta`: with it too,
  dependent functions add no closed loops (`Families.Coherent.exists_connected_quote`) and no paths
  between paths (`cells_generate_iff_one_value_rule`).  A calculus with both rules has more paths
  between paths, unless they satisfy the law `ExtReflTriangle`. -/
  ExtRefl : Prop := False
  /-- Whether every path between functions has a path to it from the one that extensionality makes
  from its values, `Derivable.fnExtEta`.  The rule applies only together with `ExtBeta`. -/
  ExtEta : Prop := False
  /-- Whether the value of the path `Derivable.fnExtEta` is the one that the value rule gives,
  `Derivable.fnExtTriangle`.  Without this rule a calculus with `ExtEta` has new paths between
  paths. -/
  ExtTriangle : Prop := False
  /-- Whether the two value rules give the same path for the trivial family,
  `Derivable.fnExtReflTriangle`.  Without this rule a calculus with both of them has new paths
  between paths. -/
  ExtReflTriangle : Prop := False
  /-- Whether the calculus has an elimination rule for pairs, `Derivable.split`, with one
  computation step, `Derivable.splitBeta`.  The projections stay. -/
  Split : Prop := False

/-- The calculus has no dependent functions, no universe, no numbers, no rule that types with
a code are sets, and no elimination rule for pairs. -/
structure Families.Basic {G : Graph.{u}} (S : Families.{u} G) : Prop where
  /-- There are no dependent functions. -/
  noFunctions : ¬ S.Functions
  /-- There is no universe. -/
  noUniverse : ¬ S.Universe
  /-- There is no rule that types with a code are sets. -/
  noSets : ¬ S.Sets
  /-- There are no natural numbers. -/
  noNumbers : ¬ S.Numbers
  /-- There is no elimination rule for pairs. -/
  noSplit : ¬ S.Split

/-- The calculus has the triangle rule for pairs, no dependent functions and no universe.
This is the fragment where `NoNewLoops.lean` proves that every closed path between
vertices is a base path. -/
structure Families.PairsOnly {G : Graph.{u}} (S : Families.{u} G) : Prop extends S.Basic where
  /-- The triangle rule for pairs is on. -/
  triangle : S.Triangle

/-- The calculus has the triangle rule for pairs and, if it has dependent functions, one of the two
value rules for extensionality.  It may have a universe and numbers.  These are exactly the
calculi where every closed path between vertices is a base path (`coherent_iff`). -/
structure Families.Coherent {G : Graph.{u}} (S : Families.{u} G) : Prop where
  /-- The triangle rule for pairs is on. -/
  triangle : S.Triangle
  /-- If there are functions, one of the two value rules for extensionality is on: the rule for all
  families of paths, or the simple rule for the trivial family. -/
  extBeta : S.Functions → S.ExtBeta ∨ S.ExtRefl

theorem Families.PairsOnly.coherent {G : Graph.{u}} {S : Families.{u} G} (h : S.PairsOnly) :
    S.Coherent := ⟨h.triangle, fun hF => absurd hF h.noFunctions⟩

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
  /-- Dependent functions.  `B` has one more variable. -/
  | pi (A B : Exp S .ty) : Exp S .ty
  /-- The universe. -/
  | univ : Exp S .ty
  /-- The elements of a point of the universe. -/
  | el (a : Exp S .tm) : Exp S .ty
  /-- The natural numbers. -/
  | nat : Exp S .ty
  | var (i : Nat) : Exp S .tm
  | vertex (v : G.Vertex) : Exp S .tm
  | point {F : S.Sym} {v : G.Vertex} (x : S.Pt F v) : Exp S .tm
  | edge {v w : G.Vertex} (e : G.Edge v w) : Exp S .tm
  /-- The path between two base paths that a relation provides. -/
  | rel {v w : G.Vertex} (p q : BasePath G v w) : Exp S .tm
  /-- The dependent path that an edge provides between two points of a family. -/
  | over {F : S.Sym} {v w : G.Vertex} (e : G.Edge v w) (x : S.Pt F v) (y : S.Pt F w) : Exp S .tm
  | refl (a : Exp S .tm) : Exp S .tm
  /-- The pair of `a` and `b : B[a]`.  It carries `B`, which has one more
  variable. -/
  | pair (B : Exp S .ty) (a b : Exp S .tm) : Exp S .tm
  | fst (s : Exp S .tm) : Exp S .tm
  | snd (s : Exp S .tm) : Exp S .tm
  /-- Path induction from `a`: the motive `C` has two more variables, an end `y`
  and a path `q` from `a` to `y`.  `d` is the case of `refl a`, and the result is
  for the end `b` and the path `p`. -/
  | J (C : Exp S .ty) (a d b p : Exp S .tm) : Exp S .tm
  /-- `fst (pair a b)` computes to `a`.  This step and the next one carry `B`, like the
  pair. -/
  | fstBeta (B : Exp S .ty) (a b : Exp S .tm) : Exp S .tm
  /-- `snd (pair a b)`, transported along `fstBeta B a b`, computes to `b`. -/
  | sndBeta (B : Exp S .ty) (a b : Exp S .tm) : Exp S .tm
  /-- The pair of the projections of `s` computes to `s`.  This step and `triangle` carry the
  type `.sig A B` of `s`. -/
  | pairEta (A B : Exp S .ty) (s : Exp S .tm) : Exp S .tm
  /-- Path induction at `refl a` computes to `d`. -/
  | jBeta (C : Exp S .ty) (a d : Exp S .tm) : Exp S .tm
  /-- The path that extensionality gives for the trivial paths from `f x` to `f x` computes to
  `refl f`.  `A` and `B` are the types of the arguments and of the values. -/
  | fnExtRefl (A B : Exp S .ty) (f : Exp S .tm) : Exp S .tm
  /-- The two computations of a term `h` that depends on the two components of `s`
  agree: by the eta step of `s`, and by the two beta steps.  `h` has two more
  variables. -/
  | triangle (A X B : Exp S .ty) (h s : Exp S .tm) : Exp S .tm
  /-- The function that sends `x : A` to `b : B[x]`.  `B` and `b` have one more
  variable. -/
  | lam (A B : Exp S .ty) (b : Exp S .tm) : Exp S .tm
  | app (f a : Exp S .tm) : Exp S .tm
  /-- The function that sends `x` to `b`, applied to `a`, computes to `b[a]`. -/
  | lamBeta (b a : Exp S .tm) : Exp S .tm
  /-- The path from `f` to `f'` that a path `h x` from `f x` to `f' x` for each `x`
  gives. -/
  | fnExt (A B : Exp S .ty) (f f' h : Exp S .tm) : Exp S .tm
  /-- The value at `a` of the path that extensionality gives computes to `h a`. -/
  | fnExtBeta (A B : Exp S .ty) (f f' h a : Exp S .tm) : Exp S .tm
  /-- The path that extensionality gives for the values of a path `p` from `f` to `f'` computes
  to `p`. -/
  | fnExtEta (A B : Exp S .ty) (f f' p : Exp S .tm) : Exp S .tm
  /-- The value at `a` of the step `fnExtEta` is the step `fnExtBeta` for the values of `p`,
  followed by the computation of these values. -/
  | fnExtTriangle (A B : Exp S .ty) (f f' p a : Exp S .tm) : Exp S .tm
  /-- For the trivial paths from `f x` to `f x`, the step `fnExtBeta` at `a` is the path that the
  step `fnExtRefl` gives. -/
  | fnExtReflTriangle (A B : Exp S .ty) (f a : Exp S .tm) : Exp S .tm
  /-- The point of the universe for the type `A`. -/
  | code (A : Exp S .ty) : Exp S .tm
  /-- The element of `code A` for a point of `A`. -/
  | pack (A : Exp S .ty) (a : Exp S .tm) : Exp S .tm
  /-- The point of `A` for an element of `code A`. -/
  | unpack (A : Exp S .ty) (x : Exp S .tm) : Exp S .tm
  /-- `unpack A (pack A a)` computes to `a`. -/
  | unpackPack (A : Exp S .ty) (a : Exp S .tm) : Exp S .tm
  /-- `pack A (unpack A x)` computes to `x`. -/
  | packUnpack (A : Exp S .ty) (x : Exp S .tm) : Exp S .tm
  /-- The two computations of `unpack A (pack A (unpack A x))` to `unpack A x` agree: by the step
  `packUnpack` of `x`, and by the step `unpackPack` of `unpack A x`. -/
  | codeTriangle (A : Exp S .ty) (x : Exp S .tm) : Exp S .tm
  /-- The path from `a` to `b` in the universe that a function `f` with the inverse `g`
  gives.  `h` and `h'` are the paths from the two composites to the identities. -/
  | ua (a b f g h h' : Exp S .tm) : Exp S .tm
  /-- The transport of `x` along `ua a b f g h h'` computes to `f x`. -/
  | uaBeta (a b f g h h' x : Exp S .tm) : Exp S .tm
  /-- The path between two paths `p` and `q` with the same ends, in a type that is a set. -/
  | isSet (p q : Exp S .tm) : Exp S .tm
  /-- The number zero. -/
  | zero : Exp S .tm
  /-- The number after `n`. -/
  | succ (n : Exp S .tm) : Exp S .tm
  /-- Recursion on the number `n`.  The motive `C` has one more variable, a number.  `z` is the case
  of zero, and `s` the case of a successor.  `s` has two more variables, a number `k` and the
  result for `k`. -/
  | natRec (C : Exp S .ty) (z s n : Exp S .tm) : Exp S .tm
  /-- Recursion on zero computes to `z`. -/
  | zeroBeta (C : Exp S .ty) (z s : Exp S .tm) : Exp S .tm
  /-- Recursion on the successor of `n` computes to `s`, at `n` and the result for `n`. -/
  | succBeta (C : Exp S .ty) (z s n : Exp S .tm) : Exp S .tm
  /-- Elimination of the pair `s : .sig A B`.  The motive `C` has one more variable, a pair.  The
  case `c` has two more variables, the components `x : A` and `y : B[x]` of a pair. -/
  | split (A B C : Exp S .ty) (c s : Exp S .tm) : Exp S .tm
  /-- Elimination of `pair B a b` computes to `c`, at `a` and `b`. -/
  | splitBeta (A B C : Exp S .ty) (c a b : Exp S .tm) : Exp S .tm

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
  | _, pair B a b, ρ => pair (B.ren (liftRen ρ)) (a.ren ρ) (b.ren ρ)
  | _, fst s, ρ => fst (s.ren ρ)
  | _, snd s, ρ => snd (s.ren ρ)
  | _, J C a d b p, ρ =>
      J (C.ren (liftRen (liftRen ρ))) (a.ren ρ) (d.ren ρ) (b.ren ρ) (p.ren ρ)
  | _, fstBeta B a b, ρ => fstBeta (B.ren (liftRen ρ)) (a.ren ρ) (b.ren ρ)
  | _, sndBeta B a b, ρ => sndBeta (B.ren (liftRen ρ)) (a.ren ρ) (b.ren ρ)
  | _, pairEta A B s, ρ => pairEta (A.ren ρ) (B.ren (liftRen ρ)) (s.ren ρ)
  | _, jBeta C a d, ρ => jBeta (C.ren (liftRen (liftRen ρ))) (a.ren ρ) (d.ren ρ)
  | _, fnExtRefl A B f, ρ => fnExtRefl (A.ren ρ) (B.ren (liftRen ρ)) (f.ren ρ)
  | _, triangle A X B h s, ρ =>
      triangle (A.ren ρ) (X.ren ρ) (B.ren (liftRen ρ)) (h.ren (liftRen (liftRen ρ))) (s.ren ρ)
  | _, pi A B, ρ => pi (A.ren ρ) (B.ren (liftRen ρ))
  | _, lam A B b, ρ => lam (A.ren ρ) (B.ren (liftRen ρ)) (b.ren (liftRen ρ))
  | _, app f a, ρ => app (f.ren ρ) (a.ren ρ)
  | _, lamBeta b a, ρ => lamBeta (b.ren (liftRen ρ)) (a.ren ρ)
  | _, fnExt A B f f' h, ρ =>
      fnExt (A.ren ρ) (B.ren (liftRen ρ)) (f.ren ρ) (f'.ren ρ) (h.ren ρ)
  | _, fnExtBeta A B f f' h a, ρ =>
      fnExtBeta (A.ren ρ) (B.ren (liftRen ρ)) (f.ren ρ) (f'.ren ρ) (h.ren ρ) (a.ren ρ)
  | _, fnExtEta A B f f' p, ρ =>
      fnExtEta (A.ren ρ) (B.ren (liftRen ρ)) (f.ren ρ) (f'.ren ρ) (p.ren ρ)
  | _, fnExtTriangle A B f f' p a, ρ =>
      fnExtTriangle (A.ren ρ) (B.ren (liftRen ρ)) (f.ren ρ) (f'.ren ρ) (p.ren ρ) (a.ren ρ)
  | _, fnExtReflTriangle A B f a, ρ =>
      fnExtReflTriangle (A.ren ρ) (B.ren (liftRen ρ)) (f.ren ρ) (a.ren ρ)
  | _, univ, _ => univ
  | _, el a, ρ => el (a.ren ρ)
  | _, code A, ρ => code (A.ren ρ)
  | _, pack A a, ρ => pack (A.ren ρ) (a.ren ρ)
  | _, unpack A x, ρ => unpack (A.ren ρ) (x.ren ρ)
  | _, unpackPack A a, ρ => unpackPack (A.ren ρ) (a.ren ρ)
  | _, packUnpack A x, ρ => packUnpack (A.ren ρ) (x.ren ρ)
  | _, codeTriangle A x, ρ => codeTriangle (A.ren ρ) (x.ren ρ)
  | _, ua a b f g h h', ρ =>
      ua (a.ren ρ) (b.ren ρ) (f.ren ρ) (g.ren ρ) (h.ren ρ) (h'.ren ρ)
  | _, uaBeta a b f g h h' x, ρ =>
      uaBeta (a.ren ρ) (b.ren ρ) (f.ren ρ) (g.ren ρ) (h.ren ρ) (h'.ren ρ) (x.ren ρ)
  | _, isSet p q, ρ => isSet (p.ren ρ) (q.ren ρ)
  | _, nat, _ => nat
  | _, zero, _ => zero
  | _, succ n, ρ => succ (n.ren ρ)
  | _, natRec C z s n, ρ =>
      natRec (C.ren (liftRen ρ)) (z.ren ρ) (s.ren (liftRen (liftRen ρ))) (n.ren ρ)
  | _, zeroBeta C z s, ρ => zeroBeta (C.ren (liftRen ρ)) (z.ren ρ) (s.ren (liftRen (liftRen ρ)))
  | _, succBeta C z s n, ρ =>
      succBeta (C.ren (liftRen ρ)) (z.ren ρ) (s.ren (liftRen (liftRen ρ))) (n.ren ρ)
  | _, split A B C c s, ρ => split (A.ren ρ) (B.ren (liftRen ρ)) (C.ren (liftRen ρ))
      (c.ren (liftRen (liftRen ρ))) (s.ren ρ)
  | _, splitBeta A B C c a b, ρ => splitBeta (A.ren ρ) (B.ren (liftRen ρ)) (C.ren (liftRen ρ))
      (c.ren (liftRen (liftRen ρ))) (a.ren ρ) (b.ren ρ)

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
  | _, pair B a b, σ => pair (B.subst (lift σ)) (a.subst σ) (b.subst σ)
  | _, fst s, σ => fst (s.subst σ)
  | _, snd s, σ => snd (s.subst σ)
  | _, J C a d b p, σ =>
      J (C.subst (lift (lift σ))) (a.subst σ) (d.subst σ) (b.subst σ) (p.subst σ)
  | _, fstBeta B a b, σ => fstBeta (B.subst (lift σ)) (a.subst σ) (b.subst σ)
  | _, sndBeta B a b, σ => sndBeta (B.subst (lift σ)) (a.subst σ) (b.subst σ)
  | _, pairEta A B s, σ => pairEta (A.subst σ) (B.subst (lift σ)) (s.subst σ)
  | _, jBeta C a d, σ => jBeta (C.subst (lift (lift σ))) (a.subst σ) (d.subst σ)
  | _, fnExtRefl A B f, σ => fnExtRefl (A.subst σ) (B.subst (lift σ)) (f.subst σ)
  | _, triangle A X B h s, σ =>
      triangle (A.subst σ) (X.subst σ) (B.subst (lift σ)) (h.subst (lift (lift σ))) (s.subst σ)
  | _, pi A B, σ => pi (A.subst σ) (B.subst (lift σ))
  | _, lam A B b, σ => lam (A.subst σ) (B.subst (lift σ)) (b.subst (lift σ))
  | _, app f a, σ => app (f.subst σ) (a.subst σ)
  | _, lamBeta b a, σ => lamBeta (b.subst (lift σ)) (a.subst σ)
  | _, fnExt A B f f' h, σ =>
      fnExt (A.subst σ) (B.subst (lift σ)) (f.subst σ) (f'.subst σ) (h.subst σ)
  | _, fnExtBeta A B f f' h a, σ =>
      fnExtBeta (A.subst σ) (B.subst (lift σ)) (f.subst σ) (f'.subst σ) (h.subst σ) (a.subst σ)
  | _, fnExtEta A B f f' p, σ =>
      fnExtEta (A.subst σ) (B.subst (lift σ)) (f.subst σ) (f'.subst σ) (p.subst σ)
  | _, fnExtTriangle A B f f' p a, σ => fnExtTriangle (A.subst σ) (B.subst (lift σ))
      (f.subst σ) (f'.subst σ) (p.subst σ) (a.subst σ)
  | _, fnExtReflTriangle A B f a, σ =>
      fnExtReflTriangle (A.subst σ) (B.subst (lift σ)) (f.subst σ) (a.subst σ)
  | _, univ, _ => univ
  | _, el a, σ => el (a.subst σ)
  | _, code A, σ => code (A.subst σ)
  | _, pack A a, σ => pack (A.subst σ) (a.subst σ)
  | _, unpack A x, σ => unpack (A.subst σ) (x.subst σ)
  | _, unpackPack A a, σ => unpackPack (A.subst σ) (a.subst σ)
  | _, packUnpack A x, σ => packUnpack (A.subst σ) (x.subst σ)
  | _, codeTriangle A x, σ => codeTriangle (A.subst σ) (x.subst σ)
  | _, ua a b f g h h', σ =>
      ua (a.subst σ) (b.subst σ) (f.subst σ) (g.subst σ) (h.subst σ) (h'.subst σ)
  | _, uaBeta a b f g h h' x, σ =>
      uaBeta (a.subst σ) (b.subst σ) (f.subst σ) (g.subst σ) (h.subst σ) (h'.subst σ) (x.subst σ)
  | _, isSet p q, σ => isSet (p.subst σ) (q.subst σ)
  | _, nat, _ => nat
  | _, zero, _ => zero
  | _, succ n, σ => succ (n.subst σ)
  | _, natRec C z s n, σ =>
      natRec (C.subst (lift σ)) (z.subst σ) (s.subst (lift (lift σ))) (n.subst σ)
  | _, zeroBeta C z s, σ => zeroBeta (C.subst (lift σ)) (z.subst σ) (s.subst (lift (lift σ)))
  | _, succBeta C z s n, σ =>
      succBeta (C.subst (lift σ)) (z.subst σ) (s.subst (lift (lift σ))) (n.subst σ)
  | _, split A B C c s, σ => split (A.subst σ) (B.subst (lift σ)) (C.subst (lift σ))
      (c.subst (lift (lift σ))) (s.subst σ)
  | _, splitBeta A B C c a b, σ => splitBeta (A.subst σ) (B.subst (lift σ)) (C.subst (lift σ))
      (c.subst (lift (lift σ))) (a.subst σ) (b.subst σ)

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

/-! ### Types with a code -/

/-- The types in which `univ` does not occur, except inside terms.  Their identity types
have a code. -/
def IsSmall : {k : Kind} → Exp S k → Prop
  | _, base => True
  | _, fam _ _ => True
  | _, sig A B => A.IsSmall ∧ B.IsSmall
  | _, id A _ _ => A.IsSmall
  | _, pi A B => A.IsSmall ∧ B.IsSmall
  | _, el _ => True
  | _, nat => True
  | _, _ => False

/-- The types that have a code in the universe, by their form. -/
def HasCode : {k : Kind} → Exp S k → Prop
  | _, fam _ _ => True
  | _, sig A B => A.HasCode ∧ B.HasCode
  | _, id A _ _ => A.IsSmall
  | _, pi A B => A.IsSmall ∧ B.HasCode
  | _, el _ => True
  | _, nat => True
  | _, _ => False

theorem HasCode.isSmall : ∀ {k : Kind} {A : Exp S k}, A.HasCode → A.IsSmall
  | _, fam _ _, _ => trivial
  | _, sig _ _, h => ⟨h.1.isSmall, h.2.isSmall⟩
  | _, id _ _ _, h => h
  | _, pi _ _, h => ⟨h.1, h.2.isSmall⟩
  | _, el _, _ => trivial
  | _, nat, _ => trivial

theorem IsSmall.subst : ∀ {k : Kind} {A : Exp S k}, A.IsSmall → ∀ σ : Nat → Tm S,
    (A.subst σ).IsSmall
  | _, base, _, _ => trivial
  | _, fam _ _, _, _ => trivial
  | _, sig _ _, h, _ => ⟨h.1.subst _, h.2.subst _⟩
  | _, id A _ _, h, _ => IsSmall.subst (A := A) h _
  | _, pi _ _, h, _ => ⟨h.1.subst _, h.2.subst _⟩
  | _, el _, _, _ => trivial
  | _, nat, _, _ => trivial

theorem HasCode.subst : ∀ {k : Kind} {A : Exp S k}, A.HasCode → ∀ σ : Nat → Tm S,
    (A.subst σ).HasCode
  | _, fam _ _, _, _ => trivial
  | _, sig _ _, h, _ => ⟨h.1.subst _, h.2.subst _⟩
  | _, id A _ _, h, _ => IsSmall.subst (A := A) h _
  | _, pi _ _, h, _ => ⟨h.1.subst _, h.2.subst _⟩
  | _, el _, _, _ => trivial
  | _, nat, _, _ => trivial

theorem HasCode.ren {k : Kind} {A : Exp S k} (h : A.HasCode) (ρ : Nat → Nat) :
    (A.ren ρ).HasCode := by
  rw [ren_eq_subst]; exact h.subst _

end Exp

/-! ## Path operations defined by path induction -/

namespace Tm

/-- Transport `x : B[a]` along a path `p` from `a` to `b`.  This is path induction
with a motive that does not use the path. -/
def transport (B : Ty S) (a b p x : Tm S) : Tm S := .J B.wk a x b p

/-- The inverse of a path `p` from `a` to `b` in `A`. -/
def symm (A : Ty S) (a b p : Tm S) : Tm S := .J (.id A.wk.wk (.var 1) a.wk.wk) a (.refl a) b p

/-- The composite of a path `p` from `a` to `b` and a path `q` from `b` to `c`. -/
def trans (A : Ty S) (a b c p q : Tm S) : Tm S := .J (.id A.wk.wk a.wk.wk (.var 1)) b p c q

/-- Apply a term `u` of type `X` to a path `p` from `a` to `b`.  `u` has two more
variables, an end `y` and a path from `a` to `y`.  The result is a path from
`u[a, refl a]` to `u[b, p]`. -/
def map (X : Ty S) (u a b p : Tm S) : Tm S :=
  .J (.id X.wk.wk (u.subst (inst₂ a (.refl a))).wk.wk u) a (.refl (u.subst (inst₂ a (.refl a)))) b p

/-! ### The two computations of a term that depends on the components of a pair

Here `h` has two more variables, `x : A` and `y : B[x]`. -/

/-- The pair of the projections of `s`. -/
abbrev eta (B : Ty S) (s : Tm S) : Tm S := .pair B (.fst s) (.snd s)

/-- `h` at `a` and `b`. -/
abbrev at₂ (h a b : Tm S) : Tm S := h.subst (inst₂ a b)

/-- `h` at `a` and the end of a path. -/
def onSnd (h a : Tm S) : Tm S := h.subst (cons (.var 1) (cons a.wk.wk fun i => .var (i + 2)))

/-- `h` at the end of a path from `a` and the transport of `z : B[a]` to it. -/
def onFst (B : Ty S) (h a z : Tm S) : Tm S :=
  h.subst (cons (transport ((B.ren (liftRen Nat.succ)).ren (liftRen Nat.succ)) a.wk.wk (.var 1)
    (.var 0) z.wk.wk) (cons (.var 1) fun i => .var (i + 2)))

/-- `h` at the projections of the end of a path. -/
def onPair (h : Tm S) : Tm S :=
  h.subst (cons (.snd (.var 1)) (cons (.fst (.var 1)) fun i => .var (i + 2)))

/-- Paths `p` from `a` to `a'` and `q` from the transport of `z` along `p` to `z'`
give a path from `h[a, z]` to `h[a', z']`. -/
def map₂ (X B : Ty S) (h a a' p z z' q : Tm S) : Tm S :=
  trans X (at₂ h a z) (at₂ h a (transport B a a (.refl a) z)) (at₂ h a' z')
    (symm X (at₂ h a (transport B a a (.refl a) z)) (at₂ h a z)
      (map X (onSnd h a) (transport B a a (.refl a) z) z (.jBeta B.wk a z)))
    (trans X (at₂ h a (transport B a a (.refl a) z)) (at₂ h a' (transport B a a' p z)) (at₂ h a' z')
      (map X (onFst B h a z) a a' p) (map X (onSnd h a') (transport B a a' p z) z' q))

/-- The computation of `h` at the projections of `eta s` by the eta step. -/
def obsEta (A X B : Ty S) (h s : Tm S) : Tm S := map X (onPair h) (eta B s) s (.pairEta A B s)

/-- The computation of `h` at the projections of `eta s` by the two beta steps. -/
def obsBeta (X B : Ty S) (h s : Tm S) : Tm S :=
  map₂ X B h (.fst (eta B s)) (.fst s) (.fstBeta B (.fst s) (.snd s)) (.snd (eta B s)) (.snd s)
    (.sndBeta B (.fst s) (.snd s))

/-- The value at `a` of a path `p` from `f` to `f'`, for functions with values in `B`. -/
def valueAt (B : Ty S) (f f' p a : Tm S) : Tm S :=
  map (B.subst (inst a)) (.app (.var 1) a.wk.wk) f f' p

/-- The value at the newest variable of a path from `f` to `g`. -/
abbrev valueVar (B : Ty S) (f g p : Tm S) : Tm S :=
  valueAt (B.ren (liftRen Nat.succ)) f.wk g.wk p.wk (.var 0)

/-- The family of the values of a path from `f` to `g`. -/
def values (A B : Ty S) (f g p : Tm S) : Tm S :=
  .lam A (.id B (.app f.wk (.var 0)) (.app g.wk (.var 0))) (valueVar B f g p)

/-- The value at `a` of the step `fnExtEta` for `p`. -/
def extEta (A B : Ty S) (f f' p a : Tm S) : Tm S :=
  map (.id (B.subst (inst a)) (.app f a) (.app f' a))
    (valueAt ((B.ren (liftRen Nat.succ)).ren (liftRen Nat.succ)) f.wk.wk f'.wk.wk (.var 1) a.wk.wk)
    (.fnExt A B f f' (values A B f f' p)) p (.fnExtEta A B f f' p)

/-- The path with the same ends that the value rule and the computation of a function give. -/
def extEtaBeta (A B : Ty S) (f f' p a : Tm S) : Tm S :=
  trans (.id (B.subst (inst a)) (.app f a) (.app f' a))
    (valueAt B f f' (.fnExt A B f f' (values A B f f' p)) a) (.app (values A B f f' p) a)
    (valueAt B f f' p a) (.fnExtBeta A B f f' (values A B f f' p) a)
    (.lamBeta (valueVar B f f' p) a)

/-- The step `packUnpack` of `x`, below `unpack`: a path from `unpack A (pack A (unpack A x))` to
`unpack A x`. -/
def unpackEta (A : Ty S) (x : Tm S) : Tm S :=
  map A (.unpack A.wk.wk (.var 1)) (.pack A (.unpack A x)) x (.packUnpack A x)

end Tm

/-- The type of the case of a successor in recursion with the motive `C`: the type `C` at the
number after the last but one variable. -/
def Ty.atSucc (C : Ty S) : Ty S :=
  C.subst (cons (.succ (.var 1)) fun i => .var (i + 2))

/-- The type of the paths from `f x` to `g x`, for a new variable `x`. -/
abbrev Ty.valuePath (B : Ty S) (f g : Tm S) : Ty S :=
  .id B (.app f.wk (.var 0)) (.app g.wk (.var 0))

/-- The family of the trivial paths at the values of `f`. -/
def Tm.reflFam (A B : Ty S) (f : Tm S) : Tm S :=
  .lam A (Ty.valuePath B f f) (.refl (.app f.wk (.var 0)))

/-- Functions from the elements of `a` to the elements of `b`. -/
abbrev Ty.maps (a b : Tm S) : Ty S := .pi (.el a) (.el b.wk)

/-- Paths from `g (f x)` to `x`, for each element `x` of `a`. -/
abbrev Ty.retract (a f g : Tm S) : Ty S :=
  .pi (.el a) (.id (.el a.wk) (.app g.wk (.app f.wk (.var 0))) (.var 0))

theorem wk_subst_lift {k : Kind} (t : Exp S k) (σ : Nat → Tm S) :
    t.wk.subst (lift σ) = (t.subst σ).wk := by
  rw [Exp.wk, Exp.subst_ren, Exp.wk, Exp.ren_subst]; rfl

/-! ## Substitution in the defined path operations -/

theorem Ty.valuePath_subst (B : Ty S) (f g : Tm S) (σ : Nat → Tm S) :
    (Ty.valuePath B f g).subst (lift σ) =
      Ty.valuePath (B.subst (lift σ)) (f.subst σ) (g.subst σ) := by
  simp only [Exp.subst, wk_subst_lift]; rfl

namespace Tm

theorem reflFam_subst (A B : Ty S) (f : Tm S) (σ : Nat → Tm S) :
    (reflFam A B f).subst σ = reflFam (A.subst σ) (B.subst (lift σ)) (f.subst σ) := by
  rw [reflFam, Exp.subst, Ty.valuePath_subst]
  simp only [Exp.subst, wk_subst_lift]; rfl

theorem reflFam_ren (A B : Ty S) (f : Tm S) (ρ : Nat → Nat) :
    (reflFam A B f).ren ρ = reflFam (A.ren ρ) (B.ren (liftRen ρ)) (f.ren ρ) := by
  simp only [Exp.ren_eq_subst _ ρ, Exp.ren_eq_subst _ (liftRen _), ← Exp.lift_var_comp,
    reflFam_subst]

@[simp] theorem symm_subst (A : Ty S) (a b p : Tm S) (σ : Nat → Tm S) :
    (symm A a b p).subst σ = symm (A.subst σ) (a.subst σ) (b.subst σ) (p.subst σ) := by
  simp only [symm, Exp.subst, wk_subst_lift, lift_succ, lift_zero]; rfl

@[simp] theorem trans_subst (A : Ty S) (a b c p q : Tm S) (σ : Nat → Tm S) :
    (trans A a b c p q).subst σ =
      trans (A.subst σ) (a.subst σ) (b.subst σ) (c.subst σ) (p.subst σ) (q.subst σ) := by
  simp only [trans, Exp.subst, wk_subst_lift, lift_succ, lift_zero]; rfl

theorem transport_subst (B : Ty S) (a b p x : Tm S) (σ : Nat → Tm S) :
    (transport B a b p x).subst σ =
      transport (B.subst (lift σ)) (a.subst σ) (b.subst σ) (p.subst σ) (x.subst σ) := by
  simp only [transport, Exp.subst, wk_subst_lift]

/-- Substitute after filling in an end and a path. -/
theorem subst_inst₂ {k : Kind} (t : Exp S k) (b p : Tm S) (σ : Nat → Tm S) :
    (t.subst (inst₂ b p)).subst σ =
      (t.subst (lift (lift σ))).subst (inst₂ (b.subst σ) (p.subst σ)) := by
  rw [Exp.subst_subst, Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | _ | i)
  · rfl
  · rfl
  · exact (Exp.wk_wk_inst₂ (σ i) _ _).symm

@[simp] theorem map_subst (X : Ty S) (u a b p : Tm S) (σ : Nat → Tm S) :
    (map X u a b p).subst σ =
      map (X.subst σ) (u.subst (lift (lift σ))) (a.subst σ) (b.subst σ) (p.subst σ) := by
  simp only [map, Exp.subst, wk_subst_lift, subst_inst₂]

/-- Two substitutions agree if they agree on the two newest variables and behind
them. -/
private theorem subst_ext₂ {σ τ : Nat → Tm S} (h : Tm S) (h₀ : σ 0 = τ 0) (h₁ : σ 1 = τ 1)
    (h₂ : ∀ i, σ (i + 2) = τ (i + 2)) : h.subst σ = h.subst τ :=
  Exp.subst_congr _ fun
    | 0 => h₀
    | 1 => h₁
    | i + 2 => h₂ i

private theorem wk_wk_subst_keep (t : Tm S) {τ : Nat → Tm S} (h : ∀ i, τ (i + 2) = .var (i + 2)) :
    t.wk.wk = t.wk.wk.subst τ := by
  simp only [Exp.wk, Exp.ren_ren, Exp.subst_ren]
  rw [Exp.ren_eq_subst]
  exact Exp.subst_congr _ fun i => (h i).symm

theorem onSnd_subst (h a : Tm S) (σ : Nat → Tm S) :
    (onSnd h a).subst (lift (lift σ)) = onSnd (h.subst (lift (lift σ))) (a.subst σ) := by
  simp only [onSnd, Exp.subst_subst]
  refine subst_ext₂ h rfl ?_ fun i => ?_
  · simp only [cons_succ, cons_zero, wk_subst_lift, lift_succ, lift_zero]; rfl
  · exact wk_wk_subst_keep _ fun _ => rfl

theorem wkUnder_subst (B : Ty S) (σ : Nat → Tm S) :
    (B.ren (liftRen Nat.succ)).subst (lift (lift σ)) =
      (B.subst (lift σ)).ren (liftRen Nat.succ) := by
  rw [Exp.subst_ren, Exp.ren_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i)
  · rfl
  · simp only [liftRen_succ, lift_succ, Exp.wk, Exp.ren_ren]

theorem onFst_subst (B : Ty S) (h a z : Tm S) (σ : Nat → Tm S) :
    (onFst B h a z).subst (lift (lift σ)) =
      onFst (B.subst (lift σ)) (h.subst (lift (lift σ))) (a.subst σ) (z.subst σ) := by
  simp only [onFst, Exp.subst_subst h]
  refine subst_ext₂ h ?_ rfl fun i => ?_
  · simp only [cons_zero, transport_subst, wk_subst_lift, wkUnder_subst]; rfl
  · exact wk_wk_subst_keep _ fun _ => rfl

/-- The pair of the two newest variables, `x : A` and `y : B[x]`. -/
def pairVars (B : Ty S) : Tm S :=
  .pair ((B.ren (liftRen Nat.succ)).ren (liftRen Nat.succ)) (.var 1) (.var 0)

theorem pairVars_subst (B : Ty S) (σ : Nat → Tm S) :
    (pairVars B).subst (lift (lift σ)) = pairVars (B.subst (lift σ)) := by
  simp only [pairVars, Exp.subst, wkUnder_subst]; rfl

theorem pairVars_ren (B : Ty S) (ρ : Nat → Nat) :
    (pairVars B).ren (liftRen (liftRen ρ)) = pairVars (B.ren (liftRen ρ)) := by
  simp only [Exp.ren_eq_subst _ (liftRen _), ← Exp.lift_var_comp, pairVars_subst]

theorem onPair_subst (h : Tm S) (σ : Nat → Tm S) :
    (onPair h).subst (lift (lift σ)) = onPair (h.subst (lift (lift σ))) := by
  simp only [onPair, Exp.subst_subst]
  refine subst_ext₂ h rfl rfl fun i => ?_
  exact wk_wk_subst_keep _ fun _ => rfl

theorem map₂_subst (X B : Ty S) (h a a' p z z' q : Tm S) (σ : Nat → Tm S) :
    (map₂ X B h a a' p z z' q).subst σ = map₂ (X.subst σ) (B.subst (lift σ))
      (h.subst (lift (lift σ))) (a.subst σ) (a'.subst σ) (p.subst σ) (z.subst σ) (z'.subst σ)
      (q.subst σ) := by
  simp only [map₂, at₂, trans_subst, symm_subst, map_subst, onSnd_subst, onFst_subst, subst_inst₂,
    transport_subst, Exp.subst, wk_subst_lift]

theorem obsEta_subst (A X B : Ty S) (h s : Tm S) (σ : Nat → Tm S) :
    (obsEta A X B h s).subst σ =
      obsEta (A.subst σ) (X.subst σ) (B.subst (lift σ)) (h.subst (lift (lift σ))) (s.subst σ) := by
  simp only [obsEta, map_subst, onPair_subst, Exp.subst]

theorem obsBeta_subst (X B : Ty S) (h s : Tm S) (σ : Nat → Tm S) :
    (obsBeta X B h s).subst σ =
      obsBeta (X.subst σ) (B.subst (lift σ)) (h.subst (lift (lift σ))) (s.subst σ) := by
  simp only [obsBeta, map₂_subst, Exp.subst]

theorem obsEta_ren (A X B : Ty S) (h s : Tm S) (ρ : Nat → Nat) :
    (obsEta A X B h s).ren ρ =
      obsEta (A.ren ρ) (X.ren ρ) (B.ren (liftRen ρ)) (h.ren (liftRen (liftRen ρ))) (s.ren ρ) := by
  simp only [Exp.ren_eq_subst _ ρ, Exp.ren_eq_subst _ (liftRen _), ← Exp.lift_var_comp,
    obsEta_subst]

theorem obsBeta_ren (X B : Ty S) (h s : Tm S) (ρ : Nat → Nat) :
    (obsBeta X B h s).ren ρ =
      obsBeta (X.ren ρ) (B.ren (liftRen ρ)) (h.ren (liftRen (liftRen ρ))) (s.ren ρ) := by
  simp only [Exp.ren_eq_subst _ ρ, Exp.ren_eq_subst _ (liftRen _), ← Exp.lift_var_comp,
    obsBeta_subst]

theorem valueAt_subst (B : Ty S) (f f' p a : Tm S) (σ : Nat → Tm S) :
    (valueAt B f f' p a).subst σ =
      valueAt (B.subst (lift σ)) (f.subst σ) (f'.subst σ) (p.subst σ) (a.subst σ) := by
  have e : (B.subst (inst a)).subst σ = (B.subst (lift σ)).subst (inst (a.subst σ)) := by
    rw [Exp.subst_subst, Exp.subst_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | i)
    · rfl
    · exact (Exp.wk_inst (σ i) _).symm
  simp only [valueAt, map_subst, e, Exp.subst, wk_subst_lift]; rfl

theorem valueAt_ren (B : Ty S) (f f' p a : Tm S) (ρ : Nat → Nat) :
    (valueAt B f f' p a).ren ρ =
      valueAt (B.ren (liftRen ρ)) (f.ren ρ) (f'.ren ρ) (p.ren ρ) (a.ren ρ) := by
  simp only [Exp.ren_eq_subst _ ρ, Exp.ren_eq_subst _ (liftRen _), ← Exp.lift_var_comp,
    valueAt_subst]

theorem valueVar_subst (B : Ty S) (f g p : Tm S) (σ : Nat → Tm S) :
    (valueVar B f g p).subst (lift σ) =
      valueVar (B.subst (lift σ)) (f.subst σ) (g.subst σ) (p.subst σ) := by
  simp only [valueAt_subst, wk_subst_lift, wkUnder_subst]
  rfl

theorem values_subst (A B : Ty S) (f g p : Tm S) (σ : Nat → Tm S) :
    (values A B f g p).subst σ =
      values (A.subst σ) (B.subst (lift σ)) (f.subst σ) (g.subst σ) (p.subst σ) := by
  rw [values, Exp.subst, valueVar_subst]
  simp only [Exp.subst, wk_subst_lift, lift_zero]; rfl

theorem valueVar_ren (B : Ty S) (f g p : Tm S) (ρ : Nat → Nat) :
    (valueVar B f g p).ren (liftRen ρ) =
      valueVar (B.ren (liftRen ρ)) (f.ren ρ) (g.ren ρ) (p.ren ρ) := by
  simp only [Exp.ren_eq_subst _ ρ, Exp.ren_eq_subst _ (liftRen _), ← Exp.lift_var_comp,
    valueVar_subst]

theorem values_ren (A B : Ty S) (f g p : Tm S) (ρ : Nat → Nat) :
    (values A B f g p).ren ρ =
      values (A.ren ρ) (B.ren (liftRen ρ)) (f.ren ρ) (g.ren ρ) (p.ren ρ) := by
  simp only [Exp.ren_eq_subst _ ρ, Exp.ren_eq_subst _ (liftRen _), ← Exp.lift_var_comp,
    values_subst]

theorem extEta_subst (A B : Ty S) (f f' p a : Tm S) (σ : Nat → Tm S) :
    (extEta A B f f' p a).subst σ = extEta (A.subst σ) (B.subst (lift σ)) (f.subst σ)
      (f'.subst σ) (p.subst σ) (a.subst σ) := by
  have e : (B.subst (inst a)).subst σ = (B.subst (lift σ)).subst (inst (a.subst σ)) := by
    rw [Exp.subst_subst, Exp.subst_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | i)
    · rfl
    · exact (Exp.wk_inst (σ i) _).symm
  simp only [extEta, map_subst, e, Exp.subst, valueAt_subst, values_subst, wk_subst_lift,
    wkUnder_subst]; rfl

theorem extEta_ren (A B : Ty S) (f f' p a : Tm S) (ρ : Nat → Nat) :
    (extEta A B f f' p a).ren ρ = extEta (A.ren ρ) (B.ren (liftRen ρ)) (f.ren ρ) (f'.ren ρ)
      (p.ren ρ) (a.ren ρ) := by
  simp only [Exp.ren_eq_subst _ ρ, Exp.ren_eq_subst _ (liftRen _), ← Exp.lift_var_comp,
    extEta_subst]

theorem extEtaBeta_subst (A B : Ty S) (f f' p a : Tm S) (σ : Nat → Tm S) :
    (extEtaBeta A B f f' p a).subst σ = extEtaBeta (A.subst σ) (B.subst (lift σ)) (f.subst σ)
      (f'.subst σ) (p.subst σ) (a.subst σ) := by
  have e : (B.subst (inst a)).subst σ = (B.subst (lift σ)).subst (inst (a.subst σ)) := by
    rw [Exp.subst_subst, Exp.subst_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | i)
    · rfl
    · exact (Exp.wk_inst (σ i) _).symm
  simp only [extEtaBeta, trans_subst, e, Exp.subst, valueAt_subst, values_subst, wk_subst_lift,
    wkUnder_subst]
  rfl

theorem extEtaBeta_ren (A B : Ty S) (f f' p a : Tm S) (ρ : Nat → Nat) :
    (extEtaBeta A B f f' p a).ren ρ = extEtaBeta (A.ren ρ) (B.ren (liftRen ρ)) (f.ren ρ)
      (f'.ren ρ) (p.ren ρ) (a.ren ρ) := by
  simp only [Exp.ren_eq_subst _ ρ, Exp.ren_eq_subst _ (liftRen _), ← Exp.lift_var_comp,
    extEtaBeta_subst]

theorem unpackEta_subst (A : Ty S) (x : Tm S) (σ : Nat → Tm S) :
    (unpackEta A x).subst σ = unpackEta (A.subst σ) (x.subst σ) := by
  simp only [unpackEta, map_subst, Exp.subst, wk_subst_lift]; rfl

theorem unpackEta_ren (A : Ty S) (x : Tm S) (ρ : Nat → Nat) :
    (unpackEta A x).ren ρ = unpackEta (A.ren ρ) (x.ren ρ) := by
  simp only [Exp.ren_eq_subst _ ρ, unpackEta_subst]

theorem at₂_ren (h a b : Tm S) (ρ : Nat → Nat) :
    (at₂ h a b).ren ρ = at₂ (h.ren (liftRen (liftRen ρ))) (a.ren ρ) (b.ren ρ) := by
  simp only [Exp.ren_eq_subst _ ρ, Exp.ren_eq_subst _ (liftRen _), ← Exp.lift_var_comp, at₂,
    subst_inst₂]

end Tm

/-- The terms `h` of type `X`, in two variables `x : A` and `y : B[x]`, for which the triangle rule
has a path of its own.  By default this is only the pair of `x` and `y`. -/
def Families.Observes (S : Families.{u} G) (A B X : Ty S) (h : Tm S) : Prop :=
  S.TriangleAll ∨ X = .sig A B ∧ h = Tm.pairVars B

theorem Families.Observes.subst {A B X : Ty S} {h : Tm S} (o : S.Observes A B X h)
    (σ : Nat → Tm S) : S.Observes (A.subst σ) (B.subst (lift σ)) (X.subst σ)
      (h.subst (lift (lift σ))) :=
  o.imp id fun ⟨e, e'⟩ => ⟨by rw [e]; rfl, by rw [e', Tm.pairVars_subst]⟩

theorem Families.Observes.ren {A B X : Ty S} {h : Tm S} (o : S.Observes A B X h)
    (ρ : Nat → Nat) : S.Observes (A.ren ρ) (B.ren (liftRen ρ)) (X.ren ρ)
      (h.ren (liftRen (liftRen ρ))) :=
  o.imp id fun ⟨e, e'⟩ => ⟨by rw [e]; rfl, by rw [e', Tm.pairVars_ren]⟩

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

/-! ## The case of a successor -/

theorem Ty.atSucc_subst (C : Ty S) (σ : Nat → Tm S) :
    (Ty.atSucc C).subst (lift (lift σ)) = Ty.atSucc (C.subst (lift σ)) := by
  simp only [Ty.atSucc, Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i)
  · rfl
  · simp only [cons_succ, lift_succ, Exp.wk, Exp.ren_ren, Exp.subst_ren, Exp.subst]
    exact (Exp.ren_eq_subst _ _)

theorem Ty.atSucc_ren (C : Ty S) (ρ : Nat → Nat) :
    (Ty.atSucc C).ren (liftRen (liftRen ρ)) = Ty.atSucc (C.ren (liftRen ρ)) := by
  simp only [Exp.ren_eq_subst _ (liftRen _), ← Exp.lift_var_comp, Ty.atSucc_subst]

/-- The type of the case of a successor, at a number and a result for it. -/
theorem Ty.atSucc_inst₂ (C : Ty S) (n x : Tm S) :
    (Ty.atSucc C).subst (inst₂ n x) = C.subst (inst (.succ n)) := by
  simp only [Ty.atSucc, Exp.subst_subst]
  exact Exp.subst_congr _ (by rintro (_ | i) <;> rfl)

/-! ## The case of a pair -/

/-- `t` at the pair of the two newest variables, `x : A` and `y : B[x]`. -/
def Exp.atPair {k : Kind} (t : Exp S k) (B : Ty S) : Exp S k :=
  t.subst (cons (Tm.pairVars B) fun i => .var (i + 2))

theorem Exp.atPair_subst {k : Kind} (t : Exp S k) (B : Ty S) (σ : Nat → Tm S) :
    (t.atPair B).subst (lift (lift σ)) = (t.subst (lift σ)).atPair (B.subst (lift σ)) := by
  simp only [Exp.atPair, Exp.subst_subst]
  refine Exp.subst_congr _ ?_
  rintro (_ | i)
  · exact Tm.pairVars_subst _ _
  · simp only [cons_succ, lift_succ, Exp.wk, Exp.ren_ren, Exp.subst_ren, Exp.subst]
    exact (Exp.ren_eq_subst _ _)

theorem Exp.atPair_ren {k : Kind} (t : Exp S k) (B : Ty S) (ρ : Nat → Nat) :
    (t.atPair B).ren (liftRen (liftRen ρ)) = (t.ren (liftRen ρ)).atPair (B.ren (liftRen ρ)) := by
  simp only [Exp.ren_eq_subst _ (liftRen _), ← Exp.lift_var_comp, Exp.atPair_subst]

end ComputationalPaths.DependentPath
