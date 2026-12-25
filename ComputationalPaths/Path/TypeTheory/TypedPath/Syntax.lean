/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core

/-!
# A typed path calculus with products and functions: syntax

`Path.Step` relates every two paths with the same endpoints
(`QuotientPathInduction.rweqAny`).  The derivation uses one feature of the raw
system: `Path.lamCongr` throws its family of paths away, and the application
rule then hands back any member of any family.  This file sets up a calculus in
which abstraction is a term former that keeps its body, so that the question
"do distinct loops stay distinct?" has content.

Everything is over an arbitrary directed graph `G`.  `Presented.lean` adds
relations between base paths, so that the base type can be any presented groupoid.

* `BasePath G v w`: formal composites and inverses of edges, with the groupoid
  laws `BaseEq`.  These are the *base paths*.
* `Tm G Γ A`: point terms, the simply typed lambda calculus with products whose
  constants are the vertices of `G`.
* `PathTm a b`: path terms between two point terms, in the same context.  Edges,
  beta steps and eta steps are the atoms.
* `Comp a b`: the *computations*, that is the path terms that use no edge.
  `Conv a b` says that there is one, which is beta-eta conversion of points.
* `PathEq p q`: the equations between path terms.

## How computation of points enters paths

In the library's rule `fun_app_beta` the endpoints `(fun x => f x) a` and `f a`
agree by computation in Lean.  Here points are syntax, and a path term records
each beta and eta step together with the place where it happens.  Two ways of
computing the same result are therefore different path terms; `TwoReasons.lean`
does this for the example of two rewrite reasons in `paper/main.tex`.

Any two computations between the same points are equal.  This is a theorem,
`PathEq.coherence` in `Coherence.lean`, and not a rule.  The rules that carry it
are two local confluence triangles, next to the naturality and functoriality
rules:

* `pair_triangle`: at a pair, eta followed by both beta steps is reflexivity;
* `lam_triangle`: at an abstraction, eta followed by beta under the binder is
  reflexivity.

`Independence.lean` shows that neither can be left out.

Sums, recursors, a unit type and dependent types are not included.
-/

namespace ComputationalPaths.TypedPath

universe u

/-- A directed graph: the vertices are the base points and the edges are the
generating paths. -/
structure Graph where
  /-- Base points. -/
  Vertex : Type u
  /-- Generating paths. -/
  Edge : Vertex → Vertex → Type u

/-! ## Base paths -/

/-- Formal composites and inverses of edges. -/
inductive BasePath (G : Graph.{u}) : G.Vertex → G.Vertex → Type u where
  | edge {v w : G.Vertex} (e : G.Edge v w) : BasePath G v w
  | refl (v : G.Vertex) : BasePath G v v
  | symm {v w : G.Vertex} (p : BasePath G v w) : BasePath G w v
  | trans {v w x : G.Vertex} (p : BasePath G v w) (q : BasePath G w x) : BasePath G v x

/-- The groupoid laws on base paths, and nothing else.  The quotient is the free
groupoid on `G`. -/
inductive BaseEq {G : Graph.{u}} :
    {v w : G.Vertex} → BasePath G v w → BasePath G v w → Prop where
  | rfl {v w} (p : BasePath G v w) : BaseEq p p
  | sym {v w} {p q : BasePath G v w} : BaseEq p q → BaseEq q p
  | tr {v w} {p q r : BasePath G v w} : BaseEq p q → BaseEq q r → BaseEq p r
  | symm_congr {v w} {p q : BasePath G v w} : BaseEq p q → BaseEq p.symm q.symm
  | trans_congr {v w x} {p p' : BasePath G v w} {q q' : BasePath G w x} :
      BaseEq p p' → BaseEq q q' → BaseEq (p.trans q) (p'.trans q')
  | assoc {v w x y} (p : BasePath G v w) (q : BasePath G w x) (r : BasePath G x y) :
      BaseEq ((p.trans q).trans r) (p.trans (q.trans r))
  | refl_trans {v w} (p : BasePath G v w) : BaseEq ((BasePath.refl v).trans p) p
  | trans_refl {v w} (p : BasePath G v w) : BaseEq (p.trans (.refl w)) p
  | trans_symm {v w} (p : BasePath G v w) : BaseEq (p.trans p.symm) (.refl v)
  | symm_trans {v w} (p : BasePath G v w) : BaseEq (p.symm.trans p) (.refl w)

/-! ## Point terms -/

/-- Simple types over one base type. -/
inductive Ty where
  | base
  | prod (A B : Ty)
  | arr (A B : Ty)

/-- Contexts, most recent variable first. -/
abbrev Ctx := List Ty

/-- Typed de Bruijn variables. -/
inductive Var : Ctx → Ty → Type where
  | zero {Γ A} : Var (A :: Γ) A
  | succ {Γ A B} (x : Var Γ A) : Var (B :: Γ) A

/-- Point terms: lambda calculus with products and the vertices as constants. -/
inductive Tm (G : Graph.{u}) : Ctx → Ty → Type u where
  | var {Γ A} (x : Var Γ A) : Tm G Γ A
  | vertex {Γ} (v : G.Vertex) : Tm G Γ .base
  | pair {Γ A B} (a : Tm G Γ A) (b : Tm G Γ B) : Tm G Γ (.prod A B)
  | fst {Γ A B} (a : Tm G Γ (.prod A B)) : Tm G Γ A
  | snd {Γ A B} (a : Tm G Γ (.prod A B)) : Tm G Γ B
  | lam {Γ A B} (b : Tm G (A :: Γ) B) : Tm G Γ (.arr A B)
  | app {Γ A B} (f : Tm G Γ (.arr A B)) (a : Tm G Γ A) : Tm G Γ B

variable {G : Graph.{u}} {Γ Δ Θ : Ctx} {A B : Ty}

/-- Renamings. -/
abbrev Ren (Γ Δ : Ctx) := ∀ A, Var Γ A → Var Δ A

/-- Substitutions. -/
abbrev Sub (G : Graph.{u}) (Γ Δ : Ctx) := ∀ A, Var Γ A → Tm G Δ A

/-- Weakening by one variable. -/
abbrev wk : Ren Γ (B :: Γ) := fun _ x => .succ x

/-- Extend a renaming under a binder. -/
def Ren.lift (ρ : Ren Γ Δ) : Ren (B :: Γ) (B :: Δ)
  | _, .zero => .zero
  | _, .succ x => .succ (ρ _ x)

namespace Tm

/-- Apply a renaming. -/
def ren : {Γ Δ : Ctx} → {A : Ty} → Tm G Γ A → Ren Γ Δ → Tm G Δ A
  | _, _, _, .var x, ρ => .var (ρ _ x)
  | _, _, _, .vertex v, _ => .vertex v
  | _, _, _, .pair a b, ρ => .pair (a.ren ρ) (b.ren ρ)
  | _, _, _, .fst a, ρ => .fst (a.ren ρ)
  | _, _, _, .snd a, ρ => .snd (a.ren ρ)
  | _, _, _, .lam b, ρ => .lam (b.ren ρ.lift)
  | _, _, _, .app f a, ρ => .app (f.ren ρ) (a.ren ρ)

end Tm

/-- Extend a substitution under a binder. -/
def Sub.lift (σ : Sub G Γ Δ) : Sub G (B :: Γ) (B :: Δ)
  | _, .zero => .var .zero
  | _, .succ x => (σ _ x).ren wk

/-- Substitute `u` for the most recent variable. -/
def inst (u : Tm G Γ B) : Sub G (B :: Γ) Γ
  | _, .zero => u
  | _, .succ x => .var x

namespace Tm

/-- Apply a substitution. -/
def subst : {Γ Δ : Ctx} → {A : Ty} → Tm G Γ A → Sub G Γ Δ → Tm G Δ A
  | _, _, _, .var x, σ => σ _ x
  | _, _, _, .vertex v, _ => .vertex v
  | _, _, _, .pair a b, σ => .pair (a.subst σ) (b.subst σ)
  | _, _, _, .fst a, σ => .fst (a.subst σ)
  | _, _, _, .snd a, σ => .snd (a.subst σ)
  | _, _, _, .lam b, σ => .lam (b.subst σ.lift)
  | _, _, _, .app f a, σ => .app (f.subst σ) (a.subst σ)

end Tm

/-! ### Substitution lemmas for points -/

theorem Ren.lift_comp (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) :
    (fun A x => ρ'.lift (B := B) A (ρ.lift A x)) = Ren.lift (fun A x => ρ' A (ρ A x)) := by
  funext A x; cases x <;> rfl

theorem Tm.ren_ren (t : Tm G Γ A) : ∀ {Δ Θ : Ctx} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ),
    (t.ren ρ).ren ρ' = t.ren (fun A x => ρ' A (ρ A x)) := by
  induction t with
  | lam b ih => intro Δ Θ ρ ρ'; simp only [ren, ih, Ren.lift_comp]
  | _ => intros; simp_all only [ren]

theorem Sub.lift_ren (ρ : Ren Γ Δ) (σ : Sub G Δ Θ) :
    (fun A x => σ.lift (B := B) A (ρ.lift A x)) = Sub.lift (fun A x => σ A (ρ A x)) := by
  funext A x; cases x <;> rfl

theorem Tm.subst_ren (t : Tm G Γ A) : ∀ {Δ Θ : Ctx} (ρ : Ren Γ Δ) (σ : Sub G Δ Θ),
    (t.ren ρ).subst σ = t.subst (fun A x => σ A (ρ A x)) := by
  induction t with
  | lam b ih => intro Δ Θ ρ σ; simp only [ren, subst, ih, Sub.lift_ren]
  | _ => intros; simp_all only [ren, subst]

theorem Sub.ren_lift (σ : Sub G Γ Δ) (ρ : Ren Δ Θ) :
    (fun A x => (σ.lift (B := B) A x).ren ρ.lift) = Sub.lift (fun A x => (σ A x).ren ρ) := by
  funext A x
  cases x with
  | zero => rfl
  | succ x => simp only [Sub.lift, Tm.ren_ren]; rfl

theorem Tm.ren_subst (t : Tm G Γ A) : ∀ {Δ Θ : Ctx} (σ : Sub G Γ Δ) (ρ : Ren Δ Θ),
    (t.subst σ).ren ρ = t.subst (fun A x => (σ A x).ren ρ) := by
  induction t with
  | lam b ih => intro Δ Θ σ ρ; simp only [ren, subst, ih, Sub.ren_lift]
  | _ => intros; simp_all only [ren, subst]

theorem Sub.lift_subst (σ : Sub G Γ Δ) (τ : Sub G Δ Θ) :
    (fun A x => (σ.lift (B := B) A x).subst τ.lift) =
      Sub.lift (fun A x => (σ A x).subst τ) := by
  funext A x
  cases x with
  | zero => rfl
  | succ x => simp only [Sub.lift, Tm.subst_ren, Tm.ren_subst]

theorem Tm.subst_subst (t : Tm G Γ A) : ∀ {Δ Θ : Ctx} (σ : Sub G Γ Δ) (τ : Sub G Δ Θ),
    (t.subst σ).subst τ = t.subst (fun A x => (σ A x).subst τ) := by
  induction t with
  | lam b ih => intro Δ Θ σ τ; simp only [subst, ih, Sub.lift_subst]
  | _ => intros; simp_all only [subst]

theorem Sub.lift_var : Sub.lift (B := B) (fun A x => (.var x : Tm G Γ A)) =
    fun _ x => .var x := by
  funext A x; cases x <;> rfl

theorem Tm.subst_var (t : Tm G Γ A) : t.subst (fun _ x => .var x) = t := by
  induction t with
  | lam b ih => simp only [subst, Sub.lift_var, ih]
  | _ => simp_all only [subst]

theorem Tm.subst_wk_inst (t : Tm G Γ A) (u : Tm G Γ B) : (t.ren wk).subst (inst u) = t := by
  rw [Tm.subst_ren]; exact t.subst_var

/-- Contracting the redex that eta makes under a binder gives the body back. -/
theorem Tm.ren_lift_wk_inst (t : Tm G (B :: Γ) A) :
    (t.ren (Ren.lift wk)).subst (inst (.var .zero)) = t := by
  rw [Tm.subst_ren]
  refine Eq.trans ?_ t.subst_var
  congr 1; funext C x; cases x <;> rfl

theorem Tm.ren_inst (t : Tm G (B :: Γ) A) (u : Tm G Γ B) (ρ : Ren Γ Δ) :
    (t.subst (inst u)).ren ρ = (t.ren ρ.lift).subst (inst (u.ren ρ)) := by
  rw [Tm.ren_subst, Tm.subst_ren]
  congr 1; funext C x; cases x <;> rfl

theorem Tm.subst_inst (t : Tm G (B :: Γ) A) (u : Tm G Γ B) (σ : Sub G Γ Δ) :
    (t.subst (inst u)).subst σ = (t.subst σ.lift).subst (inst (u.subst σ)) := by
  rw [Tm.subst_subst, Tm.subst_subst]
  congr 1; funext C x
  cases x with
  | zero => rfl
  | succ x => exact (Tm.subst_wk_inst _ _).symm

/-! ## Path terms -/

/-- Path terms between point terms.  Every former of point terms acts on paths,
and `lam` keeps the path it abstracts.

`beta` and `eta` take their result up to an equation, so that renaming and
substitution need no transport. -/
inductive PathTm : {Γ : Ctx} → {A : Ty} → Tm G Γ A → Tm G Γ A → Type u where
  | edge {Γ : Ctx} {v w : G.Vertex} (e : G.Edge v w) :
      PathTm (Γ := Γ) (.vertex v) (.vertex w)
  | refl {Γ : Ctx} {A : Ty} (a : Tm G Γ A) : PathTm a a
  | fstBeta {Γ : Ctx} {A B : Ty} (a : Tm G Γ A) (b : Tm G Γ B) : PathTm (Tm.pair a b).fst a
  | sndBeta {Γ : Ctx} {A B : Ty} (a : Tm G Γ A) (b : Tm G Γ B) : PathTm (Tm.pair a b).snd b
  | pairEta {Γ : Ctx} {A B : Ty} (a : Tm G Γ (.prod A B)) : PathTm a (.pair a.fst a.snd)
  | beta {Γ : Ctx} {A B : Ty} (b : Tm G (A :: Γ) B) (a : Tm G Γ A) {c : Tm G Γ B}
      (h : c = b.subst (inst a)) : PathTm (.app (.lam b) a) c
  | eta {Γ : Ctx} {A B : Ty} (f : Tm G Γ (.arr A B)) {c : Tm G Γ (.arr A B)}
      (h : c = .lam (.app (f.ren wk) (.var .zero))) : PathTm f c
  | symm {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} (p : PathTm a b) : PathTm b a
  | trans {Γ : Ctx} {A : Ty} {a b c : Tm G Γ A} (p : PathTm a b) (q : PathTm b c) : PathTm a c
  | pair {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ A} {b b' : Tm G Γ B}
      (p : PathTm a a') (q : PathTm b b') : PathTm (.pair a b) (.pair a' b')
  | fst {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ (.prod A B)} (p : PathTm a a') : PathTm a.fst a'.fst
  | snd {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ (.prod A B)} (p : PathTm a a') : PathTm a.snd a'.snd
  | lam {Γ : Ctx} {A B : Ty} {b b' : Tm G (A :: Γ) B} (p : PathTm b b') : PathTm (.lam b) (.lam b')
  | app {Γ : Ctx} {A B : Ty} {f f' : Tm G Γ (.arr A B)} {a a' : Tm G Γ A}
      (p : PathTm f f') (q : PathTm a a') : PathTm (.app f a) (.app f' a')

namespace PathTm

/-- Compose a path with a path on each side. -/
abbrev conj {a a' b b' : Tm G Γ A} (h : PathTm a a') (p : PathTm a' b') (h' : PathTm b' b) :
    PathTm a b :=
  .trans h (.trans p h')

/-- Rename the variables of a path term. -/
def ren : {Γ Δ : Ctx} → {A : Ty} → {a b : Tm G Γ A} → PathTm a b → (ρ : Ren Γ Δ) →
    PathTm (a.ren ρ) (b.ren ρ)
  | _, _, _, _, _, .edge e, _ => .edge e
  | _, _, _, _, _, .refl a, ρ => .refl (a.ren ρ)
  | _, _, _, _, _, .fstBeta a b, ρ => .fstBeta (a.ren ρ) (b.ren ρ)
  | _, _, _, _, _, .sndBeta a b, ρ => .sndBeta (a.ren ρ) (b.ren ρ)
  | _, _, _, _, _, .pairEta a, ρ => .pairEta (a.ren ρ)
  | _, _, _, _, _, .beta b a h, ρ => .beta (b.ren ρ.lift) (a.ren ρ) (by rw [h, Tm.ren_inst])
  | _, _, _, _, _, .eta f h, ρ =>
      .eta (f.ren ρ) (by rw [h]; simp only [Tm.ren, Tm.ren_ren]; rfl)
  | _, _, _, _, _, .symm p, ρ => .symm (p.ren ρ)
  | _, _, _, _, _, .trans p q, ρ => .trans (p.ren ρ) (q.ren ρ)
  | _, _, _, _, _, .pair p q, ρ => .pair (p.ren ρ) (q.ren ρ)
  | _, _, _, _, _, .fst p, ρ => .fst (p.ren ρ)
  | _, _, _, _, _, .snd p, ρ => .snd (p.ren ρ)
  | _, _, _, _, _, .lam p, ρ => .lam (p.ren ρ.lift)
  | _, _, _, _, _, .app p q, ρ => .app (p.ren ρ) (q.ren ρ)

/-- Substitute points for the variables of a path term. -/
def subst : {Γ Δ : Ctx} → {A : Ty} → {a b : Tm G Γ A} → PathTm a b → (σ : Sub G Γ Δ) →
    PathTm (a.subst σ) (b.subst σ)
  | _, _, _, _, _, .edge e, _ => .edge e
  | _, _, _, _, _, .refl a, σ => .refl (a.subst σ)
  | _, _, _, _, _, .fstBeta a b, σ => .fstBeta (a.subst σ) (b.subst σ)
  | _, _, _, _, _, .sndBeta a b, σ => .sndBeta (a.subst σ) (b.subst σ)
  | _, _, _, _, _, .pairEta a, σ => .pairEta (a.subst σ)
  | _, _, _, _, _, .beta b a h, σ =>
      .beta (b.subst σ.lift) (a.subst σ) (by rw [h, Tm.subst_inst])
  | _, _, _, _, _, .eta f h, σ =>
      .eta (f.subst σ) (by rw [h]; simp only [Tm.subst, Tm.subst_ren, Tm.ren_subst]; rfl)
  | _, _, _, _, _, .symm p, σ => .symm (p.subst σ)
  | _, _, _, _, _, .trans p q, σ => .trans (p.subst σ) (q.subst σ)
  | _, _, _, _, _, .pair p q, σ => .pair (p.subst σ) (q.subst σ)
  | _, _, _, _, _, .fst p, σ => .fst (p.subst σ)
  | _, _, _, _, _, .snd p, σ => .snd (p.subst σ)
  | _, _, _, _, _, .lam p, σ => .lam (p.subst σ.lift)
  | _, _, _, _, _, .app p q, σ => .app (p.subst σ) (q.subst σ)

/-- A path term that uses no edge. -/
def IsComp : {Γ : Ctx} → {A : Ty} → {a b : Tm G Γ A} → PathTm a b → Prop
  | _, _, _, _, .edge _ => False
  | _, _, _, _, .refl _ => True
  | _, _, _, _, .fstBeta _ _ => True
  | _, _, _, _, .sndBeta _ _ => True
  | _, _, _, _, .pairEta _ => True
  | _, _, _, _, .beta _ _ _ => True
  | _, _, _, _, .eta _ _ => True
  | _, _, _, _, .symm p => p.IsComp
  | _, _, _, _, .trans p q => p.IsComp ∧ q.IsComp
  | _, _, _, _, .pair p q => p.IsComp ∧ q.IsComp
  | _, _, _, _, .fst p => p.IsComp
  | _, _, _, _, .snd p => p.IsComp
  | _, _, _, _, .lam p => p.IsComp
  | _, _, _, _, .app p q => p.IsComp ∧ q.IsComp

end PathTm

/-- Computations from `a` to `b`: path terms built from beta and eta steps. -/
def Comp (a b : Tm G Γ A) := { p : PathTm a b // p.IsComp }

/-- Beta-eta conversion of points: there is a computation. -/
def Conv (a b : Tm G Γ A) : Prop := Nonempty (Comp a b)

namespace Comp

/-- The first projection of a pair computes to its first component. -/
abbrev fstBeta (a : Tm G Γ A) (b : Tm G Γ B) : Comp (Tm.pair a b).fst a := ⟨.fstBeta a b, trivial⟩

/-- The second projection of a pair computes to its second component. -/
abbrev sndBeta (a : Tm G Γ A) (b : Tm G Γ B) : Comp (Tm.pair a b).snd b := ⟨.sndBeta a b, trivial⟩

/-- A term of product type computes to the pair of its projections. -/
abbrev pairEta (a : Tm G Γ (.prod A B)) : Comp a (.pair a.fst a.snd) := ⟨.pairEta a, trivial⟩

/-- An abstraction applied to `a` computes to the body with `a` substituted. -/
abbrev beta (b : Tm G (A :: Γ) B) (a : Tm G Γ A) : Comp (.app (.lam b) a) (b.subst (inst a)) :=
  ⟨.beta b a rfl, trivial⟩

/-- A term of function type computes to its eta expansion. -/
abbrev eta (f : Tm G Γ (.arr A B)) : Comp f (.lam (.app (f.ren wk) (.var .zero))) :=
  ⟨.eta f rfl, trivial⟩

/-- The empty computation. -/
abbrev refl (a : Tm G Γ A) : Comp a a := ⟨.refl a, trivial⟩

/-- The inverse of a computation. -/
abbrev symm {a b : Tm G Γ A} (h : Comp a b) : Comp b a := ⟨h.1.symm, h.2⟩

/-- The composite of two computations. -/
abbrev trans {a b c : Tm G Γ A} (h : Comp a b) (h' : Comp b c) : Comp a c :=
  ⟨h.1.trans h'.1, h.2, h'.2⟩

/-- Compute under a first projection. -/
abbrev fst {a b : Tm G Γ (.prod A B)} (h : Comp a b) : Comp a.fst b.fst := ⟨h.1.fst, h.2⟩

/-- Compute under a second projection. -/
abbrev snd {a b : Tm G Γ (.prod A B)} (h : Comp a b) : Comp a.snd b.snd := ⟨h.1.snd, h.2⟩

/-- Compute in both parts of an application. -/
abbrev app {f g : Tm G Γ (.arr A B)} {a b : Tm G Γ A} (h : Comp f g) (h' : Comp a b) :
    Comp (.app f a) (.app g b) :=
  ⟨h.1.app h'.1, h.2, h'.2⟩

end Comp

/-- A path between two substitutions, one variable at a time. -/
abbrev SubPath (σ τ : Sub G Γ Δ) := ∀ A (x : Var Γ A), PathTm (σ A x) (τ A x)

/-- Extend a path of substitutions under a binder. -/
def SubPath.lift {σ τ : Sub G Γ Δ} (q : SubPath σ τ) :
    SubPath (σ.lift (B := B)) (τ.lift (B := B))
  | _, .zero => .refl (.var .zero)
  | _, .succ x => (q _ x).ren wk

/-- Vary only the most recent variable. -/
def instPath {u u' : Tm G Γ B} (q : PathTm u u') : SubPath (inst u) (inst u')
  | _, .zero => q
  | _, .succ x => .refl (.var x)

/-- Substitute paths for the variables of a point term.  This is the action of
an open term on paths, the typed form of `Path.congrArg`. -/
def Tm.act : {Γ Δ : Ctx} → {A : Ty} → (t : Tm G Γ A) → {σ τ : Sub G Γ Δ} →
    SubPath σ τ → PathTm (t.subst σ) (t.subst τ)
  | _, _, _, .var x, _, _, q => q _ x
  | _, _, _, .vertex v, _, _, _ => .refl (.vertex v)
  | _, _, _, .pair a b, _, _, q => .pair (a.act q) (b.act q)
  | _, _, _, .fst a, _, _, q => .fst (a.act q)
  | _, _, _, .snd a, _, _, q => .snd (a.act q)
  | _, _, _, .lam b, _, _, q => .lam (b.act q.lift)
  | _, _, _, .app f a, _, _, q => .app (f.act q) (a.act q)

/-! ## Equality of path terms -/

/-- The equations of the calculus: a congruence generated by the groupoid laws,
functoriality of each term former, two triangles relating eta and beta steps, and
beta and eta for products and functions.  Every rule is a schema with a fixed
shape.  None of them mentions an arbitrary computation.

The names in brackets are the corresponding rules of `Path.Step`. -/
inductive PathEq : {Γ : Ctx} → {A : Ty} → {a b : Tm G Γ A} →
    PathTm a b → PathTm a b → Prop where
  | rfl {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} (p : PathTm a b) : PathEq p p
  | sym {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} {p q : PathTm a b} : PathEq p q → PathEq q p
  | tr {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} {p q r : PathTm a b} :
      PathEq p q → PathEq q r → PathEq p r
  -- congruence
  | symm_congr {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} {p q : PathTm a b} :
      PathEq p q → PathEq p.symm q.symm
  | trans_congr {Γ : Ctx} {A : Ty} {a b c : Tm G Γ A} {p p' : PathTm a b} {q q' : PathTm b c} :
      PathEq p p' → PathEq q q' → PathEq (p.trans q) (p'.trans q')
  | pair_congr {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ A} {b b' : Tm G Γ B}
      {p p' : PathTm a a'} {q q' : PathTm b b'} :
      PathEq p p' → PathEq q q' → PathEq (p.pair q) (p'.pair q')
  | fst_congr {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ (.prod A B)} {p p' : PathTm a a'} :
      PathEq p p' → PathEq p.fst p'.fst
  | snd_congr {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ (.prod A B)} {p p' : PathTm a a'} :
      PathEq p p' → PathEq p.snd p'.snd
  | lam_congr {Γ : Ctx} {A B : Ty} {b b' : Tm G (A :: Γ) B} {p p' : PathTm b b'} :
      PathEq p p' → PathEq p.lam p'.lam
  | app_congr {Γ : Ctx} {A B : Ty} {f f' : Tm G Γ (.arr A B)} {a a' : Tm G Γ A}
      {p p' : PathTm f f'} {q q' : PathTm a a'} :
      PathEq p p' → PathEq q q' → PathEq (p.app q) (p'.app q')
  -- groupoid laws [`trans_assoc`, `trans_refl_left`, `trans_refl_right`,
  -- `trans_symm`, `symm_trans`]
  | assoc {Γ : Ctx} {A : Ty} {a b c d : Tm G Γ A} (p : PathTm a b) (q : PathTm b c)
      (r : PathTm c d) :
      PathEq ((p.trans q).trans r) (p.trans (q.trans r))
  | refl_trans {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} (p : PathTm a b) :
      PathEq ((PathTm.refl a).trans p) p
  | trans_refl {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} (p : PathTm a b) : PathEq (p.trans (.refl b)) p
  | trans_symm {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} (p : PathTm a b) :
      PathEq (p.trans p.symm) (.refl a)
  | symm_trans {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} (p : PathTm a b) :
      PathEq (p.symm.trans p) (.refl b)
  -- functoriality of the term formers [`map2_subst`]
  | pair_trans {Γ : Ctx} {A B : Ty} {a a' a'' : Tm G Γ A} {b b' b'' : Tm G Γ B}
      (p : PathTm a a') (p' : PathTm a' a'') (q : PathTm b b') (q' : PathTm b' b'') :
      PathEq ((p.trans p').pair (q.trans q')) ((p.pair q).trans (p'.pair q'))
  | fst_trans {Γ : Ctx} {A B : Ty} {a a' a'' : Tm G Γ (.prod A B)} (p : PathTm a a')
      (p' : PathTm a' a'') :
      PathEq (p.trans p').fst (p.fst.trans p'.fst)
  | snd_trans {Γ : Ctx} {A B : Ty} {a a' a'' : Tm G Γ (.prod A B)} (p : PathTm a a')
      (p' : PathTm a' a'') :
      PathEq (p.trans p').snd (p.snd.trans p'.snd)
  | lam_trans {Γ : Ctx} {A B : Ty} {b b' b'' : Tm G (A :: Γ) B} (p : PathTm b b')
      (p' : PathTm b' b'') :
      PathEq (p.trans p').lam (p.lam.trans p'.lam)
  | app_trans {Γ : Ctx} {A B : Ty} {f f' f'' : Tm G Γ (.arr A B)} {a a' a'' : Tm G Γ A}
      (p : PathTm f f') (p' : PathTm f' f'') (q : PathTm a a') (q' : PathTm a' a'') :
      PathEq ((p.trans p').app (q.trans q')) ((p.app q).trans (p'.app q'))
  -- the two triangles: eta at a pair or an abstraction, undone by beta inside it
  | pair_triangle {Γ : Ctx} {A B : Ty} (a : Tm G Γ A) (b : Tm G Γ B) :
      PathEq ((PathTm.pairEta (.pair a b)).trans ((PathTm.fstBeta a b).pair (.sndBeta a b)))
        (.refl (.pair a b))
  | lam_triangle {Γ : Ctx} {A B : Ty} (b : Tm G (A :: Γ) B) :
      PathEq ((PathTm.eta (.lam b) rfl).trans
          (.lam (.beta (b.ren (Ren.lift wk)) (.var .zero) b.ren_lift_wk_inst.symm)))
        (.refl (.lam b))
  -- products [`prod_fst_beta`, `prod_snd_beta`, `prod_eta`]
  | fst_beta {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ A} {b b' : Tm G Γ B} (p : PathTm a a')
      (q : PathTm b b') :
      PathEq (p.pair q).fst (.conj (.fstBeta a b) p (PathTm.fstBeta a' b').symm)
  | snd_beta {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ A} {b b' : Tm G Γ B} (p : PathTm a a')
      (q : PathTm b b') :
      PathEq (p.pair q).snd (.conj (.sndBeta a b) q (PathTm.sndBeta a' b').symm)
  | pair_eta {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ (.prod A B)} (p : PathTm a a') :
      PathEq p (.conj (.pairEta a) (p.fst.pair p.snd) (PathTm.pairEta a').symm)
  -- functions [`fun_app_beta`, action of a term on a path, `fun_eta`]
  | beta {Γ : Ctx} {A B : Ty} {b b' : Tm G (A :: Γ) B} (p : PathTm b b') (a : Tm G Γ A) :
      PathEq (p.lam.app (.refl a))
        (.conj (.beta b a rfl) (p.subst (inst a)) (PathTm.beta b' a rfl).symm)
  | beta_act {Γ : Ctx} {A B : Ty} (b : Tm G (A :: Γ) B) {a a' : Tm G Γ A} (q : PathTm a a') :
      PathEq ((PathTm.refl (.lam b)).app q)
        (.conj (.beta b a rfl) (b.act (instPath q)) (PathTm.beta b a' rfl).symm)
  | eta {Γ : Ctx} {A B : Ty} {f f' : Tm G Γ (.arr A B)} (p : PathTm f f') :
      PathEq p (.conj (.eta f rfl) (PathTm.lam ((p.ren wk).app (.refl (.var .zero))))
        (PathTm.eta f' rfl).symm)

/-! ### The calculus with some of the triangles

To say that a triangle does not follow from the other rules, we need the
calculus without it. -/

/-- The two triangle rules of `PathEq`. -/
inductive Triangle where
  | pair
  | lam

/-- The rules of `PathEq`, with only the triangles in `S`.  `pathEqWith_all`
checks that nothing else was changed. -/
inductive PathEqWith (S : Triangle → Prop) : {Γ : Ctx} → {A : Ty} → {a b : Tm G Γ A} →
    PathTm a b → PathTm a b → Prop where
  | rfl {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} (p : PathTm a b) : PathEqWith S p p
  | sym {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} {p q : PathTm a b} : PathEqWith S p q → PathEqWith S q p
  | tr {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} {p q r : PathTm a b} :
      PathEqWith S p q → PathEqWith S q r → PathEqWith S p r
  | symm_congr {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} {p q : PathTm a b} :
      PathEqWith S p q → PathEqWith S p.symm q.symm
  | trans_congr {Γ : Ctx} {A : Ty} {a b c : Tm G Γ A} {p p' : PathTm a b} {q q' : PathTm b c} :
      PathEqWith S p p' → PathEqWith S q q' → PathEqWith S (p.trans q) (p'.trans q')
  | pair_congr {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ A} {b b' : Tm G Γ B}
      {p p' : PathTm a a'} {q q' : PathTm b b'} :
      PathEqWith S p p' → PathEqWith S q q' → PathEqWith S (p.pair q) (p'.pair q')
  | fst_congr {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ (.prod A B)} {p p' : PathTm a a'} :
      PathEqWith S p p' → PathEqWith S p.fst p'.fst
  | snd_congr {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ (.prod A B)} {p p' : PathTm a a'} :
      PathEqWith S p p' → PathEqWith S p.snd p'.snd
  | lam_congr {Γ : Ctx} {A B : Ty} {b b' : Tm G (A :: Γ) B} {p p' : PathTm b b'} :
      PathEqWith S p p' → PathEqWith S p.lam p'.lam
  | app_congr {Γ : Ctx} {A B : Ty} {f f' : Tm G Γ (.arr A B)} {a a' : Tm G Γ A}
      {p p' : PathTm f f'} {q q' : PathTm a a'} :
      PathEqWith S p p' → PathEqWith S q q' → PathEqWith S (p.app q) (p'.app q')
  | assoc {Γ : Ctx} {A : Ty} {a b c d : Tm G Γ A} (p : PathTm a b) (q : PathTm b c)
      (r : PathTm c d) :
      PathEqWith S ((p.trans q).trans r) (p.trans (q.trans r))
  | refl_trans {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} (p : PathTm a b) :
      PathEqWith S ((PathTm.refl a).trans p) p
  | trans_refl {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} (p : PathTm a b) :
      PathEqWith S (p.trans (.refl b)) p
  | trans_symm {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} (p : PathTm a b) :
      PathEqWith S (p.trans p.symm) (.refl a)
  | symm_trans {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} (p : PathTm a b) :
      PathEqWith S (p.symm.trans p) (.refl b)
  | pair_trans {Γ : Ctx} {A B : Ty} {a a' a'' : Tm G Γ A} {b b' b'' : Tm G Γ B}
      (p : PathTm a a') (p' : PathTm a' a'') (q : PathTm b b') (q' : PathTm b' b'') :
      PathEqWith S ((p.trans p').pair (q.trans q')) ((p.pair q).trans (p'.pair q'))
  | fst_trans {Γ : Ctx} {A B : Ty} {a a' a'' : Tm G Γ (.prod A B)} (p : PathTm a a')
      (p' : PathTm a' a'') :
      PathEqWith S (p.trans p').fst (p.fst.trans p'.fst)
  | snd_trans {Γ : Ctx} {A B : Ty} {a a' a'' : Tm G Γ (.prod A B)} (p : PathTm a a')
      (p' : PathTm a' a'') :
      PathEqWith S (p.trans p').snd (p.snd.trans p'.snd)
  | lam_trans {Γ : Ctx} {A B : Ty} {b b' b'' : Tm G (A :: Γ) B} (p : PathTm b b')
      (p' : PathTm b' b'') :
      PathEqWith S (p.trans p').lam (p.lam.trans p'.lam)
  | app_trans {Γ : Ctx} {A B : Ty} {f f' f'' : Tm G Γ (.arr A B)} {a a' a'' : Tm G Γ A}
      (p : PathTm f f') (p' : PathTm f' f'') (q : PathTm a a') (q' : PathTm a' a'') :
      PathEqWith S ((p.trans p').app (q.trans q')) ((p.app q).trans (p'.app q'))
  | pair_triangle (hS : S .pair) {Γ : Ctx} {A B : Ty} (a : Tm G Γ A) (b : Tm G Γ B) :
      PathEqWith S ((PathTm.pairEta (.pair a b)).trans ((PathTm.fstBeta a b).pair (.sndBeta a b)))
        (.refl (.pair a b))
  | lam_triangle (hS : S .lam) {Γ : Ctx} {A B : Ty} (b : Tm G (A :: Γ) B) :
      PathEqWith S ((PathTm.eta (.lam b) rfl).trans
          (.lam (.beta (b.ren (Ren.lift wk)) (.var .zero) b.ren_lift_wk_inst.symm)))
        (.refl (.lam b))
  | fst_beta {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ A} {b b' : Tm G Γ B} (p : PathTm a a')
      (q : PathTm b b') :
      PathEqWith S (p.pair q).fst (.conj (.fstBeta a b) p (PathTm.fstBeta a' b').symm)
  | snd_beta {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ A} {b b' : Tm G Γ B} (p : PathTm a a')
      (q : PathTm b b') :
      PathEqWith S (p.pair q).snd (.conj (.sndBeta a b) q (PathTm.sndBeta a' b').symm)
  | pair_eta {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ (.prod A B)} (p : PathTm a a') :
      PathEqWith S p (.conj (.pairEta a) (p.fst.pair p.snd) (PathTm.pairEta a').symm)
  | beta {Γ : Ctx} {A B : Ty} {b b' : Tm G (A :: Γ) B} (p : PathTm b b') (a : Tm G Γ A) :
      PathEqWith S (p.lam.app (.refl a))
        (.conj (.beta b a rfl) (p.subst (inst a)) (PathTm.beta b' a rfl).symm)
  | beta_act {Γ : Ctx} {A B : Ty} (b : Tm G (A :: Γ) B) {a a' : Tm G Γ A} (q : PathTm a a') :
      PathEqWith S ((PathTm.refl (.lam b)).app q)
        (.conj (.beta b a rfl) (b.act (instPath q)) (PathTm.beta b a' rfl).symm)
  | eta {Γ : Ctx} {A B : Ty} {f f' : Tm G Γ (.arr A B)} (p : PathTm f f') :
      PathEqWith S p (.conj (.eta f rfl) (PathTm.lam ((p.ren wk).app (.refl (.var .zero))))
        (PathTm.eta f' rfl).symm)

theorem PathEqWith.toPathEq {S : Triangle → Prop} {a b : Tm G Γ A} {p q : PathTm a b}
    (h : PathEqWith S p q) : PathEq p q := by
  induction h with
  | rfl p => exact .rfl p
  | sym _ ih => exact ih.sym
  | tr _ _ ih ih' => exact ih.tr ih'
  | symm_congr _ ih => exact .symm_congr ih
  | fst_congr _ ih => exact .fst_congr ih
  | snd_congr _ ih => exact .snd_congr ih
  | lam_congr _ ih => exact .lam_congr ih
  | trans_congr _ _ ih ih' => exact .trans_congr ih ih'
  | pair_congr _ _ ih ih' => exact .pair_congr ih ih'
  | app_congr _ _ ih ih' => exact .app_congr ih ih'
  | assoc p q r => exact .assoc p q r
  | refl_trans p => exact .refl_trans p
  | trans_refl p => exact .trans_refl p
  | trans_symm p => exact .trans_symm p
  | symm_trans p => exact .symm_trans p
  | pair_trans p q r s => exact .pair_trans p q r s
  | fst_trans p q => exact .fst_trans p q
  | snd_trans p q => exact .snd_trans p q
  | lam_trans p q => exact .lam_trans p q
  | app_trans p q r s => exact .app_trans p q r s
  | fst_beta p q => exact .fst_beta p q
  | snd_beta p q => exact .snd_beta p q
  | pair_eta p => exact .pair_eta p
  | beta p q => exact .beta p q
  | beta_act p q => exact .beta_act p q
  | eta p => exact .eta p
  | pair_triangle _ a b => exact .pair_triangle a b
  | lam_triangle _ b => exact .lam_triangle b

/-- With both triangles this is `PathEq`. -/
theorem pathEqWith_all {a b : Tm G Γ A} {p q : PathTm a b} :
    PathEqWith (fun _ => True) p q ↔ PathEq p q := by
  refine ⟨PathEqWith.toPathEq, fun h => ?_⟩
  induction h with
  | rfl p => exact .rfl p
  | sym _ ih => exact ih.sym
  | tr _ _ ih ih' => exact ih.tr ih'
  | symm_congr _ ih => exact .symm_congr ih
  | fst_congr _ ih => exact .fst_congr ih
  | snd_congr _ ih => exact .snd_congr ih
  | lam_congr _ ih => exact .lam_congr ih
  | trans_congr _ _ ih ih' => exact .trans_congr ih ih'
  | pair_congr _ _ ih ih' => exact .pair_congr ih ih'
  | app_congr _ _ ih ih' => exact .app_congr ih ih'
  | assoc p q r => exact .assoc p q r
  | refl_trans p => exact .refl_trans p
  | trans_refl p => exact .trans_refl p
  | trans_symm p => exact .trans_symm p
  | symm_trans p => exact .symm_trans p
  | pair_trans p q r s => exact .pair_trans p q r s
  | fst_trans p q => exact .fst_trans p q
  | snd_trans p q => exact .snd_trans p q
  | lam_trans p q => exact .lam_trans p q
  | app_trans p q r s => exact .app_trans p q r s
  | fst_beta p q => exact .fst_beta p q
  | snd_beta p q => exact .snd_beta p q
  | pair_eta p => exact .pair_eta p
  | beta p q => exact .beta p q
  | beta_act p q => exact .beta_act p q
  | eta p => exact .eta p
  | pair_triangle a b => exact .pair_triangle trivial a b
  | lam_triangle b => exact .lam_triangle trivial b

/-! ## The embedding of base paths -/

/-- Base paths are path terms of base type. -/
def embed : {v w : G.Vertex} → BasePath G v w → PathTm (G := G) (Γ := Γ) (.vertex v) (.vertex w)
  | _, _, .edge e => .edge e
  | _, _, .refl v => .refl (.vertex v)
  | _, _, .symm p => .symm (embed p)
  | _, _, .trans p q => .trans (embed p) (embed q)

/-- The embedding respects the groupoid laws. -/
theorem embed_congr {v w : G.Vertex} {p q : BasePath G v w} (h : BaseEq p q) :
    PathEq (embed (Γ := Γ) p) (embed q) := by
  induction h with
  | rfl p => exact .rfl _
  | sym _ ih => exact ih.sym
  | tr _ _ ih ih' => exact ih.tr ih'
  | symm_congr _ ih => exact .symm_congr ih
  | trans_congr _ _ ih ih' => exact .trans_congr ih ih'
  | assoc p q r => exact .assoc _ _ _
  | refl_trans p => exact .refl_trans _
  | trans_refl p => exact .trans_refl _
  | trans_symm p => exact .trans_symm _
  | symm_trans p => exact .symm_trans _

/-! ## Substitution computes

The two sides are computed separately, and swapping the vertices breaks it. -/

/-- Substituting `v` for the outer variable of `x, y ⊢ (x, y)` leaves the inner
variable alone. -/
noncomputable def substComputes (v : G.Vertex) :
    Path ((Tm.lam (B := .prod .base .base)
        (.pair (.var (.succ .zero)) (.var .zero)) : Tm G [.base] _).subst
          (inst (.vertex v)) : Tm G [] _)
      (.lam (.pair (.vertex v) (.var .zero))) :=
  Path.refl _

end ComputationalPaths.TypedPath
