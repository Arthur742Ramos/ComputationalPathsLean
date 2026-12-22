import ComputationalPaths.Path.Basic.Core

/-!
# A typed path calculus with products and functions: syntax

`Path.Step` relates every two paths with the same endpoints
(`QuotientPathInduction.rweqAny`).  The derivation uses one feature of the raw
system: `Path.lamCongr` throws its family of paths away, and the application
rule then hands back any member of any family.  This file sets up a calculus in
which abstraction is a term former that keeps its body, so that the question
"do distinct loops stay distinct?" has content.

Everything is over an arbitrary directed graph `G`.

* `BasePath G v w`: formal composites and inverses of edges, with the groupoid
  laws `BaseEq`.  These are the *base paths*.
* `Tm G Γ A`: point terms, the simply typed lambda calculus with products whose
  constants are the vertices of `G`.
* `Conv a b`: beta-eta conversion of point terms.
* `PathTm a b`: path terms between two point terms, in the same context.
* `PathEq p q`: the equations between path terms.

## How computation of points enters paths

In the library's rule `fun_app_beta` the endpoints `(fun x => f x) a` and `f a`
agree by computation in Lean.  Here points are syntax, so that agreement is the
explicit constructor `PathTm.conv`.  `Conv` is a proposition, so two
computations between the same points give the same path term; in particular a
detour through beta steps is never a new loop.  Reflexivity is the
special case `PathTm.refl a = .conv (.refl a)`.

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

/-! ### Conversion of points -/

/-- Beta-eta conversion for products and functions. -/
inductive Conv : {Γ : Ctx} → {A : Ty} → Tm G Γ A → Tm G Γ A → Prop where
  | refl {Γ : Ctx} {A : Ty} (a : Tm G Γ A) : Conv a a
  | symm {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} : Conv a b → Conv b a
  | trans {Γ : Ctx} {A : Ty} {a b c : Tm G Γ A} : Conv a b → Conv b c → Conv a c
  | pair {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ A} {b b' : Tm G Γ B} :
      Conv a a' → Conv b b' → Conv (.pair a b) (.pair a' b')
  | fst {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ (.prod A B)} : Conv a a' → Conv a.fst a'.fst
  | snd {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ (.prod A B)} : Conv a a' → Conv a.snd a'.snd
  | lam {Γ : Ctx} {A B : Ty} {b b' : Tm G (A :: Γ) B} : Conv b b' → Conv (.lam b) (.lam b')
  | app {Γ : Ctx} {A B : Ty} {f f' : Tm G Γ (.arr A B)} {a a' : Tm G Γ A} :
      Conv f f' → Conv a a' → Conv (.app f a) (.app f' a')
  | fst_beta {Γ : Ctx} {A B : Ty} (a : Tm G Γ A) (b : Tm G Γ B) : Conv (Tm.pair a b).fst a
  | snd_beta {Γ : Ctx} {A B : Ty} (a : Tm G Γ A) (b : Tm G Γ B) : Conv (Tm.pair a b).snd b
  | pair_eta {Γ : Ctx} {A B : Ty} (a : Tm G Γ (.prod A B)) : Conv a (.pair a.fst a.snd)
  | beta {Γ : Ctx} {A B : Ty} (b : Tm G (A :: Γ) B) (a : Tm G Γ A) :
      Conv (.app (.lam b) a) (b.subst (inst a))
  | eta {Γ : Ctx} {A B : Ty} (f : Tm G Γ (.arr A B)) :
      Conv f (.lam (.app (f.ren wk) (.var .zero)))

theorem Conv.ren {a b : Tm G Γ A} (h : Conv a b) :
    ∀ {Δ : Ctx} (ρ : Ren Γ Δ), Conv (a.ren ρ) (b.ren ρ) := by
  induction h with
  | refl a => exact fun _ => .refl _
  | symm _ ih => exact fun ρ => (ih ρ).symm
  | trans _ _ ih ih' => exact fun ρ => (ih ρ).trans (ih' ρ)
  | pair _ _ ih ih' => exact fun ρ => .pair (ih ρ) (ih' ρ)
  | fst _ ih => exact fun ρ => .fst (ih ρ)
  | snd _ ih => exact fun ρ => .snd (ih ρ)
  | lam _ ih => exact fun ρ => .lam (ih _)
  | app _ _ ih ih' => exact fun ρ => .app (ih ρ) (ih' ρ)
  | fst_beta a b => exact fun ρ => .fst_beta _ _
  | snd_beta a b => exact fun ρ => .snd_beta _ _
  | pair_eta a => exact fun ρ => .pair_eta _
  | beta b a => intro Δ ρ; rw [Tm.ren_inst]; exact .beta _ _
  | eta f =>
      intro Δ ρ
      have h := Conv.eta (f.ren ρ)
      rw [Tm.ren_ren] at h
      simp only [Tm.ren, Tm.ren_ren]
      exact h

theorem Conv.subst {a b : Tm G Γ A} (h : Conv a b) :
    ∀ {Δ : Ctx} (σ : Sub G Γ Δ), Conv (a.subst σ) (b.subst σ) := by
  induction h with
  | refl a => exact fun _ => .refl _
  | symm _ ih => exact fun σ => (ih σ).symm
  | trans _ _ ih ih' => exact fun σ => (ih σ).trans (ih' σ)
  | pair _ _ ih ih' => exact fun σ => .pair (ih σ) (ih' σ)
  | fst _ ih => exact fun σ => .fst (ih σ)
  | snd _ ih => exact fun σ => .snd (ih σ)
  | lam _ ih => exact fun σ => .lam (ih _)
  | app _ _ ih ih' => exact fun σ => .app (ih σ) (ih' σ)
  | fst_beta a b => exact fun σ => .fst_beta _ _
  | snd_beta a b => exact fun σ => .snd_beta _ _
  | pair_eta a => exact fun σ => .pair_eta _
  | beta b a => intro Δ σ; rw [Tm.subst_inst]; exact .beta _ _
  | eta f =>
      intro Δ σ
      have h := Conv.eta (f.subst σ)
      rw [Tm.ren_subst] at h
      simp only [Tm.subst, Tm.subst_ren]
      exact h

/-! ## Path terms -/

/-- Path terms between point terms.  Every former of point terms acts on paths,
and `lam` keeps the path it abstracts. -/
inductive PathTm : {Γ : Ctx} → {A : Ty} → Tm G Γ A → Tm G Γ A → Type u where
  | edge {Γ : Ctx} {v w : G.Vertex} (e : G.Edge v w) :
      PathTm (Γ := Γ) (.vertex v) (.vertex w)
  | conv {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} (h : Conv a b) : PathTm a b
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

/-- The reflexivity path: the computation with no steps. -/
abbrev refl (a : Tm G Γ A) : PathTm a a := .conv (.refl a)

/-- Move the endpoints of a path along computations of points. -/
abbrev conj {a a' b b' : Tm G Γ A} (h : Conv a a') (p : PathTm a' b') (h' : Conv b' b) :
    PathTm a b :=
  .trans (.conv h) (.trans p (.conv h'))

/-- Rename the variables of a path term. -/
def ren : {Γ Δ : Ctx} → {A : Ty} → {a b : Tm G Γ A} → PathTm a b → (ρ : Ren Γ Δ) →
    PathTm (a.ren ρ) (b.ren ρ)
  | _, _, _, _, _, .edge e, _ => .edge e
  | _, _, _, _, _, .conv h, ρ => .conv (h.ren ρ)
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
  | _, _, _, _, _, .conv h, σ => .conv (h.subst σ)
  | _, _, _, _, _, .symm p, σ => .symm (p.subst σ)
  | _, _, _, _, _, .trans p q, σ => .trans (p.subst σ) (q.subst σ)
  | _, _, _, _, _, .pair p q, σ => .pair (p.subst σ) (q.subst σ)
  | _, _, _, _, _, .fst p, σ => .fst (p.subst σ)
  | _, _, _, _, _, .snd p, σ => .snd (p.subst σ)
  | _, _, _, _, _, .lam p, σ => .lam (p.subst σ.lift)
  | _, _, _, _, _, .app p q, σ => .app (p.subst σ) (q.subst σ)

end PathTm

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
functoriality of each term former, and beta and eta for products and functions.

The names in brackets are the corresponding rules of `Path.Step`. -/
inductive PathEq : {Γ : Ctx} → {A : Ty} → {a b : Tm G Γ A} →
    PathTm a b → PathTm a b → Prop where
  | rfl {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} (p : PathTm a b) : PathEq p p
  | sym {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} {p q : PathTm a b} : PathEq p q → PathEq q p
  | tr {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} {p q r : PathTm a b} : PathEq p q → PathEq q r → PathEq p r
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
  | assoc {Γ : Ctx} {A : Ty} {a b c d : Tm G Γ A} (p : PathTm a b) (q : PathTm b c) (r : PathTm c d) :
      PathEq ((p.trans q).trans r) (p.trans (q.trans r))
  | refl_trans {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} (p : PathTm a b) : PathEq ((PathTm.refl a).trans p) p
  | trans_refl {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} (p : PathTm a b) : PathEq (p.trans (.refl b)) p
  | trans_symm {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} (p : PathTm a b) : PathEq (p.trans p.symm) (.refl a)
  | symm_trans {Γ : Ctx} {A : Ty} {a b : Tm G Γ A} (p : PathTm a b) : PathEq (p.symm.trans p) (.refl b)
  -- functoriality of the term formers [`map2_subst`]
  | pair_trans {Γ : Ctx} {A B : Ty} {a a' a'' : Tm G Γ A} {b b' b'' : Tm G Γ B}
      (p : PathTm a a') (p' : PathTm a' a'') (q : PathTm b b') (q' : PathTm b' b'') :
      PathEq ((p.trans p').pair (q.trans q')) ((p.pair q).trans (p'.pair q'))
  | fst_trans {Γ : Ctx} {A B : Ty} {a a' a'' : Tm G Γ (.prod A B)} (p : PathTm a a') (p' : PathTm a' a'') :
      PathEq (p.trans p').fst (p.fst.trans p'.fst)
  | snd_trans {Γ : Ctx} {A B : Ty} {a a' a'' : Tm G Γ (.prod A B)} (p : PathTm a a') (p' : PathTm a' a'') :
      PathEq (p.trans p').snd (p.snd.trans p'.snd)
  | lam_trans {Γ : Ctx} {A B : Ty} {b b' b'' : Tm G (A :: Γ) B} (p : PathTm b b') (p' : PathTm b' b'') :
      PathEq (p.trans p').lam (p.lam.trans p'.lam)
  | app_trans {Γ : Ctx} {A B : Ty} {f f' f'' : Tm G Γ (.arr A B)} {a a' a'' : Tm G Γ A}
      (p : PathTm f f') (p' : PathTm f' f'') (q : PathTm a a') (q' : PathTm a' a'') :
      PathEq ((p.trans p').app (q.trans q')) ((p.app q).trans (p'.app q'))
  -- computations of points compose, and pass through the term formers
  | conv_trans {Γ : Ctx} {A : Ty} {a b c : Tm G Γ A} (h : Conv a b) (h' : Conv b c) :
      PathEq ((PathTm.conv h).trans (.conv h')) (.conv (h.trans h'))
  | pair_conv {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ A} {b b' : Tm G Γ B} (h : Conv a a') (h' : Conv b b') :
      PathEq ((PathTm.conv h).pair (.conv h')) (.conv (h.pair h'))
  | fst_conv {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ (.prod A B)} (h : Conv a a') :
      PathEq (PathTm.conv h).fst (.conv h.fst)
  | snd_conv {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ (.prod A B)} (h : Conv a a') :
      PathEq (PathTm.conv h).snd (.conv h.snd)
  | lam_conv {Γ : Ctx} {A B : Ty} {b b' : Tm G (A :: Γ) B} (h : Conv b b') :
      PathEq (PathTm.conv h).lam (.conv h.lam)
  | app_conv {Γ : Ctx} {A B : Ty} {f f' : Tm G Γ (.arr A B)} {a a' : Tm G Γ A}
      (h : Conv f f') (h' : Conv a a') :
      PathEq ((PathTm.conv h).app (.conv h')) (.conv (h.app h'))
  -- products [`prod_fst_beta`, `prod_snd_beta`, `prod_eta`]
  | fst_beta {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ A} {b b' : Tm G Γ B} (p : PathTm a a') (q : PathTm b b') :
      PathEq (p.pair q).fst (.conj (.fst_beta a b) p (Conv.fst_beta a' b').symm)
  | snd_beta {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ A} {b b' : Tm G Γ B} (p : PathTm a a') (q : PathTm b b') :
      PathEq (p.pair q).snd (.conj (.snd_beta a b) q (Conv.snd_beta a' b').symm)
  | pair_eta {Γ : Ctx} {A B : Ty} {a a' : Tm G Γ (.prod A B)} (p : PathTm a a') :
      PathEq p (.conj (.pair_eta a) (p.fst.pair p.snd) (Conv.pair_eta a').symm)
  -- functions [`fun_app_beta`, action of a term on a path, `fun_eta`]
  | beta {Γ : Ctx} {A B : Ty} {b b' : Tm G (A :: Γ) B} (p : PathTm b b') (a : Tm G Γ A) :
      PathEq (p.lam.app (.refl a))
        (.conj (.beta b a) (p.subst (inst a)) (Conv.beta b' a).symm)
  | beta_act {Γ : Ctx} {A B : Ty} (b : Tm G (A :: Γ) B) {a a' : Tm G Γ A} (q : PathTm a a') :
      PathEq ((PathTm.refl (.lam b)).app q)
        (.conj (.beta b a) (b.act (instPath q)) (Conv.beta b a').symm)
  | eta {Γ : Ctx} {A B : Ty} {f f' : Tm G Γ (.arr A B)} (p : PathTm f f') :
      PathEq p (.conj (.eta f) (PathTm.lam ((p.ren wk).app (.refl (.var .zero))))
        (Conv.eta f').symm)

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
