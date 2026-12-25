/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.DerivationsApart
import ComputationalPaths.Path.TypeTheory.DependentPath.PathBicategory

/-!
# Equal derivations have connected terms

`DerivationsApart.lean` sends each derivation over a 2-complex to a closed path between paths of
the dependent calculus, and shows that connected terms come from equal derivations.  Here is the
converse, for every calculus: equal derivations have connected terms.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex CategoryTheory

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {v w : X.graph.Vertex}

/-- The base type of the empty world, read as a bicategory, contains the complex. -/
private noncomputable def reading (X : TwoComplex.{u}) (S : Families.{u} X.graph) :
    Reading X.graph (PointOf (World.empty S X.rel) .base) where
  obj v := ⟨.vertex v, .vertex v .nil⟩
  edge e := ⟨.edge e, .edge e .nil⟩

private theorem reading_path (p : BasePath X.graph v w) :
    ((reading X S).path p).1 = quote S p := by
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => exact congrArg (Tm.symm _ _ _) ih
  | trans p q ih ih' => exact congrArg₂ (Tm.trans _ _ _ _) ih ih'

/-- The class of a closed path between two quoted base paths. -/
private noncomputable def cls {p q : BasePath X.graph v w} (t : Tm S)
    (h : (World.empty S X.rel).Has t (.id (Coef.pathTy S v w) (quote S p) (quote S q))) :
    (reading X S).path p ⟶ (reading X S).path q :=
  Cell.mk t (by rw [reading_path, reading_path]; exact h)

private theorem mk_eq_cls {p q : BasePath X.graph v w} (t : Tm S) {t' : Tm S} (h) {h'}
    (e : t = t') : (Cell.mk t h : (reading X S).path p ⟶ (reading X S).path q) = cls t' h' := by
  subst e; rfl

section Operations

variable {a b c : X.graph.Vertex} {p p' p'' : BasePath X.graph a b} {q q' : BasePath X.graph b c}
  {s t : Tm S}

private theorem cls_trans
    (hs : (World.empty S X.rel).Has s (.id (Coef.pathTy S a b) (quote S p) (quote S p')))
    (ht : (World.empty S X.rel).Has t (.id (Coef.pathTy S a b) (quote S p') (quote S p''))) :
    cls s hs ≫ cls t ht = cls _ (hs.trans₂ ht) := by
  refine mk_eq_cls (Tm.trans _ ((reading X S).path p).1 ((reading X S).path p').1
    ((reading X S).path p'').1 s t) _ ?_
  rw [reading_path, reading_path, reading_path]; rfl

private theorem cls_symm
    (hs : (World.empty S X.rel).Has s (.id (Coef.pathTy S a b) (quote S p) (quote S p'))) :
    CategoryTheory.inv (cls s hs) = cls _ hs.symm₂ := by
  refine (Cell.inv_mk _).trans (mk_eq_cls (Tm.symm _ ((reading X S).path p).1
    ((reading X S).path p').1 s) _ ?_)
  rw [reading_path, reading_path]; rfl

private theorem cls_inv
    (hs : (World.empty S X.rel).Has s (.id (Coef.pathTy S a b) (quote S p) (quote S p'))) :
    Cell.inv₂ (cls s hs) = cls (p := p.symm) (q := p'.symm) _ hs.compI := by
  refine mk_eq_cls (p := p.symm) (q := p'.symm) (Tm.compI _ _ _ ((reading X S).path p).1
    ((reading X S).path p').1 s) _ ?_
  rw [reading_path, reading_path]; rfl

private theorem cls_right (q : BasePath X.graph b c)
    (hs : (World.empty S X.rel).Has s (.id (Coef.pathTy S a b) (quote S p) (quote S p'))) :
    Cell.right ((reading X S).path q) (cls s hs) =
      cls (p := p.trans q) (q := p'.trans q) _ ((quote_ok q).compR hs) := by
  refine mk_eq_cls (p := p.trans q) (q := p'.trans q) (Tm.compR _ _ _ _ ((reading X S).path q).1
    ((reading X S).path p).1 ((reading X S).path p').1 s) _ ?_
  rw [reading_path, reading_path, reading_path]; rfl

private theorem cls_left (p : BasePath X.graph a b)
    (ht : (World.empty S X.rel).Has t (.id (Coef.pathTy S b c) (quote S q) (quote S q'))) :
    Cell.left ((reading X S).path p) (cls t ht) =
      cls (p := p.trans q) (q := p.trans q') _ ((quote_ok p).compL ht) := by
  refine mk_eq_cls (p := p.trans q) (q := p.trans q') (Tm.compL _ _ _ _ ((reading X S).path p).1
    ((reading X S).path q).1 ((reading X S).path q').1 t) _ ?_
  rw [reading_path, reading_path, reading_path]; rfl

end Operations

private theorem reading_law {p q : BasePath X.graph v w} (s : Law p q) :
    (reading X S).law s = cls (lawTerm S s) (lawTerm_ok s) := by
  induction s with
  | rfl p => exact mk_eq_cls (Exp.refl ((reading X S).path p).1) _ (congrArg _ (reading_path p))
  | sym s ih => exact (congrArg (fun η => CategoryTheory.inv η) ih).trans (cls_symm _)
  | tr s t ih ih' => exact (congrArg₂ (· ≫ ·) ih ih').trans (cls_trans _ _)
  | symm_congr s ih => exact (congrArg Cell.inv₂ ih).trans (cls_inv _)
  | @trans_congr _ _ _ p p' q q' s t ih ih' =>
      exact (congrArg₂ (fun η θ => Cell.right ((reading X S).path q) η ≫
        Cell.left ((reading X S).path p') θ) ih ih').trans
          ((congrArg₂ (· ≫ ·) (cls_right q _) (cls_left p' _)).trans (cls_trans _ _))
  | assoc p q r =>
      rw [Reading.law]
      refine mk_eq_cls (p := (p.trans q).trans r) (q := p.trans (q.trans r))
        (Tm.assoc _ _ _ _ _ ((reading X S).path p).1 ((reading X S).path q).1
          ((reading X S).path r).1) _ ?_
      rw [reading_path, reading_path, reading_path]; rfl
  | refl_trans p =>
      rw [Reading.law]
      refine mk_eq_cls (p := (BasePath.refl _).trans p) (q := p)
        (Tm.lunit _ _ _ ((reading X S).path p).1) _ ?_
      rw [reading_path]; rfl
  | trans_refl p =>
      rw [Reading.law]
      refine mk_eq_cls (p := p.trans (.refl _)) (q := p)
        (Tm.runit _ _ _ ((reading X S).path p).1) _ ?_
      rw [reading_path]; rfl
  | trans_symm p =>
      refine mk_eq_cls (p := p.trans p.symm) (q := .refl _)
        (Tm.rinv _ _ _ ((reading X S).path p).1) _ ?_
      rw [reading_path]; rfl
  | symm_trans p =>
      refine mk_eq_cls (p := p.symm.trans p) (q := .refl _)
        (Tm.linv _ _ _ ((reading X S).path p).1) _ ?_
      rw [reading_path]; rfl

private theorem quote_wk (p : BasePath X.graph v w) : (quote S p).wk = quote S p := by
  rw [Exp.wk, Exp.ren_eq_subst, quote_subst]

private theorem reading_deriv {p q : BasePath X.graph v w} (d : Deriv X p q) :
    (reading X S).deriv (fun _ _ c => cls (.rel (X.left c) (X.right c)) (.rel .nil ⟨c, rfl, rfl⟩))
      d = cls (derivTerm S d) (derivTerm_isPath d) := by
  induction d with
  | law h => exact reading_law _
  | cell c => rfl
  | symm d ih => exact (congrArg (fun η => CategoryTheory.inv η) ih).trans (cls_symm _)
  | trans d e ih ih' => exact (congrArg₂ (· ≫ ·) ih ih').trans (cls_trans _ _)
  | @hcomp _ _ _ p p' q q' d e ih ih' =>
      have h := (congrArg₂ (fun η θ => Cell.right ((reading X S).path q) η ≫
        Cell.left ((reading X S).path p') θ) ih ih').trans
          ((congrArg₂ (· ≫ ·) (cls_right q _) (cls_left p' _)).trans (cls_trans _ _))
      refine h.trans (mk_eq_cls (p := p.trans q) (q := p'.trans q') _ _ ?_)
      simp only [Tm.compL, Tm.compR, Tm.ap, Tm.onL, Tm.onR, Tm.trans_wk, quote_wk]
      rfl
  | inv d ih => exact (congrArg Cell.inv₂ ih).trans (cls_inv _)

/-- **Equal derivations have connected terms**, in every calculus over the complex. -/
theorem connected_of_derivEq {p q : BasePath X.graph v w} {d e : Deriv X p q} (h : DerivEq d e) :
    Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d)
      (derivTerm S e) := by
  have := (reading X S).deriv_eq
    (fun _ _ c => cls (.rel (X.left c) (X.right c)) (.rel .nil ⟨c, rfl, rfl⟩)) h
  rw [reading_deriv, reading_deriv] at this
  have := Cell.mk_eq.1 this
  rwa [reading_path, reading_path] at this

/-- **The calculus and the complex have the same equality of derivations**, if no two cells have
the same sides and the calculus has no functions, universe or rule for sets. -/
theorem connected_iff_derivEq (hX : ∀ ⦃a b⦄ (c c' : X.Cell a b), X.left c = X.left c' →
    X.right c = X.right c' → c = c') (hS : S.Basic) {p q : BasePath X.graph v w}
    {d e : Deriv X p q} : Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q)
      (derivTerm S d) (derivTerm S e) ↔ DerivEq d e :=
  ⟨derivEq_of_connected hX hS, connected_of_derivEq⟩

/-- The closed path between paths of a derivation, up to equality on both sides. -/
noncomputable def TwoPath.ofHom₂ {p q : BasePath X.graph v w} : Hom₂ X p q → TwoPath S X.rel p q :=
  Quotient.lift (fun d => .mk (derivTerm S d) (derivTerm_isPath d))
    fun _ _ h => Quotient.sound (connected_of_derivEq h)

/-- The derivation of the path of a derivation is the derivation itself. -/
theorem TwoPath.toHom₂_ofHom₂ (hX : ∀ ⦃a b⦄ (c c' : X.Cell a b), X.left c = X.left c' →
    X.right c = X.right c' → c = c') (hS : S.Basic) {p q : BasePath X.graph v w}
    (d : Hom₂ X p q) : TwoPath.toHom₂ hS (TwoPath.ofHom₂ d) = d := by
  induction d using Hom₂.ind with | _ d => exact TwoPath.toHom₂_derivTerm hX hS d

end ComputationalPaths.DependentPath
