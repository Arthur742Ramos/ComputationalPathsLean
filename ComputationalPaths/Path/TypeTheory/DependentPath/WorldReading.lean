/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.TwoComplex.OverPoint
import ComputationalPaths.Path.TypeTheory.DependentPath.DerivationsApart
import ComputationalPaths.Path.TypeTheory.DependentPath.PathBicategory

/-!
# The complex inside the base type

In every context, the points, paths and cells of the base type form a bicategory
(`PathBicategory.lean`).  It contains the complex: a vertex is a point, a base path is the path that
it names, and a derivation is the cell of its term.

* `World.reading`: this reading of the complex.
* `World.graphReading_path`, `World.graphReading_law`, `World.reading_der`: base paths, uses of
  the groupoid laws and derivations go to their terms.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex CategoryTheory

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {v w : X.graph.Vertex}

/-- The term of a derivation has no variables. -/
theorem derivTerm_subst {p q : BasePath X.graph v w} (d : Deriv X p q) (σ : Nat → Tm S) :
    (derivTerm S d).subst σ = derivTerm S d := by
  induction d with
  | law k => exact lawTerm_subst _ σ
  | cell c => rfl
  | symm d ih => simp only [derivTerm, Tm.symm_subst, Exp.subst, quote_subst, ih]
  | trans d e ih ih' => simp only [derivTerm, Tm.trans_subst, Exp.subst, quote_subst, ih, ih']
  | hcomp d e ih ih' =>
      simp only [derivTerm, Tm.trans_subst, Tm.map_subst, Exp.subst, quote_subst, ih, ih']
      rfl
  | inv d ih => simp only [derivTerm, Tm.map_subst, Tm.symm_subst, Exp.subst, quote_subst, ih]; rfl

/-- The term of a derivation is a path between the two sides, in every world. -/
theorem World.derivTerm_ok (Δ : World S X.rel) {p q : BasePath X.graph v w} (d : Deriv X p q) :
    Δ.Has (derivTerm S d) (.id (Coef.pathTy S v w) (quote S p) (quote S q)) := by
  have := (derivTerm_isPath (S := S) d).subStable _ .var Δ.ok fun _ _ l => nomatch l
  simpa only [derivTerm_subst, Exp.subst, quote_subst] using this

/-- The graph inside the base type. -/
def World.graphReading (Δ : World S X.rel) : Reading X.graph (PointOf Δ .base) where
  obj v := ⟨.vertex v, .vertex v Δ.ok⟩
  edge e := ⟨.edge e, .edge e Δ.ok⟩

theorem World.graphReading_path (Δ : World S X.rel) (p : BasePath X.graph v w) :
    (Δ.graphReading.path p).1 = quote S p := by
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => exact congrArg (Tm.symm _ _ _) ih
  | trans p q ih ih' => exact congrArg₂ (Tm.trans _ _ _ _) ih ih'

variable {Δ : World S X.rel}

/-- The class of a path between two quoted base paths. -/
noncomputable def quotedCell {p q : BasePath X.graph v w} (t : Tm S)
    (h : Δ.Has t (.id (Coef.pathTy S v w) (quote S p) (quote S q))) :
    Δ.graphReading.path p ⟶ Δ.graphReading.path q :=
  Cell.mk t (by rw [Δ.graphReading_path, Δ.graphReading_path]; exact h)

private theorem mk_eq_cls {p q : BasePath X.graph v w} (t : Tm S) {t' : Tm S} (h) {h'}
    (e : t = t') :
    (Cell.mk t h : Δ.graphReading.path p ⟶ Δ.graphReading.path q) = quotedCell t' h' := by
  subst e; rfl

section Operations

variable {a b c : X.graph.Vertex} {p p' p'' : BasePath X.graph a b} {q q' : BasePath X.graph b c}
  {s t : Tm S}

private theorem cls_trans
    (hs : Δ.Has s (.id (Coef.pathTy S a b) (quote S p) (quote S p')))
    (ht : Δ.Has t (.id (Coef.pathTy S a b) (quote S p') (quote S p''))) :
    quotedCell s hs ≫ quotedCell t ht = quotedCell _ (hs.trans₂ ht) := by
  refine mk_eq_cls (Tm.trans _ (Δ.graphReading.path p).1 (Δ.graphReading.path p').1
    (Δ.graphReading.path p'').1 s t) _ ?_
  rw [Δ.graphReading_path, Δ.graphReading_path, Δ.graphReading_path]; rfl

private theorem cls_symm
    (hs : Δ.Has s (.id (Coef.pathTy S a b) (quote S p) (quote S p'))) :
    CategoryTheory.inv (quotedCell s hs) = quotedCell _ hs.symm₂ := by
  refine (Cell.inv_mk _).trans (mk_eq_cls (Tm.symm _ (Δ.graphReading.path p).1
    (Δ.graphReading.path p').1 s) _ ?_)
  rw [Δ.graphReading_path, Δ.graphReading_path]; rfl

private theorem cls_inv
    (hs : Δ.Has s (.id (Coef.pathTy S a b) (quote S p) (quote S p'))) :
    Cell.inv₂ (quotedCell s hs) = quotedCell (p := p.symm) (q := p'.symm) _ hs.compI := by
  refine mk_eq_cls (p := p.symm) (q := p'.symm) (Tm.compI _ _ _ (Δ.graphReading.path p).1
    (Δ.graphReading.path p').1 s) _ ?_
  rw [Δ.graphReading_path, Δ.graphReading_path]; rfl

private theorem cls_right (q : BasePath X.graph b c)
    (hs : Δ.Has s (.id (Coef.pathTy S a b) (quote S p) (quote S p'))) :
    Cell.right (Δ.graphReading.path q) (quotedCell s hs) =
      quotedCell (p := p.trans q) (q := p'.trans q) _ (Has.compR (Derivable.quote Δ.ok q) hs) := by
  refine mk_eq_cls (p := p.trans q) (q := p'.trans q) (Tm.compR _ _ _ _ (Δ.graphReading.path q).1
    (Δ.graphReading.path p).1 (Δ.graphReading.path p').1 s) _ ?_
  rw [Δ.graphReading_path, Δ.graphReading_path, Δ.graphReading_path]; rfl

private theorem cls_left (p : BasePath X.graph a b)
    (ht : Δ.Has t (.id (Coef.pathTy S b c) (quote S q) (quote S q'))) :
    Cell.left (Δ.graphReading.path p) (quotedCell t ht) =
      quotedCell (p := p.trans q) (q := p.trans q') _ (Has.compL (Derivable.quote Δ.ok p) ht) := by
  refine mk_eq_cls (p := p.trans q) (q := p.trans q') (Tm.compL _ _ _ _ (Δ.graphReading.path p).1
    (Δ.graphReading.path q).1 (Δ.graphReading.path q').1 t) _ ?_
  rw [Δ.graphReading_path, Δ.graphReading_path, Δ.graphReading_path]; rfl

end Operations

theorem World.graphReading_law (Δ : World S X.rel) {p q : BasePath X.graph v w} (s : Law p q) :
    Δ.graphReading.law s = quotedCell (lawTerm S s) (Δ.lawTerm_ok s) := by
  induction s with
  | rfl p =>
      exact mk_eq_cls (Exp.refl (Δ.graphReading.path p).1) _ (congrArg _ (Δ.graphReading_path p))
  | sym s ih => exact (congrArg (fun η => CategoryTheory.inv η) ih).trans (cls_symm _)
  | tr s t ih ih' => exact (congrArg₂ (· ≫ ·) ih ih').trans (cls_trans _ _)
  | symm_congr s ih => exact (congrArg Cell.inv₂ ih).trans (cls_inv _)
  | @trans_congr _ _ _ p p' q q' s t ih ih' =>
      exact (congrArg₂ (fun η θ => Cell.right (Δ.graphReading.path q) η ≫
        Cell.left (Δ.graphReading.path p') θ) ih ih').trans
          ((congrArg₂ (· ≫ ·) (cls_right q _) (cls_left p' _)).trans (cls_trans _ _))
  | assoc p q r =>
      refine mk_eq_cls (p := (p.trans q).trans r) (q := p.trans (q.trans r))
        (Tm.assoc _ _ _ _ _ (Δ.graphReading.path p).1 (Δ.graphReading.path q).1
          (Δ.graphReading.path r).1) _ ?_
      rw [Δ.graphReading_path, Δ.graphReading_path, Δ.graphReading_path]; rfl
  | refl_trans p =>
      rw [Reading.law]
      refine mk_eq_cls (p := (BasePath.refl _).trans p) (q := p)
        (Tm.lunit _ _ _ (Δ.graphReading.path p).1) _ ?_
      rw [Δ.graphReading_path]; rfl
  | trans_refl p =>
      rw [Reading.law]
      refine mk_eq_cls (p := p.trans (.refl _)) (q := p)
        (Tm.runit _ _ _ (Δ.graphReading.path p).1) _ ?_
      rw [Δ.graphReading_path]; rfl
  | trans_symm p =>
      refine mk_eq_cls (p := p.trans p.symm) (q := .refl _)
        (Tm.rinv _ _ _ (Δ.graphReading.path p).1) _ ?_
      rw [Δ.graphReading_path]; rfl
  | symm_trans p =>
      refine mk_eq_cls (p := p.symm.trans p) (q := .refl _)
        (Tm.linv _ _ _ (Δ.graphReading.path p).1) _ ?_
      rw [Δ.graphReading_path]; rfl

private theorem quote_wk (p : BasePath X.graph v w) : (quote S p).wk = quote S p := by
  rw [Exp.wk, Exp.ren_eq_subst, quote_subst]

/-- **The complex inside the base type.**  A cell is the path of its relation. -/
noncomputable def World.reading (Δ : World S X.rel) : Reading₂ X (PointOf Δ .base) where
  toReading := Δ.graphReading
  cell _ _ c := quotedCell (.rel (X.left c) (X.right c)) (.rel Δ.ok ⟨c, rfl, rfl⟩)

/-- The cell of a derivation is that of its term. -/
theorem World.reading_der (Δ : World S X.rel) {p q : BasePath X.graph v w} (d : Deriv X p q) :
    Δ.reading.der d = quotedCell (derivTerm S d) (Δ.derivTerm_ok d) := by
  induction d with
  | law h => exact Δ.graphReading_law _
  | cell c => rfl
  | symm d ih => exact (congrArg (fun η => CategoryTheory.inv η) ih).trans (cls_symm _)
  | trans d e ih ih' => exact (congrArg₂ (· ≫ ·) ih ih').trans (cls_trans _ _)
  | @hcomp _ _ _ p p' q q' d e ih ih' =>
      have h := (congrArg₂ (fun η θ => Cell.right (Δ.graphReading.path q) η ≫
        Cell.left (Δ.graphReading.path p') θ) ih ih').trans
          ((congrArg₂ (· ≫ ·) (cls_right q _) (cls_left p' _)).trans (cls_trans _ _))
      refine h.trans (mk_eq_cls (p := p.trans q) (q := p'.trans q') _ _ ?_)
      simp only [Tm.compL, Tm.compR, Tm.ap, Tm.onL, Tm.onR, Tm.trans_wk, quote_wk]
      rfl
  | inv d ih => exact (congrArg Cell.inv₂ ih).trans (cls_inv _)

end ComputationalPaths.DependentPath
