/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.TwoComplex.Coherence
import ComputationalPaths.Path.TypeTheory.DependentPath.PathCells

/-!
# The terms of the groupoid laws of base paths

A use of the groupoid laws between two base paths has a term in the dependent calculus, a path
between their quotations.  It uses no relations.

* `lawTerm`: the term.
* `lawTerm_ok`: it is typed, over any relations.
* `lawTerm_subst`: it has no variables.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {a b c : G.Vertex}

/-- The empty world. -/
def World.empty (S : Families.{u} G) (R : Relations G) : World S R := ⟨[], .nil⟩

/-- The type of paths between two vertices. -/
abbrev Coef.pathTy (S : Families.{u} G) (a b : G.Vertex) : Ty S := .id .base (.vertex a) (.vertex b)

/-- The term of a use of the groupoid laws. -/
def lawTerm (S : Families.{u} G) :
    {a b : G.Vertex} → {p q : BasePath G a b} → Law p q → Tm S
  | _, _, _, _, .rfl p => .refl (quote S p)
  | a, b, q, p, .sym s => .symm (Coef.pathTy S a b) (quote S p) (quote S q) (lawTerm S s)
  | a, b, p, r, .tr (q := q) s t =>
      .trans (Coef.pathTy S a b) (quote S p) (quote S q) (quote S r) (lawTerm S s) (lawTerm S t)
  | _, _, _, _, @Law.symm_congr _ a b p q s =>
      .compI .base (.vertex a) (.vertex b) (quote S p) (quote S q) (lawTerm S s)
  | _, _, _, _, @Law.trans_congr _ a b c p p' q q' s t =>
      .trans (Coef.pathTy S a c) (quote S (p.trans q)) (quote S (p'.trans q))
        (quote S (p'.trans q'))
        (.compR .base (.vertex a) (.vertex b) (.vertex c) (quote S q) (quote S p) (quote S p')
          (lawTerm S s))
        (.compL .base (.vertex a) (.vertex b) (.vertex c) (quote S p') (quote S q) (quote S q')
          (lawTerm S t))
  | _, _, _, _, @Law.assoc _ a b c d p q r =>
      .assoc .base (.vertex a) (.vertex b) (.vertex c) (.vertex d) (quote S p) (quote S q)
        (quote S r)
  | a, b, _, _, .refl_trans p => .lunit .base (.vertex a) (.vertex b) (quote S p)
  | a, b, _, _, .trans_refl p => .runit .base (.vertex a) (.vertex b) (quote S p)
  | _, _, _, _, @Law.trans_symm _ a b p => .rinv .base (.vertex a) (.vertex b) (quote S p)
  | _, _, _, _, @Law.symm_trans _ a b p => .linv .base (.vertex a) (.vertex b) (quote S p)

theorem quote_ok (p : BasePath G a b) : (empty S R).Has (quote S p) (Coef.pathTy S a b) :=
  .quote .nil p

/-- The term of a use of the laws is a path between the two sides, in every world. -/
theorem World.lawTerm_ok (Δ : World S R) {p q : BasePath G a b} (s : Law p q) :
    Δ.Has (lawTerm S s) (.id (Coef.pathTy S a b) (quote S p) (quote S q)) := by
  have quote_ok {a b : G.Vertex} (p : BasePath G a b) :
      Δ.Has (quote S p) (Coef.pathTy S a b) := .quote Δ.ok p
  induction s with
  | rfl p => exact (quote_ok p).refl₁
  | sym _ ih => exact ih.symm₂
  | tr _ _ ih ih' => exact ih.trans₂ ih'
  | symm_congr _ ih => exact ih.compI
  | @trans_congr _ _ _ p p' q q' _ _ ih ih' =>
      exact ((quote_ok q).compR ih).trans₂ ((quote_ok p').compL ih')
  | assoc p q r => exact (quote_ok p).assoc (quote_ok q) (quote_ok r)
  | refl_trans p => exact (quote_ok p).lunit
  | trans_refl p => exact (quote_ok p).runit
  | trans_symm p => exact (quote_ok p).rinv
  | symm_trans p => exact (quote_ok p).linv

/-- The term of a use of the laws is a closed path between the two sides. -/
theorem lawTerm_ok {p q : BasePath G a b} (s : Law p q) :
    (empty S R).Has (lawTerm S s) (.id (Coef.pathTy S a b) (quote S p) (quote S q)) :=
  World.lawTerm_ok _ s

/-- The term of a use of the laws has no variables. -/
theorem lawTerm_subst {p q : BasePath G a b} (s : Law p q) (σ : Nat → Tm S) :
    (lawTerm S s).subst σ = lawTerm S s := by
  induction s with
  | rfl p => simp only [lawTerm, Exp.subst, quote_subst]
  | sym _ ih => simp only [lawTerm, Tm.symm_subst, Exp.subst, quote_subst, ih]
  | tr _ _ ih ih' => simp only [lawTerm, Tm.trans_subst, Exp.subst, quote_subst, ih, ih']
  | symm_congr _ ih => simp only [lawTerm, Tm.compI_subst, Exp.subst, quote_subst, ih]
  | trans_congr _ _ ih ih' =>
      simp only [lawTerm, Tm.trans_subst, Tm.compL_subst, Tm.compR_subst, Exp.subst, quote_subst,
        ih, ih']
  | assoc => simp only [lawTerm, Tm.assoc_subst, Exp.subst, quote_subst]
  | refl_trans => simp only [lawTerm, Tm.lunit_subst, Exp.subst, quote_subst]
  | trans_refl => simp only [lawTerm, Tm.runit_subst, Exp.subst, quote_subst]
  | trans_symm => simp only [lawTerm, Tm.rinv_subst, Exp.subst, quote_subst]
  | symm_trans => simp only [lawTerm, Tm.linv_subst, Exp.subst, quote_subst]

end ComputationalPaths.DependentPath
