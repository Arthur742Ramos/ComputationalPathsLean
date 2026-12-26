/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseLoops
import ComputationalPaths.Path.TypeTheory.DependentPath.UniversePaths

/-!
# The triangle rule for codes is exactly what a universe needs

Take a calculus with the triangle rule for pairs, without functions.  If it has a universe, then the
cells generate all paths between base paths if and only if it has the triangle rule for codes
(`cells_generate_iff_codeTriangle`).  One direction is `Families.Generating.exists_derivTerm`, and
the other one is the path of `UniverseLoops.lean` that no derivation gives.

With functions only the first direction is proved here.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement TwoComplex

universe u

/-- **When the cells generate all paths between paths, with a universe.**  Take a 2-complex with a
vertex, and a calculus with the triangle rule for pairs, without functions, without the rule for
sets and without a triangle of its own for every term.  Every closed path between two base paths is
connected to the term of a derivation if and only if the calculus, in case it has a universe, has
the triangle rule for codes. -/
theorem cells_generate_iff_codeTriangle {X : TwoComplex.{u}} {S : Families.{u} X.graph}
    (hT : S.Triangle) (hF : ¬ S.Functions) (hs : ¬ S.Sets) (hA : ¬ S.TriangleAll)
    (v₀ : X.graph.Vertex) :
    (∀ {v w : X.graph.Vertex} {p q : BasePath X.graph v w} {t : Tm S},
      IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t → ∃ d : Deriv X p q,
        Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d) t) ↔
      (S.Universe → S.CodeTriangle) := by
  refine ⟨fun h hU => ?_, fun h _ _ _ _ _ t => Families.Generating.exists_derivTerm
    ⟨⟨hT, fun hF' => absurd hF' hF⟩, h, hA, hs⟩ t⟩
  by_contra hC
  obtain ⟨d, hd⟩ := h (packLoop_ok (R := X.rel) hU v₀)
  exact not_cells_generate_of_universe hF hC hs v₀ d hd

end ComputationalPaths.DependentPath
