/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ShapeCrossing
import ComputationalPaths.Path.TypeTheory.DependentPath.UniversePaths

/-!
# The exact condition for calculi without functions

Take a calculus without functions and without the rule for sets, with a universe or without one.
The cells generate all paths between base paths if and only if the calculus has the triangle rule
for pairs, has no triangle of its own for every term, and has the triangle rule for codes in case it
has a universe (`cells_generate_iff_of_not_functions`).  This contains `cells_generate_iff`, where
there is no universe.

One direction is `Families.Generating.exists_derivTerm`.  For the other one each missing rule gives
a path that no derivation gives: the path of `UniverseLoops.lean` for codes, and the paths of
`ShapeCrossing.lean` for pairs.  `cells_generate_iff_codeTriangle` is the part about the universe.

With functions and a universe together the condition is exact too; that needs a larger model and is
proved in `Corner/Exact.lean` (`cells_generate_iff_generating`).  The calculi here have
no natural numbers.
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
    (hN : ¬ S.Numbers) (v₀ : X.graph.Vertex) :
    (∀ {v w : X.graph.Vertex} {p q : BasePath X.graph v w} {t : Tm S},
      IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t → ∃ d : Deriv X p q,
        Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d) t) ↔
      (S.Universe → S.CodeTriangle) := by
  refine ⟨fun h hU => ?_, fun h _ _ _ _ _ t => Families.Generating.exists_derivTerm
    ⟨⟨hT, fun hF' => absurd hF' hF⟩, h, fun hF' => absurd hF' hF, hA, hs,
      fun hF' => absurd hF' hF⟩ t⟩
  by_contra hC
  obtain ⟨d, hd⟩ := h (packLoop_ok (R := X.rel) hU v₀)
  exact not_cells_generate_of_universe hF hC hs hN v₀ d hd

/-- **The exact condition without functions.**  Take a 2-complex with a vertex, and a calculus
without functions and without the rule for sets.  It may have a universe.  Every closed path between
two base paths is connected to the term of a derivation if and only if the calculus has the triangle
rule for pairs, no triangle of its own for every term, and, if it has a universe, the triangle rule
for codes. -/
theorem cells_generate_iff_of_not_functions {X : TwoComplex.{u}} {S : Families.{u} X.graph}
    (hF : ¬ S.Functions) (hs : ¬ S.Sets) (hN : ¬ S.Numbers) (v₀ : X.graph.Vertex) :
    (∀ {v w : X.graph.Vertex} {p q : BasePath X.graph v w} {t : Tm S},
      IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t → ∃ d : Deriv X p q,
        Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d) t) ↔
      S.Triangle ∧ ¬ S.TriangleAll ∧ (S.Universe → S.CodeTriangle) := by
  refine ⟨fun h => ?_, fun ⟨hT, hA, hC⟩ =>
    (cells_generate_iff_codeTriangle hT hF hs hA hN v₀).2 hC⟩
  have hT : S.Triangle := by
    by_contra hT
    obtain ⟨t, ht, n⟩ := not_cells_generate_of_not_triangle hF hs hN hT v₀
    obtain ⟨d, hd⟩ := h ht
    exact n d hd
  have hA : ¬ S.TriangleAll := fun hA => by
    obtain ⟨t, ht, n⟩ := not_cells_generate_of_triangleAll hF hs hN hT hA v₀
    obtain ⟨d, hd⟩ := h ht
    exact n d hd
  exact ⟨hT, hA, (cells_generate_iff_codeTriangle hT hF hs hA hN v₀).1 h⟩

end ComputationalPaths.DependentPath
