/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.TwoComplex.Named
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Apart

/-!
# Cells with the same sides

The calculus has a path between the two sides of a cell.  So it cannot tell apart two cells with
the same sides, and `hom₂EquivTwoPathGenerating` needs the condition that there are none
(`derivations_apart_iff_universe`).  This is not a limit on the 2-complexes that the calculus can
describe.  Give each cell a name, as an edge in the graph (`TwoComplex.named`).  A cell `c` is then
a path from its left side to `name c`, followed by one from `name c` to its right side.

The calculus may have functions, a univalent universe and natural numbers.  It has the rules of
`Families.Generating`, so the cells generate all paths between base paths.

* `hom₂EquivNamed`: **for every 2-complex**, the closed paths between two base paths, in the
  calculus with names, are exactly the derivations.
* `piTwoEquivNamed`: the closed paths from the trivial path to itself are the second homotopy group.
* `nonempty_namedTwoPath_iff`: names add no equalities between base paths.
* `spheresTwoPath`: an example.  For a set `K` of cells that all have the trivial path as both
  sides, these paths are the free abelian group on `K`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath TwoComplex Corner

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.named.graph} {v w : X.graph.Vertex}
  (hS : S.Generating)

/-- **For every 2-complex the closed paths between two base paths are the derivations between
them**, in the calculus where each cell has a name, with functions, a universe and numbers or
without them. -/
noncomputable def hom₂EquivNamed (p q : BasePath X.graph v w) :
    Hom₂ X p q ≃ TwoPath S X.named.rel (toNamed p) (toNamed q) :=
  (namedEquiv p q).trans (hom₂EquivTwoPathGenerating hS named_apart)

/-- The path of a derivation is the term that has, for each cell, the two paths through its name. -/
theorem hom₂EquivNamed_mk {p q : BasePath X.graph v w} (d : Deriv X p q) :
    hom₂EquivNamed hS p q (.mk d) = .mk (derivTerm S d.toNamed) (derivTerm_isPath d.toNamed) := rfl

/-- **For every 2-complex the closed paths from the trivial path to itself are the second homotopy
group**, in the calculus where each cell has a name. -/
noncomputable def piTwoEquivNamed (v : X.graph.Vertex) :
    PiTwo X v ≃ TwoPath S X.named.rel (.refl (G := X.named.graph) v)
      (.refl (G := X.named.graph) v) :=
  hom₂EquivNamed hS (.refl v) (.refl v)

/-- Composition of paths between paths is the sum in the second homotopy group. -/
theorem piTwoEquivNamed_symm_trans {v : X.named.graph.Vertex} {s t : Tm S}
    (hs : IsPath₂ X.named.rel (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v)) s)
    (ht : IsPath₂ X.named.rel (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v)) t) :
    (piTwoEquivNamed hS v).symm (.mk (Tm.trans (.id .base (.vertex v) (.vertex v))
      (quote S (.refl v)) (quote S (.refl v)) (quote S (.refl v)) s t)
        (World.Has.trans₂ (Δ := .empty S X.named.rel) hs ht)) =
      (piTwoEquivNamed hS v).symm (.mk s hs) + (piTwoEquivNamed hS v).symm (.mk t ht) :=
  (congrArg (piTwoNamed X v).symm
    (piTwoEquivTwoPathGenerating_symm_trans hS named_apart hs ht)).trans (map_add (piTwoNamed X v).symm _ _)

include hS in
/-- Names add no equalities: two base paths of `X` have a closed path between them exactly if they
are equal in the groupoid that `X` presents. -/
theorem nonempty_namedTwoPath_iff {p q : BasePath X.graph v w} :
    Nonempty (TwoPath S X.named.rel (toNamed p) (toNamed q)) ↔ BaseEqR X.rel p q := by
  rw [← (hom₂EquivNamed hS p q).nonempty_congr, nonempty_hom₂_iff, arr_eq_iff]

/-- **Example.**  For cells `K` that all have the trivial path as both sides, the closed paths from
the trivial path to itself are the free abelian group on `K`. -/
noncomputable def spheresTwoPath (K : Type u) {S : Families.{u} (spheres K).named.graph}
    (hS : S.Generating) : (K →₀ ℤ) ≃ TwoPath S (spheres K).named.rel
      (.refl (G := (spheres K).named.graph) PUnit.unit)
      (.refl (G := (spheres K).named.graph) PUnit.unit) :=
  (spheresPiTwo K).symm.toEquiv.trans (piTwoEquivNamed hS _)

end ComputationalPaths.DependentPath
