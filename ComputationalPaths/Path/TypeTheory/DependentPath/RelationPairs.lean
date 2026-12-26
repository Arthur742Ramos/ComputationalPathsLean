/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Apart

/-!
# Presentations by a set of pairs of paths

A presentation is often given as a graph with relations, that is, a set of pairs of parallel paths.
Each pair is then one cell, so no two cells have the same sides.  For such presentations the
theorems about the dependent calculus need no condition on the cells.

* `TwoComplex.ofRelations`: the 2-complex with one cell for each related pair.
* `TwoPath.ofDerivation`: the closed path of a derivation from the relations.
* `derivationsEquivTwoPath`: **the closed paths between two base paths are exactly the derivations
  between them**, in every calculus with the rules of `Families.Generating`, so also with functions,
  a univalent universe and natural numbers.
* `exactly_derivations_iff`: these rules are needed for this, one by one, if the graph has a vertex
  and the calculus has neither the rule for sets nor a triangle of its own for every term.

Closed paths are taken up to paths between them, and derivations up to the laws of a 2-groupoid.
For 2-complexes in which several cells have the same sides see `hom₂EquivNamed`.
-/

namespace ComputationalPaths

open TypedPath

universe u

/-- The 2-complex of a set of relations.  There is one cell for each related pair of paths. -/
abbrev TwoComplex.ofRelations {G : Graph.{u}} (R : Relations G) : TwoComplex.{u} where
  graph := G
  Cell v w := { c : BasePath G v w × BasePath G v w // R v w c.1 c.2 }
  left c := c.1.1
  right c := c.1.2

/-- The relations that the cells give are the given ones. -/
theorem TwoComplex.ofRelations_rel {G : Graph.{u}} (R : Relations G) :
    (TwoComplex.ofRelations R).rel = R := by
  funext v w p q
  exact propext ⟨fun ⟨c, hp, hq⟩ => hp ▸ hq ▸ c.2, fun h => ⟨⟨(p, q), h⟩, rfl, rfl⟩⟩

/-- No two cells have the same sides. -/
theorem TwoComplex.ofRelations_apart {G : Graph.{u}} (R : Relations G) ⦃v w : G.Vertex⦄
    (c c' : (TwoComplex.ofRelations R).Cell v w)
    (hl : (TwoComplex.ofRelations R).left c = (TwoComplex.ofRelations R).left c')
    (hr : (TwoComplex.ofRelations R).right c = (TwoComplex.ofRelations R).right c') : c = c' :=
  Subtype.ext (Prod.ext hl hr)

namespace DependentPath

open TwoComplex Corner

variable {G : Graph.{u}} {R : Relations G} {S : Families.{u} G} {v w : G.Vertex}
  {p q : BasePath G v w}

/-- The term of a derivation from the relations is a path between paths. -/
theorem derivationTerm_isPath (d : Deriv (ofRelations R) p q) :
    IsPath₂ R (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d) := by
  have h := derivTerm_isPath (S := S) d
  rwa [ofRelations_rel] at h

/-- **Two derivations from the relations are equal exactly when their terms are connected**, with
functions, a univalent universe and numbers or without them. -/
theorem same₂_iff_derivEq (hs : ¬ S.Sets) (hA : ¬ S.TriangleAll)
    {d e : Deriv (ofRelations R) p q} : Same₂ R (.vertex v) (.vertex w) (quote S p) (quote S q)
      (derivTerm S d) (derivTerm S e) ↔ DerivEq d e := by
  have h : Same₂ (ofRelations R).rel (.vertex v) (.vertex w) (quote S p) (quote S q)
      (derivTerm S d) (derivTerm S e) ↔ DerivEq d e :=
    ⟨derivEq_of_same₂_universe (X := ofRelations R) hs hA (ofRelations_apart R),
      connected_of_derivEq⟩
  rwa [ofRelations_rel] at h

/-- The closed path of a derivation from the relations, up to equality on both sides. -/
noncomputable def TwoPath.ofDerivation : Hom₂ (ofRelations R) p q → TwoPath S R p q :=
  Quotient.lift (fun d => .mk (derivTerm S d) (derivationTerm_isPath d)) fun d e h =>
    Quotient.sound (by
      have k := connected_of_derivEq (S := S) h
      rwa [ofRelations_rel] at k)

theorem TwoPath.ofDerivation_mk (d : Deriv (ofRelations R) p q) :
    TwoPath.ofDerivation (S := S) (.mk d) = .mk (derivTerm S d) (derivationTerm_isPath d) := rfl

/-- Different derivations have different closed paths. -/
theorem TwoPath.ofDerivation_injective (hs : ¬ S.Sets) (hA : ¬ S.TriangleAll) :
    Function.Injective (TwoPath.ofDerivation : Hom₂ (ofRelations R) p q → TwoPath S R p q) :=
  fun d e h => by
    induction d using Hom₂.ind with | _ d =>
    induction e using Hom₂.ind with | _ e =>
    exact Hom₂.mk_eq_iff.2 ((same₂_iff_derivEq hs hA).1 (Quotient.exact (s := ⟨_, _⟩) h))

/-- Every closed path comes from a derivation exactly if each term is connected to one. -/
theorem TwoPath.ofDerivation_surjective_iff :
    Function.Surjective (TwoPath.ofDerivation : Hom₂ (ofRelations R) p q → TwoPath S R p q) ↔
      ∀ {t : Tm S}, IsPath₂ R (.vertex v) (.vertex w) (quote S p) (quote S q) t →
        ∃ d : Deriv (ofRelations R) p q, Same₂ R (.vertex v) (.vertex w) (quote S p) (quote S q)
          (derivTerm S d) t := by
  constructor
  · intro h t ht
    obtain ⟨d, hd⟩ := h (.mk t ht)
    induction d using Hom₂.ind with | _ d => exact ⟨d, Quotient.exact (s := ⟨_, _⟩) hd⟩
  · intro h t
    induction t using Quotient.ind with | _ t =>
    obtain ⟨d, hd⟩ := h t.2
    exact ⟨.mk d, Quotient.sound hd⟩

/-- Every closed path between two base paths comes from the relations, in every calculus with the
rules of `Families.Generating`. -/
theorem Families.Generating.exists_derivation (hS : S.Generating) {t : Tm S}
    (h : IsPath₂ R (.vertex v) (.vertex w) (quote S p) (quote S q) t) :
    ∃ d : Deriv (ofRelations R) p q, Same₂ R (.vertex v) (.vertex w) (quote S p) (quote S q)
      (derivTerm S d) t := by
  have k := fun h => hS.exists_derivTerm (X := ofRelations R) (p := p) (q := q) (t := t) h
  rw [ofRelations_rel] at k
  exact k h

/-- **The closed paths between two base paths are exactly the derivations from the relations**, up
to the laws of a 2-groupoid.  The calculus has the rules of `Families.Generating`.  It may have
functions, a univalent universe and natural numbers.  There is no condition on the relations. -/
noncomputable def derivationsEquivTwoPath (hS : S.Generating) (p q : BasePath G v w) :
    Hom₂ (ofRelations R) p q ≃ TwoPath S R p q :=
  .ofBijective TwoPath.ofDerivation ⟨TwoPath.ofDerivation_injective hS.noSets hS.noTriangleAll,
    TwoPath.ofDerivation_surjective_iff.2 hS.exists_derivation⟩

/-- **The rules are needed too.**  Take a graph with a vertex and any relations, and a calculus with
neither the rule for sets nor a triangle of its own for every term.  The closed paths between base
paths are exactly the derivations if and only if the calculus has the triangle rule for pairs,
exactly one of the two value rules for extensionality if it has functions, and the triangle rule for
codes if it has a universe. -/
theorem exactly_derivations_iff (hs : ¬ S.Sets) (hA : ¬ S.TriangleAll) (v₀ : G.Vertex) :
    (∀ {v w : G.Vertex} (p q : BasePath G v w), Function.Bijective
      (TwoPath.ofDerivation : Hom₂ (ofRelations R) p q → TwoPath S R p q)) ↔ S.Generating := by
  refine ⟨fun h => (cells_generate_iff_generating (X := ofRelations R) hs hA v₀).1 ?_,
    fun hS _ _ p q => (derivationsEquivTwoPath hS p q).bijective⟩
  rw [ofRelations_rel]
  exact fun ht => TwoPath.ofDerivation_surjective_iff.1 (h _ _).2 ht

end DependentPath

end ComputationalPaths
