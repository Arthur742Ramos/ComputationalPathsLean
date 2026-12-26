/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotApart

/-!
# Counts decide equality of paths between paths

A closed path between two base paths uses each cell at each place some number of times, with sign.
Without functions these counts can be read off the term (`cellUses`).  With functions the counts
that the model gives depend on the space, so here the count is that of the derivation from which the
path comes.  There is one, and its counts do not depend on the choice.

The assumptions are those of `hom₂EquivTwoPath`: the cells generate all paths between base paths
(`Families.Cellular`), and no two cells have the same sides.

* `cellCount`: how often a closed path between two base paths uses each cell at each place.
* `connected_iff_cellCount`: **two closed paths between paths are connected exactly when they use
  each cell equally often at each place**, with functions or without.
* `exists_cellCount_iff`: the counts that occur are those with boundary `edges p - edges q`.
* `cellCount_derivTerm`, `cellCount_rel`, `cellCount_refl`, `cellCount_symm`, `cellCount_trans`: the
  count of a derivation is its number of uses, a cell counts once, and counts add up.
* `cellCount_eq_cellUses`: without functions it is the count that is read off the term.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement TwoComplex

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {v w : X.graph.Vertex}
  {p q r : BasePath X.graph v w} {s t : Tm S}

section

variable (hS : S.Cellular)
  (hX : ∀ ⦃a b⦄ (c c' : X.Cell a b), X.left c = X.left c' → X.right c = X.right c' → c = c')

/-- How often a closed path between two base paths uses each cell at each place, seen from `v`. -/
noncomputable def cellCount
    (hs : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) s) : X.Chain X.Cell v :=
  ((hom₂EquivTwoPath hS hX).symm (.mk s hs)).uses

include hS hX in
/-- **Two closed paths between paths are connected exactly when they use each cell equally often
at each place**, in every calculus for which the cells generate them, with functions or without.  No
two cells may have the same sides. -/
theorem connected_iff_cellCount
    (hs : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) s)
    (ht : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t) :
    Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) s t ↔
      cellCount hS hX hs = cellCount hS hX ht := by
  constructor
  · intro h
    exact congrArg (fun a => ((hom₂EquivTwoPath hS hX).symm a).uses)
      (Quotient.sound (s := ⟨_, _⟩) h)
  · intro h
    exact Quotient.exact (s := ⟨_, _⟩)
      ((hom₂EquivTwoPath hS hX).symm.injective (Hom₂.uses_injective h))

/-- The count of the term of a derivation is the number of uses of the cells. -/
theorem cellCount_derivTerm (d : Deriv X p q)
    (h : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d)) :
    cellCount hS hX h = uses d :=
  congrArg Hom₂.uses ((hom₂EquivTwoPath hS hX).symm_apply_apply (.mk d))

/-- The counts that occur are the counts of cells whose boundary is the difference of the two
paths. -/
theorem exists_cellCount_iff {c : X.Chain X.Cell v} :
    (∃ (t : Tm S) (ht : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t),
      cellCount hS hX ht = c) ↔ boundary c = edges p - edges q := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact Hom₂.boundary_uses _
  · intro h
    obtain ⟨d, rfl⟩ := exists_uses_iff.2 h
    exact ⟨_, derivTerm_isPath d, cellCount_derivTerm hS hX d _⟩

/-- A cell counts once, at the start. -/
theorem cellCount_rel (c : X.Cell v w) (h : IsPath₂ X.rel (.vertex v) (.vertex w)
      (quote S (X.left c)) (quote S (X.right c)) (.rel (X.left c) (X.right c))) :
    cellCount hS hX h = Finsupp.single ⟨v, w, c, arr (.refl v)⟩ 1 :=
  cellCount_derivTerm hS hX (.cell c) h

private theorem eq_uses (hs : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) s)
    {d : Deriv X p q} (k : Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q)
      (derivTerm S d) s) : cellCount hS hX hs = uses d :=
  ((connected_iff_cellCount hS hX (derivTerm_isPath d) hs).1 k).symm.trans
    (cellCount_derivTerm hS hX d _)

/-- One path between paths after another: the counts add up. -/
theorem cellCount_trans (hs : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) s)
    (ht : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S q) (quote S r) t)
    (h : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S r)
      (Tm.trans (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q) (quote S r) s t)) :
    cellCount hS hX h = cellCount hS hX hs + cellCount hS hX ht := by
  obtain ⟨d, k⟩ := exists_connected_derivTerm hS hs
  obtain ⟨d', k'⟩ := exists_connected_derivTerm hS ht
  have e : Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S r) (derivTerm S (d.trans d'))
      (Tm.trans (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q) (quote S r) s t) :=
    Connected.trans₂ (Δ := .empty S X.rel) k k'
  rw [eq_uses hS hX _ e, eq_uses hS hX hs k, eq_uses hS hX ht k', uses]

/-- The reverse of a path between paths: the counts change sign. -/
theorem cellCount_symm (hs : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) s)
    (h : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S q) (quote S p)
      (Tm.symm (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q) s)) :
    cellCount hS hX h = -cellCount hS hX hs := by
  obtain ⟨d, k⟩ := exists_connected_derivTerm hS hs
  have e : Same₂ X.rel (.vertex v) (.vertex w) (quote S q) (quote S p) (derivTerm S d.symm)
      (Tm.symm (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q) s) :=
    Connected.symm₂ (Δ := .empty S X.rel) k
  rw [eq_uses hS hX _ e, eq_uses hS hX hs k, uses]

/-- The trivial path between paths uses no cell. -/
theorem cellCount_refl
    (h : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S p) (.refl (quote S p))) :
    cellCount hS hX h = 0 := by
  have e := (connected_iff_cellCount hS hX (World.Has.trans₂ (Δ := .empty S X.rel) h h) h).1
    (Connected.refl_trans₂ (Δ := .empty S X.rel) h)
  exact left_eq_add.1 (e.symm.trans (cellCount_trans hS hX h h _))

/-- Without functions the count is the one that is read off the term. -/
theorem cellCount_eq_cellUses (hF : ¬ S.Functions)
    (hs : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) s) :
    cellCount hS hX hs = cellUses v s := by
  obtain ⟨d, k⟩ := exists_connected_derivTerm hS hs
  rw [eq_uses hS hX hs k, ← Connected.cellUses_eq ⟨hF, hS.noUniverse, hS.noSets, hS.noNumbers⟩ k,
    cellUses_derivTerm hX]

end

end ComputationalPaths.DependentPath
