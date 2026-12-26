/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Apart

/-!
# Counts decide equality of paths between paths

A closed path between two base paths uses each cell at each place some number of times, with sign.
Without functions, a universe and numbers these counts can be read off the term (`cellUses`).  In
general the count here is that of the derivation from which the path comes.  There is one, and its
counts do not depend on the choice.

The assumptions are those of `hom₂EquivTwoPathGenerating`: the calculus has the rules of
`Families.Generating`, so the cells generate all paths between base paths, and no two cells have the
same sides.  It may have functions, a univalent universe and natural numbers.  With a name for each
cell the second assumption holds for every 2-complex (`named_apart`).

* `cellCount`: how often a closed path between two base paths uses each cell at each place.
* `connected_iff_cellCount`: **two closed paths between paths are connected exactly when they use
  each cell equally often at each place**.
* `exists_cellCount_iff`: the counts that occur are those with boundary `edges p - edges q`.
* `cellCount_derivTerm`, `cellCount_rel`, `cellCount_refl`, `cellCount_symm`, `cellCount_trans`: the
  count of a derivation is its number of uses, a cell counts once, and counts add up.
* `cellCount_eq_cellUses`: without functions, a universe and numbers it is the count that is read
  off the term.
* `exists_cellUses_ne_of_numbers`, `exists_cellUses_ne_of_universe`: with numbers, or with a
  universe, `cellUses` takes different values on connected terms, so there it is not the count.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement TwoComplex Corner

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {v w : X.graph.Vertex}
  {p q r : BasePath X.graph v w} {s t : Tm S}

section

variable (hS : S.Generating)
  (hX : ∀ ⦃a b⦄ (c c' : X.Cell a b), X.left c = X.left c' → X.right c = X.right c' → c = c')

/-- How often a closed path between two base paths uses each cell at each place, seen from `v`. -/
noncomputable def cellCount
    (hs : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) s) : X.Chain X.Cell v :=
  ((hom₂EquivTwoPathGenerating hS hX).symm (.mk s hs)).uses

include hS hX in
/-- **Two closed paths between paths are connected exactly when they use each cell equally often
at each place**, in every calculus with the rules of `Families.Generating`, with functions, a
universe and numbers or without them.  No two cells may have the same sides. -/
theorem connected_iff_cellCount
    (hs : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) s)
    (ht : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t) :
    Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) s t ↔
      cellCount hS hX hs = cellCount hS hX ht := by
  constructor
  · intro h
    exact congrArg (fun a => ((hom₂EquivTwoPathGenerating hS hX).symm a).uses)
      (Quotient.sound (s := ⟨_, _⟩) h)
  · intro h
    exact Quotient.exact (s := ⟨_, _⟩)
      ((hom₂EquivTwoPathGenerating hS hX).symm.injective (Hom₂.uses_injective h))

/-- The count of the term of a derivation is the number of uses of the cells. -/
theorem cellCount_derivTerm (d : Deriv X p q)
    (h : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d)) :
    cellCount hS hX h = uses d :=
  congrArg Hom₂.uses ((hom₂EquivTwoPathGenerating hS hX).symm_apply_apply (.mk d))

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
  obtain ⟨d, k⟩ := hS.exists_derivTerm hs
  obtain ⟨d', k'⟩ := hS.exists_derivTerm ht
  have e : Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S r) (derivTerm S (d.trans d'))
      (Tm.trans (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q) (quote S r) s t) :=
    Connected.trans₂ (Δ := .empty S X.rel) k k'
  rw [eq_uses hS hX _ e, eq_uses hS hX hs k, eq_uses hS hX ht k', uses]

/-- The reverse of a path between paths: the counts change sign. -/
theorem cellCount_symm (hs : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) s)
    (h : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S q) (quote S p)
      (Tm.symm (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q) s)) :
    cellCount hS hX h = -cellCount hS hX hs := by
  obtain ⟨d, k⟩ := hS.exists_derivTerm hs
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

/-- Without functions, a universe and numbers the count is the one that is read off the term. -/
theorem cellCount_eq_cellUses (hB : S.Basic)
    (hs : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) s) :
    cellCount hS hX hs = cellUses v s := by
  obtain ⟨d, k⟩ := hS.exists_derivTerm hs
  rw [eq_uses hS hX hs k, ← Connected.cellUses_eq hB k, cellUses_derivTerm hX]

end

section ReadOff

/-! ### Where `cellUses` is not the count

`cellUses` gives the value `0` to recursion on numbers and to `unpack`.  Each of the two has a
computation rule that connects it with the term of a cell, so with numbers or a universe `cellUses`
takes different values on connected terms. -/

variable (hX : ∀ ⦃a b⦄ (c c' : X.Cell a b), X.left c = X.left c' → X.right c = X.right c' → c = c')
include hX

/-- The term of a cell has the value one at the start. -/
theorem cellUses_cell_ne (c : X.Cell v w) : cellUses v (derivTerm S (.cell c)) ≠ 0 := by
  rw [cellUses_derivTerm hX, uses]
  exact Finsupp.single_ne_zero.2 one_ne_zero

omit hX in
/-- Recursion with the value `t` at zero that keeps its value at each successor. -/
private theorem natRec_zero (hN : S.Numbers) {A : Ty S} (hA : Derivable X.rel (ty [] A))
    (ht : Derivable X.rel (tm [] t A)) :
    Connected X.rel [] A (.natRec A.wk t (.var 0) .zero) t := by
  have hC := hA.wk_ty (Derivable.nil.cons (.nat hN .nil))
  have e : A.wk.wk = Ty.atSucc A.wk := by
    rw [Ty.atSucc, Exp.wk, Exp.wk, Exp.subst_ren, Exp.ren_ren, Exp.ren_eq_subst]
    rfl
  have h := Derivable.zeroBeta hN hC (z := t) (s := .var 0) (by rwa [Exp.wk_inst])
    (e ▸ .var ((Derivable.nil.cons (.nat hN .nil)).cons hC) .zero)
  rw [Exp.wk_inst] at h
  exact ⟨_, h⟩

/-- **With numbers `cellUses` does not respect connected terms.**  Recursion that gives the term of
a cell at zero is connected to this term, and has the value `0`. -/
theorem exists_cellUses_ne_of_numbers (hN : S.Numbers) (c : X.Cell v w) : ∃ s t : Tm S,
    Same₂ X.rel (.vertex v) (.vertex w) (quote S (X.left c)) (quote S (X.right c)) s t ∧
      cellUses v s ≠ cellUses v t :=
  have h := derivTerm_isPath (S := S) (.cell c)
  ⟨_, derivTerm S (.cell c), natRec_zero hN h.regular.2 h,
    fun e => cellUses_cell_ne (S := S) hX c (e.symm.trans (map_zero _))⟩

/-- **With a universe `cellUses` does not respect connected terms.**  The term of a cell, packed and
unpacked again, is connected to this term, and has the value `0`. -/
theorem exists_cellUses_ne_of_universe (hU : S.Universe) (c : X.Cell v w) : ∃ s t : Tm S,
    Same₂ X.rel (.vertex v) (.vertex w) (quote S (X.left c)) (quote S (X.right c)) s t ∧
      cellUses v s ≠ cellUses v t := by
  have h := derivTerm_isPath (S := S) (.cell c)
  exact ⟨.unpack _ (.pack _ (derivTerm S (.cell c))), derivTerm S (.cell c),
    ⟨_, .unpackPack hU trivial h.regular.2 h⟩,
    fun e => cellUses_cell_ne (S := S) hX c (e.symm.trans (map_zero _))⟩

end ReadOff

end ComputationalPaths.DependentPath
