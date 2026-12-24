import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.OmegaGroupoid
import Batteries.Tactic.Alias

/-!
# Higher cells between paths

Short names for the derivation tower of `OmegaGroupoid`, applied to computational paths.

* `higherCellCoherence`: a 3-cell between any two parallel 2-cells, by `contractibility₃`.
* `whiskerLeftHigherCell`, `whiskerRightHigherCell`: whiskered forms of it.
* `tower_contractible_at_two_and_three`: parallel paths, and parallel 2-cells, are always
  connected.
* `LevelThreeFourFillers` collects the fillers at levels 3 and 4; it is not an operadic
  notion of weak ω-groupoid.
-/

namespace ComputationalPaths.Path.OmegaGroupoidCompPaths

open ComputationalPaths.Path.OmegaGroupoid

universe u

abbrev CPath {A : Type u} (a b : A) : Type u := ComputationalPaths.Path a b
abbrev CStep {A : Type u} {a b : A} (p q : CPath a b) : Type (u + 1) :=
  ComputationalPaths.Path.Step p q
abbrev CRwEq {A : Type u} {a b : A} (p q : CPath a b) : Type (u + 1) :=
  ComputationalPaths.Path.RwEq p q

section HigherCells

variable {A : Type u} {a b : A}
variable {p q : CPath a b}

/-- A canonical 3-cell witnessing coherence between parallel 2-cells. -/
noncomputable def higherCellCoherence (d₁ d₂ : Derivation₂ p q) : Derivation₃ d₁ d₂ :=
  contractibility₃ d₁ d₂

/-- Coherence between two one-step 2-cells with common endpoints. -/
noncomputable def stepHigherCell (s₁ s₂ : CStep p q) :
    Derivation₃ (Derivation₂.step s₁) (Derivation₂.step s₂) :=
  Derivation₃.step (MetaStep₃.step_eq s₁ s₂)

/-- Left whiskering preserves coherence of 3-cells between 2-cells. -/
noncomputable def whiskerLeftHigherCell {r : CPath a b}
    (c : Derivation₂ r p) (d₁ d₂ : Derivation₂ p q) :
    Derivation₃ (Derivation₂.vcomp c d₁) (Derivation₂.vcomp c d₂) :=
  Derivation₃.whiskerLeft₃ c (higherCellCoherence d₁ d₂)

/-- Right whiskering preserves coherence of 3-cells between 2-cells. -/
noncomputable def whiskerRightHigherCell {r : CPath a b}
    (d₁ d₂ : Derivation₂ p q) (c : Derivation₂ q r) :
    Derivation₃ (Derivation₂.vcomp d₁ c) (Derivation₂.vcomp d₂ c) :=
  Derivation₃.whiskerRight₃ (higherCellCoherence d₁ d₂) c

end HigherCells

section TowerContractibility

variable {A : Type u} {a b : A}
variable {p q : CPath a b}

/-- A level-2 derivation gives a rewrite equivalence. -/
noncomputable def level2_requires_rewrite (d : Derivation₂ p q) : CRwEq p q :=
  derivation₂_to_rweq d

/-- Any two parallel 2-cells are joined by a 3-cell. -/
@[instance_reducible]
noncomputable def level3_contractible (d₁ d₂ : Derivation₂ p q) : Nonempty (Derivation₃ d₁ d₂) :=
  ⟨higherCellCoherence d₁ d₂⟩

/-- The tower is connected at levels 2 and 3: any two parallel paths have a
derivation between them, and any two parallel derivations have a 3-cell between
them. -/
theorem tower_contractible_at_two_and_three (p q : CPath a b) :
    Nonempty (Derivation₂ p q) ∧
      ∀ d₁ d₂ : Derivation₂ p q, Nonempty (Derivation₃ d₁ d₂) :=
  ⟨⟨contractibility₂ p q⟩, fun d₁ d₂ => level3_contractible d₁ d₂⟩

/-- A derivation gives a rewrite equivalence, and parallel derivations are connected.
The tower collapses at level 2; see `tower_contractible_at_two_and_three`. -/
theorem rweqProp_and_level3_connected
    (d : Derivation₂ p q) (d₁ d₂ : Derivation₂ p q) :
    RwEqProp p q ∧ Nonempty (Derivation₃ d₁ d₂) :=
  ⟨rweqProp_of_rweq (level2_requires_rewrite d), level3_contractible d₁ d₂⟩

end TowerContractibility

section LevelThreeFour

/-- Fillers at two levels of the derivation tower: a 3-cell between any two parallel
2-cells, and a 4-cell between any two parallel 3-cells.

The condition of Batanin and Leinster is a contraction on a globular operad, in every
dimension.  Neither an operad nor a level above 4 appears here.  That notion is
`OmegaFoundations.NormalizedContractibleOperad` in `NativeWeakOmegaGroupoid.lean`, and
`OmegaFoundations.NativeWeakOmega.operad` is the one that acts on computational paths. -/
structure LevelThreeFourFillers (A : Type u) where
  contract₃ :
    ∀ {a b : A} {p q : CPath a b} (d₁ d₂ : Derivation₂ p q),
      Derivation₃ d₁ d₂
  contract₄ :
    ∀ {a b : A} {p q : CPath a b} {d₁ d₂ : Derivation₂ p q}
      (m₁ m₂ : Derivation₃ d₁ d₂),
      Derivation₄ m₁ m₂

/-- The fillers `contractibility₃` and `contractibility₄` at levels 3 and 4. -/
noncomputable def levelThreeFourFillers (A : Type u) : LevelThreeFourFillers A where
  contract₃ := contractibility₃
  contract₄ := contractibility₄

/-- The level-3 filler is the one stored in `compPathOmegaGroupoid`. -/
noncomputable def levelThreeFourFillers_contract₃_eq_weakOmega (A : Type u)
    {a b : A} {p q : CPath a b} (d₁ d₂ : Derivation₂ p q) :
    (levelThreeFourFillers A).contract₃ d₁ d₂ =
      (compPathOmegaGroupoid A).contract₃ d₁ d₂ :=
  rfl

@[deprecated LevelThreeFourFillers (since := "2026-12-23"), reducible]
alias BataninLeinsterWitness := LevelThreeFourFillers
@[deprecated levelThreeFourFillers (since := "2026-12-23"), reducible]
alias bataninLeinsterWitness := levelThreeFourFillers
@[deprecated levelThreeFourFillers_contract₃_eq_weakOmega (since := "2026-12-23"), reducible]
alias bataninLeinster_contract₃_eq_weakOmega := levelThreeFourFillers_contract₃_eq_weakOmega

end LevelThreeFour

end ComputationalPaths.Path.OmegaGroupoidCompPaths
