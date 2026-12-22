import ComputationalPaths.Path.Basic
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.OmegaGroupoid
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

/-- Level-3 cells satisfy Batanin-style contractibility for parallel 2-cells. -/
noncomputable def level3_contractible (d₁ d₂ : Derivation₂ p q) : Nonempty (Derivation₃ d₁ d₂) :=
  ⟨higherCellCoherence d₁ d₂⟩

/-- The tower is connected at levels 2 and 3: any two parallel paths have a
derivation between them, and any two parallel derivations have a 3-cell between
them. -/
theorem tower_contractible_at_two_and_three (p q : CPath a b) :
    Nonempty (Derivation₂ p q) ∧
      ∀ d₁ d₂ : Derivation₂ p q, Nonempty (Derivation₃ d₁ d₂) :=
  ⟨⟨contractibility₂ p q⟩, fun d₁ d₂ => level3_contractible d₁ d₂⟩

/-- The statement formerly named `tower_does_not_collapse`.  It never said that:
a derivation gives a rewrite equivalence, and parallel derivations are connected.
The tower does collapse at level 2; see `tower_contractible_at_two_and_three`. -/
theorem rweqProp_and_level3_connected
    (d : Derivation₂ p q) (d₁ d₂ : Derivation₂ p q) :
    RwEqProp p q ∧ Nonempty (Derivation₃ d₁ d₂) :=
  ⟨rweqProp_of_rweq (level2_requires_rewrite d), level3_contractible d₁ d₂⟩

@[deprecated rweqProp_and_level3_connected (since := "2026-12-22")]
theorem tower_does_not_collapse
    (d : Derivation₂ p q) (d₁ d₂ : Derivation₂ p q) :
    RwEqProp p q ∧ Nonempty (Derivation₃ d₁ d₂) :=
  rweqProp_and_level3_connected d d₁ d₂

end TowerContractibility

section BataninLeinster

/-- Contractibility data in the sense of Batanin/Leinster weak ω-categories. -/
structure BataninLeinsterWitness (A : Type u) where
  contract₃ :
    ∀ {a b : A} {p q : CPath a b} (d₁ d₂ : Derivation₂ p q),
      Derivation₃ d₁ d₂
  contract₄ :
    ∀ {a b : A} {p q : CPath a b} {d₁ d₂ : Derivation₂ p q}
      (m₁ m₂ : Derivation₃ d₁ d₂),
      Derivation₄ m₁ m₂

/-- Computational paths provide the Batanin/Leinster contractibility tower. -/
noncomputable def bataninLeinsterWitness (A : Type u) : BataninLeinsterWitness A where
  contract₃ := contractibility₃
  contract₄ := contractibility₄

/-- The witness agrees with the existing weak ω-groupoid packaging at level 3. -/
noncomputable def bataninLeinster_contract₃_eq_weakOmega (A : Type u)
    {a b : A} {p q : CPath a b} (d₁ d₂ : Derivation₂ p q) :
    (bataninLeinsterWitness A).contract₃ d₁ d₂ =
      (compPathOmegaGroupoid A).contract₃ d₁ d₂ :=
  rfl

end BataninLeinster

end ComputationalPaths.Path.OmegaGroupoidCompPaths
