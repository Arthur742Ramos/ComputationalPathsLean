/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.OmegaGroupoid.Stabilization
import ComputationalPaths.Path.OmegaGroupoid.NativeGlobularTower

/-!
# The derivation tower inside the tower of all dimensions

`OmegaGroupoid.lean` has cells of dimension at most five: paths, `Derivation₂`,
`Derivation₃`, `Derivation₄` and `DerivationHigh`.  `NativeGlobularTower.lean` has a
globular set `NativeTower.globular A` with cells in every dimension, the carrier of the
weak ω-groupoid in `NativeWeakOmegaGroupoid.lean`.  This module sends the first to the
second and proves that boundaries are kept.

- In dimension 2 the map is a bijection (`twoCellsEquiv`): both sides are the same
  rewrite certificates.
- In dimension 3 it is surjective, and it identifies any two parallel 3-cells
  (`native₃_surjective`, `native₃_eq_iff`).  The native tower keeps the boundary of a
  3-cell and forgets which constructors built it.
- In dimensions 4 and 5 the image is again determined by the boundary.  A 5-cell
  `DerivationHigh n c₁ c₂` goes to a native 5-cell for every label `n`
  (`native₅_relabel`), never to a cell of dimension `n + 5`.
-/

namespace ComputationalPaths.Path.OmegaGroupoid.TowerComparison

open ComputationalPaths.Path.OmegaFoundations

universe u

variable {A : Type u} {a b : A}

/-! ## The maps -/

/-- A path as a native 1-cell. -/
def native₁ (p : Path a b) : NativeTower.Cell A 1 :=
  ULift.up (⟨a, b, p⟩ : PathOne A)

/-- A derivation as a native 2-cell: its rewrite certificate. -/
noncomputable def native₂ {p q : Path a b} (d : Derivation₂ p q) : NativeTower.Cell A 2 :=
  (⟨a, b, p, q, d.toRwEq⟩ : PathTwo A)

/-- A 3-cell as the native 3-cell with the same boundary. -/
noncomputable def native₃ {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (_m : Derivation₃ d₁ d₂) : NativeTower.Cell A 3 :=
  NativeTower.higherCell (n := 0) (native₂ d₁) (native₂ d₂) rfl rfl

/-- A 4-cell as the native 4-cell with the same boundary. -/
noncomputable def native₄ {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂} (_c : Derivation₄ m₁ m₂) : NativeTower.Cell A 4 :=
  NativeTower.higherCell (n := 1) (native₃ m₁) (native₃ m₂) rfl rfl

/-- A 5-cell, with any label, as the native 5-cell with the same boundary. -/
noncomputable def native₅ {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂} {c₁ c₂ : Derivation₄ m₁ m₂} {n : Nat}
    (_h : DerivationHigh n c₁ c₂) : NativeTower.Cell A 5 :=
  NativeTower.higherCell (n := 2) (native₄ c₁) (native₄ c₂) rfl rfl

/-! ## Boundaries are kept -/

/-- The ends of a path. -/
theorem native₁_boundary (p : Path a b) :
    NativeTower.source (native₁ p) = ULift.up a ∧
      NativeTower.target (native₁ p) = ULift.up b :=
  ⟨rfl, rfl⟩

/-- The two paths of a derivation. -/
theorem native₂_boundary {p q : Path a b} (d : Derivation₂ p q) :
    NativeTower.source (native₂ d) = native₁ p ∧
      NativeTower.target (native₂ d) = native₁ q :=
  ⟨rfl, rfl⟩

/-- The two derivations of a 3-cell. -/
theorem native₃_boundary {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (m : Derivation₃ d₁ d₂) :
    NativeTower.source (native₃ m) = native₂ d₁ ∧
      NativeTower.target (native₃ m) = native₂ d₂ :=
  ⟨rfl, rfl⟩

/-- The two 3-cells of a 4-cell. -/
theorem native₄_boundary {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂} (c : Derivation₄ m₁ m₂) :
    NativeTower.source (native₄ c) = native₃ m₁ ∧
      NativeTower.target (native₄ c) = native₃ m₂ :=
  ⟨rfl, rfl⟩

/-- The two 4-cells of a 5-cell. -/
theorem native₅_boundary {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂} {c₁ c₂ : Derivation₄ m₁ m₂} {n : Nat}
    (h : DerivationHigh n c₁ c₂) :
    NativeTower.source (native₅ h) = native₄ c₁ ∧
      NativeTower.target (native₅ h) = native₄ c₂ :=
  ⟨rfl, rfl⟩

/-! ## How much each map keeps -/

/-- **Dimension two agrees exactly**: derivations are native 2-cells. -/
noncomputable def twoCellsEquiv (A : Type u) : CellType A 2 ≃ NativeTower.Cell A 2 where
  toFun c := native₂ c.2.2.2.2
  invFun c := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, Derivation₂.ofRwEq c.2.2.2.2⟩
  left_inv := by
    rintro ⟨a, b, p, q, d⟩
    simp only [native₂, Derivation₂.ofRwEq_toRwEq]
    rfl
  right_inv := by
    rintro ⟨a, b, p, q, h⟩
    simp only [native₂, Derivation₂.toRwEq_ofRwEq]
    rfl

/-- Different derivations are different native 2-cells. -/
theorem native₂_injective {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    (h : native₂ d₁ = native₂ d₂) : d₁ = d₂ := by
  have h' : (⟨a, b, p, q, d₁.toRwEq⟩ : PathTwo A) = ⟨a, b, p, q, d₂.toRwEq⟩ := h
  have h'' : d₁.toRwEq = d₂.toRwEq := by simpa using h'
  rw [← Derivation₂.ofRwEq_toRwEq d₁, h'', Derivation₂.ofRwEq_toRwEq]

/-- **Dimension three keeps the boundary and nothing else**: two 3-cells between
derivations `p ⟹ q` have the same image exactly when they have the same ends. -/
theorem native₃_eq_iff {p q : Path a b} {d₁ d₂ e₁ e₂ : Derivation₂ p q}
    (m : Derivation₃ d₁ d₂) (m' : Derivation₃ e₁ e₂) :
    native₃ m = native₃ m' ↔ d₁ = e₁ ∧ d₂ = e₂ := by
  constructor
  · intro h
    exact ⟨native₂_injective (_root_.congrArg NativeTower.source h),
      native₂_injective (_root_.congrArg NativeTower.target h)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every native 3-cell is the image of a 3-cell of the derivation tower. -/
theorem native₃_surjective (c : NativeTower.Cell A 3) :
    ∃ (a b : A) (p q : Path a b) (d₁ d₂ : Derivation₂ p q) (m : Derivation₃ d₁ d₂),
      native₃ m = c := by
  obtain ⟨⟨a, b, p, q, h₁⟩, ⟨⟨a', b', p', q', h₂⟩, hs, ht⟩⟩ := c
  cases hs
  cases ht
  refine ⟨a, b, p, q, Derivation₂.ofRwEq h₁, Derivation₂.ofRwEq h₂,
    contractibility₃ _ _, ?_⟩
  apply NativeTower.higher_ext (n := 0)
  · change native₂ (Derivation₂.ofRwEq h₁) = _
    simp only [native₂, Derivation₂.toRwEq_ofRwEq]
    rfl
  · change native₂ (Derivation₂.ofRwEq h₂) = _
    simp only [native₂, Derivation₂.toRwEq_ofRwEq]
    rfl

/-- The 3-cells themselves are not unique, so `native₃` does forget something. -/
theorem native₃_not_injective {p q : Path a b} (d : Derivation₂ p q) :
    ∃ m m' : Derivation₃ d d, m ≠ m' ∧ native₃ m = native₃ m' :=
  ⟨.refl d, .inv (.refl d), by simp, rfl⟩

/-- The label of a 5-cell does not change its image. -/
theorem native₅_relabel {p q : Path a b} {d₁ d₂ : Derivation₂ p q}
    {m₁ m₂ : Derivation₃ d₁ d₂} {c₁ c₂ : Derivation₄ m₁ m₂} {n : Nat} (m : Nat)
    (h : DerivationHigh n c₁ c₂) : native₅ (h.relabel m) = native₅ h :=
  rfl

/-- Native cells of dimension six join two native cells of dimension five.  The types
`CellType A (n + 5)` have no such boundary, which is why the maps above stop here. -/
theorem native_six_boundary (c : NativeTower.Cell A 6) :
    NativeTower.source (NativeTower.source c) = NativeTower.source (NativeTower.target c) ∧
      NativeTower.target (NativeTower.source c) = NativeTower.target (NativeTower.target c) :=
  ⟨NativeTower.source_source c, NativeTower.target_source c⟩

end ComputationalPaths.Path.OmegaGroupoid.TowerComparison
