/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Data.Fin.VecNotation
import ComputationalPaths.Path.Basic
import ComputationalPaths.Geometry.Tropical.Matroids

/-!
# Valuated matroids

A valuated matroid of rank `r` gives each finite set a weight in `WithTop ℤ` (min-plus
convention, `⊤` meaning "not a basis"), finite only on sets of `r` elements and somewhere,
such that the tropical Plücker exchange relation holds.  The Dressian is the set of such
weight functions.  The tropical Grassmannian of realisable ones is not defined here.

## Main results

| Name | Statement |
|------|-----------|
| `ValuatedMatroid.exchange_inequality` | the exchange relation |
| `ValuatedMatroid.mem_dressian` | a valuated matroid is a point of the Dressian |
| `ValuatedMatroid.support_exchange` | the sets of finite weight satisfy basis exchange |
| `ValuatedMatroid.supportBases` | so they are the bases of a matroid |
| `ValuatedMatroid.cell_nonempty`, `ValuatedMatroid.cell_exchange` | so are the sets
where `v B - ∑ i ∈ B, w i` is smallest, for every `w : ι → ℤ` |

The sets where that difference is smallest form the cell of `w` in the regular subdivision
of the basis polytope given by the weights; the subdivision itself is not constructed.

The examples are the uniform matroid with all weights zero, and on four elements a
valuation with two different cells.

## References

- Dress, Wenzel, "Valuated matroids"
- Maclagan, Sturmfels, "Introduction to Tropical Geometry", Chapter 4
-/

namespace TropicalGeometry

universe u

/-- Tropical weights are modeled by `WithTop ℤ` (min-plus convention). -/
abbrev TropicalWeight : Type := WithTop ℤ

/-- A valuation assigns a tropical weight to each finite subset. -/
abbrev Valuation (ι : Type u) : Type u := Finset ι → TropicalWeight

/-- Basis exchange on finite sets: remove `e` and insert `f`. -/
def exchange {ι : Type u} [DecidableEq ι] (B : Finset ι) (e f : ι) : Finset ι :=
  insert f (B.erase e)

/-- Tropical Plucker exchange relation for rank `r` valuations. -/
def TropicalPluckerRelation {ι : Type u} [DecidableEq ι] (r : ℕ) (v : Valuation ι) : Prop :=
  ∀ ⦃B₁ B₂ : Finset ι⦄,
    B₁.card = r →
    B₂.card = r →
    ∀ ⦃e : ι⦄, e ∈ B₁ \ B₂ →
      ∃ f, f ∈ B₂ \ B₁ ∧
        v B₁ + v B₂ ≥
          v (exchange B₁ e f) + v (exchange B₂ f e)

/-- A valuated matroid of rank `r` on ground type `ι`. -/
structure ValuatedMatroid (ι : Type u) [DecidableEq ι] (r : ℕ) where
  valuation : Valuation ι
  support_rank : ∀ ⦃B : Finset ι⦄, valuation B ≠ ⊤ → B.card = r
  support_nonempty : ∃ B : Finset ι, valuation B ≠ ⊤
  tropicalPlucker : TropicalPluckerRelation r valuation

/-- Exchange inequality form of the tropical Plucker relation. -/
theorem ValuatedMatroid.exchange_inequality
    {ι : Type u} [DecidableEq ι] {r : ℕ}
    (M : ValuatedMatroid ι r)
    {B₁ B₂ : Finset ι}
    (hB₁ : B₁.card = r)
    (hB₂ : B₂.card = r)
    {e : ι} (he : e ∈ B₁ \ B₂) :
    ∃ f, f ∈ B₂ \ B₁ ∧
      M.valuation B₁ + M.valuation B₂ ≥
        M.valuation (exchange B₁ e f) + M.valuation (exchange B₂ f e) :=
  M.tropicalPlucker hB₁ hB₂ he

/-- The Dressian: the weight functions that are finite only on sets of `r` elements, finite
somewhere, and satisfy the tropical Plucker relation. -/
def Dressian (ι : Type u) [DecidableEq ι] (r : ℕ) : Set (Valuation ι) :=
  { v | (∀ ⦃B : Finset ι⦄, v B ≠ ⊤ → B.card = r) ∧ (∃ B : Finset ι, v B ≠ ⊤) ∧
    TropicalPluckerRelation r v }

/-- Valuated matroids define points in the Dressian. -/
theorem ValuatedMatroid.mem_dressian
    {ι : Type u} [DecidableEq ι] {r : ℕ}
    (M : ValuatedMatroid ι r) :
    M.valuation ∈ Dressian ι r :=
  ⟨M.support_rank, M.support_nonempty, M.tropicalPlucker⟩

/-! ## The underlying matroids -/

/-- A nonempty family of finite subsets of a finite type that satisfies basis exchange is
the family of bases of a matroid. -/
def baseAxiomatizationOfFinsets {ι : Type u} [DecidableEq ι] [Fintype ι]
    (F : Finset ι → Prop) (hne : ∃ B, F B)
    (hex : ∀ B₁ B₂, F B₁ → F B₂ → ∀ e ∈ B₁ \ B₂, ∃ f ∈ B₂ \ B₁, F (exchange B₁ e f)) :
    BaseAxiomatization ι where
  E := Set.univ
  finite_ground := Set.finite_univ
  IsBase S := ∃ B : Finset ι, F B ∧ S = ↑B
  exists_isBase := by
    obtain ⟨B, hB⟩ := hne
    exact ⟨↑B, B, hB, rfl⟩
  isBase_exchange := by
    rintro _ _ ⟨B₁, h₁, rfl⟩ ⟨B₂, h₂, rfl⟩ e he
    obtain ⟨f, hf, h⟩ := hex B₁ B₂ h₁ h₂ e (by simpa using he)
    refine ⟨f, by simpa using hf, exchange B₁ e f, h, ?_⟩
    simp [exchange]
  subset_ground _ _ := Set.subset_univ _

/-- The sets of finite weight satisfy basis exchange. -/
theorem ValuatedMatroid.support_exchange {ι : Type u} [DecidableEq ι] {r : ℕ}
    (M : ValuatedMatroid ι r) {B₁ B₂ : Finset ι}
    (h₁ : M.valuation B₁ ≠ ⊤) (h₂ : M.valuation B₂ ≠ ⊤) {e : ι} (he : e ∈ B₁ \ B₂) :
    ∃ f ∈ B₂ \ B₁, M.valuation (exchange B₁ e f) ≠ ⊤ ∧
      M.valuation (exchange B₂ f e) ≠ ⊤ := by
  obtain ⟨f, hf, h⟩ := M.tropicalPlucker (M.support_rank h₁) (M.support_rank h₂) he
  have hsum : M.valuation B₁ + M.valuation B₂ ≠ ⊤ := WithTop.add_ne_top.mpr ⟨h₁, h₂⟩
  exact ⟨f, hf, WithTop.add_ne_top.mp (ne_top_of_le_ne_top hsum h)⟩

/-- The matroid whose bases are the sets of finite weight. -/
def ValuatedMatroid.supportBases {ι : Type u} [DecidableEq ι] [Fintype ι] {r : ℕ}
    (M : ValuatedMatroid ι r) : BaseAxiomatization ι :=
  baseAxiomatizationOfFinsets (fun B => M.valuation B ≠ ⊤) M.support_nonempty
    (fun _ _ h₁ h₂ _ he => by
      obtain ⟨f, hf, h, -⟩ := M.support_exchange h₁ h₂ he
      exact ⟨f, hf, h⟩)

/-! ## Cells -/

/-- The total weight of a finite set. -/
def cellWeight {ι : Type u} (w : ι → ℤ) (B : Finset ι) : ℤ := ∑ i ∈ B, w i

/-- The cell of `w`: the sets `B` of finite weight at which `v B - ∑ i ∈ B, w i` is
smallest.  The inequality is written without subtraction. -/
def ValuatedMatroid.cell {ι : Type u} [DecidableEq ι] {r : ℕ} (M : ValuatedMatroid ι r)
    (w : ι → ℤ) : Set (Finset ι) :=
  {B | M.valuation B ≠ ⊤ ∧ ∀ B', M.valuation B + (cellWeight w B' : TropicalWeight) ≤
    M.valuation B' + (cellWeight w B : TropicalWeight)}

/-- An exchange between two sets keeps the total weight. -/
theorem cellWeight_exchange {ι : Type u} [DecidableEq ι] (w : ι → ℤ) {B₁ B₂ : Finset ι}
    {e f : ι} (he : e ∈ B₁ \ B₂) (hf : f ∈ B₂ \ B₁) :
    cellWeight w (exchange B₁ e f) + cellWeight w (exchange B₂ f e) =
      cellWeight w B₁ + cellWeight w B₂ := by
  rw [Finset.mem_sdiff] at he hf
  unfold cellWeight exchange
  rw [Finset.sum_insert (fun h => hf.2 (Finset.mem_of_mem_erase h)),
    Finset.sum_insert (fun h => he.2 (Finset.mem_of_mem_erase h))]
  have h₁ := Finset.sum_erase_add B₁ w he.1
  have h₂ := Finset.sum_erase_add B₂ w hf.1
  omega

/-- Conservation of weight under an exchange, as a computational path. -/
noncomputable def cellWeight_exchange_path {ι : Type u} [DecidableEq ι] (w : ι → ℤ)
    {B₁ B₂ : Finset ι} {e f : ι} (he : e ∈ B₁ \ B₂) (hf : f ∈ B₂ \ B₁) :
    ComputationalPaths.Path
      (cellWeight w (exchange B₁ e f) + cellWeight w (exchange B₂ f e))
      (cellWeight w B₁ + cellWeight w B₂) :=
  ComputationalPaths.Path.stepChain (cellWeight_exchange w he hf)

/-- Every cell is nonempty. -/
theorem ValuatedMatroid.cell_nonempty {ι : Type u} [DecidableEq ι] [Fintype ι] {r : ℕ}
    (M : ValuatedMatroid ι r) (w : ι → ℤ) : (M.cell w).Nonempty := by
  classical
  have hne : (Finset.univ.filter fun B => M.valuation B ≠ ⊤).Nonempty := by
    obtain ⟨B, hB⟩ := M.support_nonempty
    exact ⟨B, by simpa using hB⟩
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image _
    (fun B => (M.valuation B).untopD 0 - cellWeight w B) hne
  replace hB : M.valuation B ≠ ⊤ := by simpa using hB
  refine ⟨B, hB, fun B' => ?_⟩
  by_cases hB' : M.valuation B' = ⊤
  · rw [hB', WithTop.top_add]
    exact le_top
  have h := hmin B' (by simpa using hB')
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hB
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hB'
  simp only [← ha, ← hb, WithTop.untopD_coe] at h ⊢
  rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
  omega

/-- A cell satisfies basis exchange: the exchange keeps the total weight, so both new sets
are again smallest. -/
theorem ValuatedMatroid.cell_exchange {ι : Type u} [DecidableEq ι] {r : ℕ}
    (M : ValuatedMatroid ι r) (w : ι → ℤ) {B₁ B₂ : Finset ι}
    (h₁ : B₁ ∈ M.cell w) (h₂ : B₂ ∈ M.cell w) {e : ι} (he : e ∈ B₁ \ B₂) :
    ∃ f ∈ B₂ \ B₁, exchange B₁ e f ∈ M.cell w ∧ exchange B₂ f e ∈ M.cell w := by
  obtain ⟨f, hf, h⟩ := M.tropicalPlucker (M.support_rank h₁.1) (M.support_rank h₂.1) he
  have hsum : M.valuation B₁ + M.valuation B₂ ≠ ⊤ := WithTop.add_ne_top.mpr ⟨h₁.1, h₂.1⟩
  obtain ⟨hC, hD⟩ := WithTop.add_ne_top.mp (ne_top_of_le_ne_top hsum h)
  obtain ⟨a₁, ha₁⟩ := WithTop.ne_top_iff_exists.mp h₁.1
  obtain ⟨a₂, ha₂⟩ := WithTop.ne_top_iff_exists.mp h₂.1
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hC
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hD
  -- Comparison of two finite weights, in the integers.
  have le_int : ∀ {a b m n : ℤ}, (a : TropicalWeight) + (m : TropicalWeight) ≤
      (b : TropicalWeight) + (n : TropicalWeight) → a + m ≤ b + n := by
    intro a b m n h
    rwa [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at h
  have hP : c + d ≤ a₁ + a₂ := by
    rw [← ha₁, ← ha₂, ← hc, ← hd] at h
    rwa [← WithTop.coe_add, ← WithTop.coe_add, ge_iff_le, WithTop.coe_le_coe] at h
  have h1C := h₁.2 (exchange B₁ e f)
  have h2D := h₂.2 (exchange B₂ f e)
  have h12 := h₁.2 B₂
  have h21 := h₂.2 B₁
  rw [← ha₁, ← hc] at h1C
  rw [← ha₂, ← hd] at h2D
  rw [← ha₁, ← ha₂] at h12 h21
  replace h1C := le_int h1C
  replace h2D := le_int h2D
  replace h12 := le_int h12
  replace h21 := le_int h21
  have hW := cellWeight_exchange w he hf
  -- A set with the same value of `v B - ∑ i ∈ B, w i` as `B₁` is in the cell.
  have mem : ∀ (B : Finset ι) (b : ℤ), (b : TropicalWeight) = M.valuation B →
      b + cellWeight w B₁ = a₁ + cellWeight w B → B ∈ M.cell w := by
    intro B b hb heq
    refine ⟨hb ▸ WithTop.coe_ne_top, fun B' => ?_⟩
    by_cases hB' : M.valuation B' = ⊤
    · rw [hB', WithTop.top_add]
      exact le_top
    obtain ⟨b', hb'⟩ := WithTop.ne_top_iff_exists.mp hB'
    have h := h₁.2 B'
    rw [← ha₁, ← hb'] at h
    replace h := le_int h
    rw [← hb, ← hb', ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
    omega
  exact ⟨f, hf, mem _ c hc (by omega), mem _ d hd (by omega)⟩

/-- The matroid of a cell. -/
def ValuatedMatroid.cellBases {ι : Type u} [DecidableEq ι] [Fintype ι] {r : ℕ}
    (M : ValuatedMatroid ι r) (w : ι → ℤ) : BaseAxiomatization ι :=
  baseAxiomatizationOfFinsets (fun B => B ∈ M.cell w) (M.cell_nonempty w)
    (fun _ _ h₁ h₂ _ he => by
      obtain ⟨f, hf, h, -⟩ := M.cell_exchange w h₁ h₂ he
      exact ⟨f, hf, h⟩)

/-! ## Examples -/

/-- The uniform matroid: weight zero on the sets of `r` elements and `⊤` elsewhere. -/
def uniformValuatedMatroid (ι : Type u) [DecidableEq ι] [Fintype ι] (r : ℕ)
    (hr : r ≤ Fintype.card ι) : ValuatedMatroid ι r where
  valuation B := if B.card = r then 0 else ⊤
  support_rank B h := by
    by_contra hc
    exact h (if_neg hc)
  support_nonempty := by
    obtain ⟨B, -, hB⟩ := Finset.exists_subset_card_eq (s := Finset.univ) hr
    exact ⟨B, by simp [hB]⟩
  tropicalPlucker B₁ B₂ h₁ h₂ e he := by
    have hne : (B₂ \ B₁).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_comm (h₂.trans h₁.symm), Finset.card_pos]
      exact ⟨e, he⟩
    obtain ⟨f, hf⟩ := hne
    refine ⟨f, hf, ?_⟩
    rw [Finset.mem_sdiff] at he hf
    have card : ∀ (B : Finset ι) (x y : ι), x ∈ B → y ∉ B → (exchange B x y).card = B.card := by
      intro B x y hx hy
      unfold exchange
      rw [Finset.card_insert_of_notMem (fun h => hy (Finset.mem_of_mem_erase h)),
        Finset.card_erase_add_one hx]
    simp [card B₁ e f he.1 hf.2, card B₂ f e hf.1 he.2, h₁, h₂]

/-- Rank two on four elements: weight `1` on `{0, 1}`, weight `0` on the other pairs. -/
def fourValuation : Valuation (Fin 4) := fun B =>
  if B = {0, 1} then 1 else if B.card = 2 then 0 else ⊤

/-- `fourValuation` is a valuated matroid. -/
def fourValuatedMatroid : ValuatedMatroid (Fin 4) 2 where
  valuation := fourValuation
  support_rank := by
    have h : ∀ B : Finset (Fin 4), fourValuation B ≠ ⊤ → B.card = 2 := by decide
    exact fun B => h B
  support_nonempty := ⟨{0, 1}, by decide⟩
  tropicalPlucker := by
    have h : ∀ B₁ B₂ : Finset (Fin 4), B₁.card = 2 → B₂.card = 2 → ∀ e ∈ B₁ \ B₂,
        ∃ f ∈ B₂ \ B₁, fourValuation B₁ + fourValuation B₂ ≥
          fourValuation (exchange B₁ e f) + fourValuation (exchange B₂ f e) := by decide
    exact fun B₁ B₂ h₁ h₂ e he => h B₁ B₂ h₁ h₂ e he

/-- The cell of `w = 0` consists of all pairs but `{0, 1}`. -/
theorem mem_fourValuatedMatroid_cell_zero (B : Finset (Fin 4)) :
    B ∈ fourValuatedMatroid.cell (fun _ => 0) ↔ B.card = 2 ∧ B ≠ {0, 1} := by
  have h : ∀ B : Finset (Fin 4),
      (fourValuation B ≠ ⊤ ∧ ∀ B' : Finset (Fin 4),
        fourValuation B + (cellWeight (fun _ => 0) B' : TropicalWeight) ≤
          fourValuation B' + (cellWeight (fun _ => 0) B : TropicalWeight)) ↔
      (B.card = 2 ∧ B ≠ {0, 1}) := by decide
  exact h B

/-- The cell of `w = (1, 1, 0, 0)` consists of all pairs but `{2, 3}`. -/
theorem mem_fourValuatedMatroid_cell_first (B : Finset (Fin 4)) :
    B ∈ fourValuatedMatroid.cell ![1, 1, 0, 0] ↔ B.card = 2 ∧ B ≠ {2, 3} := by
  have h : ∀ B : Finset (Fin 4),
      (fourValuation B ≠ ⊤ ∧ ∀ B' : Finset (Fin 4),
        fourValuation B + (cellWeight ![1, 1, 0, 0] B' : TropicalWeight) ≤
          fourValuation B' + (cellWeight ![1, 1, 0, 0] B : TropicalWeight)) ↔
      (B.card = 2 ∧ B ≠ {2, 3}) := by decide
  exact h B

end TropicalGeometry
