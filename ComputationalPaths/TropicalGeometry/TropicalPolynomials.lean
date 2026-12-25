/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import Mathlib.Data.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import ComputationalPaths.Path.Basic

/-!
# Tropical polynomials in one variable

A tropical polynomial is a finite nonempty set of monomials `(k, a)`, read in the
max-plus convention: its value at `x` is the maximum of the `a + k * x`.  A root is a point
where two different monomials attain the maximum.  This file uses maxima;
`TropicalCurvesPaths` and `Tropical/ValuationPaths` use minima.

## Main results

| Name | Statement |
|------|-----------|
| `isRoot_iff_card_activeTerms_ge_two` | roots are the points with two active monomials |
| `tropicalHypersurface_eq_roots` | the corner locus is the set of roots |
| `exponent_ne_of_mem_activeTerms` | different active monomials have different exponents |
| `quadratic_factorization` | a polynomial of degree two is a product of two linear ones |

The examples at the end are a line, a quadratic with two roots, and a quadratic whose
middle monomial is never active.  The factorisation is proved only in degree two.
-/

noncomputable section

namespace TropicalGeometry

/-- Evaluate a tropical monomial `(k, a)` at `x` in max-plus convention: `a + k * x`. -/
noncomputable def evalMonomial (t : ℕ × ℝ) (x : ℝ) : ℝ :=
  t.2 + (t.1 : ℝ) * x

/-- A finite univariate tropical polynomial given by a nonempty set of monomials. -/
structure TropicalPolynomial where
  terms : Finset (ℕ × ℝ)
  terms_nonempty : terms.Nonempty

namespace TropicalPolynomial

/-- Tropical evaluation as the maximum of all monomial evaluations. -/
noncomputable def eval (p : TropicalPolynomial) (x : ℝ) : ℝ :=
  p.terms.sup' p.terms_nonempty (fun t => evalMonomial t x)

/-- Tropical polynomials can be used as functions `ℝ → ℝ` via tropical evaluation. -/
noncomputable instance : CoeFun TropicalPolynomial (fun _ => ℝ → ℝ) where
  coe p := p.eval

/-- Exponents appearing in the polynomial. -/
noncomputable def support (p : TropicalPolynomial) : Finset ℕ :=
  p.terms.image Prod.fst

/-- Tropical degree: the largest exponent in the support. -/
noncomputable def degree (p : TropicalPolynomial) : ℕ :=
  if h : p.support.Nonempty then p.support.sup' h id else 0

/-- Monomials achieving the tropical maximum at `x`. -/
noncomputable def activeTerms (p : TropicalPolynomial) (x : ℝ) : Finset (ℕ × ℝ) :=
  p.terms.filter (fun t => evalMonomial t x = p.eval x)

/-- A tropical root is a point where at least two distinct monomials attain the maximum. -/
noncomputable def IsRoot (p : TropicalPolynomial) (x : ℝ) : Prop :=
  ∃ t₁ ∈ p.terms, ∃ t₂ ∈ p.terms, t₁ ≠ t₂ ∧
    evalMonomial t₁ x = p.eval x ∧ evalMonomial t₂ x = p.eval x

/-- The corner locus of a tropical polynomial. -/
noncomputable def cornerLocus (p : TropicalPolynomial) : Set ℝ :=
  {x | 2 ≤ (p.activeTerms x).card}

theorem mem_support_of_mem_terms {p : TropicalPolynomial} {n : ℕ} {a : ℝ}
    (h : (n, a) ∈ p.terms) : n ∈ p.support := by
  exact Finset.mem_image.mpr ⟨(n, a), h, rfl⟩

theorem le_degree_of_mem_support {p : TropicalPolynomial} {n : ℕ}
    (h : n ∈ p.support) : n ≤ p.degree := by
  unfold degree
  have hne : p.support.Nonempty := ⟨n, h⟩
  simp only [dif_pos hne]
  exact Finset.le_sup' id h

theorem isRoot_iff_card_activeTerms_ge_two (p : TropicalPolynomial) (x : ℝ) :
    p.IsRoot x ↔ 2 ≤ (p.activeTerms x).card := by
  constructor
  · intro hroot
    rcases hroot with ⟨t₁, ht₁, t₂, ht₂, hne, hmax₁, hmax₂⟩
    have hmem₁ : t₁ ∈ p.activeTerms x := by
      simp [activeTerms, ht₁, hmax₁]
    have hmem₂ : t₂ ∈ p.activeTerms x := by
      simp [activeTerms, ht₂, hmax₂]
    have hcard : 1 < (p.activeTerms x).card := by
      exact Finset.one_lt_card.mpr ⟨t₁, hmem₁, t₂, hmem₂, hne⟩
    exact Nat.succ_le_of_lt hcard
  · intro hcard
    have hcard' : 1 < (p.activeTerms x).card := Nat.succ_le_iff.mp hcard
    rcases Finset.one_lt_card.mp hcard' with ⟨t₁, ht₁, t₂, ht₂, hne⟩
    refine ⟨t₁, ?_, t₂, ?_, hne, ?_, ?_⟩
    · exact (Finset.mem_filter.mp ht₁).1
    · exact (Finset.mem_filter.mp ht₂).1
    · exact (Finset.mem_filter.mp ht₁).2
    · exact (Finset.mem_filter.mp ht₂).2

/-- Two different monomials active at the same point have different exponents. -/
theorem exponent_ne_of_mem_activeTerms {p : TropicalPolynomial} {x : ℝ} {t₁ t₂ : ℕ × ℝ}
    (h₁ : t₁ ∈ p.activeTerms x) (h₂ : t₂ ∈ p.activeTerms x) (hne : t₁ ≠ t₂) :
    t₁.1 ≠ t₂.1 := by
  intro hk
  have e : evalMonomial t₁ x = evalMonomial t₂ x :=
    (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
  unfold evalMonomial at e
  rw [hk] at e
  exact hne (Prod.ext hk (by linarith))

end TropicalPolynomial

/-- Tropical hypersurface associated to a tropical polynomial, defined as its corner locus. -/
noncomputable def TropicalHypersurface (p : TropicalPolynomial) : Set ℝ :=
  p.cornerLocus

/-- The tropical hypersurface of `p` is its set of roots. -/
theorem tropicalHypersurface_eq_roots (p : TropicalPolynomial) :
    TropicalHypersurface p = {x : ℝ | p.IsRoot x} := by
  ext x
  exact (p.isRoot_iff_card_activeTerms_ge_two x).symm

namespace TropicalPolynomial

/-! ## Degree two -/

/-- The polynomial `max c (max (b + x) (a + 2 x))`. -/
def quadratic (c b a : ℝ) : TropicalPolynomial where
  terms := {(0, c), (1, b), (2, a)}
  terms_nonempty := ⟨(0, c), Finset.mem_insert_self _ _⟩

theorem eval_quadratic (c b a x : ℝ) :
    (quadratic c b a).eval x = max c (max (b + x) (a + 2 * x)) := by
  simp [eval, quadratic, evalMonomial, Finset.sup'_insert]

/-- A polynomial of degree two is the tropical product of `a` and two linear factors
`max x r₁`, `max x r₂`. -/
theorem quadratic_factorization (c b a x : ℝ) :
    (quadratic c b a).eval x =
      a + max x (max (b - a) ((c - a) / 2)) + max x (min (c - b) ((c - a) / 2)) := by
  rw [eval_quadratic]
  rcases le_total ((c - a) / 2) (b - a) with h | h
  · rw [max_eq_left h, min_eq_left (show c - b ≤ (c - a) / 2 by linarith)]
    simp only [max_def]
    split_ifs <;> linarith
  · rw [max_eq_right h, min_eq_right (show (c - a) / 2 ≤ c - b by linarith)]
    simp only [max_def]
    split_ifs <;> linarith

/-- The factorisation as a computational path between the two values. -/
noncomputable def quadratic_factorization_path (c b a x : ℝ) :
    ComputationalPaths.Path ((quadratic c b a).eval x)
      (a + max x (max (b - a) ((c - a) / 2)) + max x (min (c - b) ((c - a) / 2))) :=
  ComputationalPaths.Path.stepChain (quadratic_factorization c b a x)

/-! ## Examples -/

/-- The line `max 0 x`. -/
def line : TropicalPolynomial where
  terms := {(0, 0), (1, 0)}
  terms_nonempty := ⟨(0, 0), Finset.mem_insert_self _ _⟩

/-- The line has the single root `0`. -/
theorem isRoot_line_iff (x : ℝ) : line.IsRoot x ↔ x = 0 := by
  have he : line.eval x = max 0 x := by
    simp [eval, line, evalMonomial, Finset.sup'_insert]
  constructor
  · rintro ⟨t₁, h₁, t₂, h₂, hne, e₁, e₂⟩
    rw [he] at e₁ e₂
    simp only [line, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      first
        | exact absurd rfl hne
        | (norm_num [evalMonomial] at e₁ e₂; linarith)
  · rintro rfl
    refine ⟨(0, 0), by simp [line], (1, 0), by simp [line], by simp, ?_, ?_⟩ <;>
      rw [he] <;> norm_num [evalMonomial]

/-- `max 0 (max x (2 x - 1))` has the roots `0` and `1`. -/
theorem isRoot_two_roots_iff (x : ℝ) : (quadratic 0 0 (-1)).IsRoot x ↔ x = 0 ∨ x = 1 := by
  have he := eval_quadratic 0 0 (-1) x
  constructor
  · rintro ⟨t₁, h₁, t₂, h₂, hne, e₁, e₂⟩
    rw [he] at e₁ e₂
    simp only [quadratic, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    have m₁ := le_max_left (0 : ℝ) (max (0 + x) (-1 + 2 * x))
    have m₂ := (le_max_left (0 + x) (-1 + 2 * x)).trans (le_max_right (0 : ℝ) _)
    have m₃ := (le_max_right (0 + x) (-1 + 2 * x)).trans (le_max_right (0 : ℝ) _)
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hne
        | (simp only [evalMonomial, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul,
             one_mul, add_zero, zero_add] at e₁ e₂ m₁ m₂ m₃
           first
             | (left; linarith)
             | (right; linarith))
  · rintro (rfl | rfl)
    · refine ⟨(0, 0), by simp [quadratic], (1, 0), by simp [quadratic], by simp, ?_, ?_⟩ <;>
        rw [he] <;> norm_num [evalMonomial]
    · refine ⟨(1, 0), by simp [quadratic], (2, -1), by simp [quadratic], by simp, ?_, ?_⟩ <;>
        rw [he] <;> norm_num [evalMonomial]

/-- In `max 0 (max (x - 1) (2 x))` the middle monomial is never active. -/
theorem middle_not_mem_activeTerms (x : ℝ) :
    ((1, -1) : ℕ × ℝ) ∉ (quadratic 0 (-1) 0).activeTerms x := by
  intro h
  have e := (Finset.mem_filter.mp h).2
  rw [eval_quadratic] at e
  norm_num [evalMonomial] at e
  have m₁ := le_max_left (0 : ℝ) (max (-1 + x) (2 * x))
  have m₂ := (le_max_right (-1 + x) (2 * x)).trans (le_max_right (0 : ℝ) _)
  linarith

/-- So `0` is the only root of `max 0 (max (x - 1) (2 x))`. -/
theorem isRoot_hidden_middle_iff (x : ℝ) : (quadratic 0 (-1) 0).IsRoot x ↔ x = 0 := by
  have he := eval_quadratic 0 (-1) 0 x
  constructor
  · rintro ⟨t₁, h₁, t₂, h₂, hne, e₁, e₂⟩
    have a₁ : t₁ ∈ (quadratic 0 (-1) 0).activeTerms x := Finset.mem_filter.mpr ⟨h₁, e₁⟩
    have a₂ : t₂ ∈ (quadratic 0 (-1) 0).activeTerms x := Finset.mem_filter.mpr ⟨h₂, e₂⟩
    rw [he] at e₁ e₂
    simp only [quadratic, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hne
        | exact absurd a₁ (middle_not_mem_activeTerms x)
        | exact absurd a₂ (middle_not_mem_activeTerms x)
        | (simp only [evalMonomial, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero,
             zero_add] at e₁ e₂
           linarith)
  · rintro rfl
    refine ⟨(0, 0), by simp [quadratic], (2, 0), by simp [quadratic], by simp, ?_, ?_⟩ <;>
      rw [he] <;> norm_num [evalMonomial]

end TropicalPolynomial

end TropicalGeometry
