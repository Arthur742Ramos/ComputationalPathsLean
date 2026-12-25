/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Basic

/-!
# Cohomology of line bundles on the projective line

The Čech complex of the line bundle `O(d)` for the cover of the projective line by two
affine lines. A section over the intersection is a Laurent polynomial. It is defined on
the first line if it has no negative exponents, and on the second one if it has no
exponents above `d`.

## Key Results

- `isGlobal_iff`: the global sections have the exponents from 0 to `d`
- `isBoundary_iff`: the boundaries have no exponent strictly between `d` and 0
- `h0`, `h1`: the dimensions, and `riemannRoch`: `h⁰ - h¹ = d + 1`
- `serreDualityPath`: `h¹(d) = h⁰(-2 - d)`
- `residue_pairing`: a class is zero exactly if its products with the sections of
  `O(-2 - d)` have the residue 0
- `eulerSequence`: the Euler characteristic is additive, and `h⁰` isn't
- `wrong_genus`: the formula for a curve of genus 1 fails

## References

- Hartshorne, "Algebraic Geometry", Chapters III and IV
-/

namespace ComputationalPaths
namespace AlgebraicGeometry
namespace Cohomology

open Path

universe u

variable {k : Type u} [AddCommGroup k]

/-! ## The Čech complex -/

/-- A Laurent polynomial is defined on the first line if it has no negative exponents. -/
def OnFirst (f : Int →₀ k) : Prop := ∀ n < 0, f n = 0

/-- A section of `O(d)` is defined on the second line if it has no exponents above `d`. -/
def OnSecond (d : Int) (f : Int →₀ k) : Prop := ∀ n > d, f n = 0

/-- The global sections of `O(d)` are defined on both lines. -/
def IsGlobal (d : Int) (f : Int →₀ k) : Prop := OnFirst f ∧ OnSecond d f

/-- The boundaries of the Čech complex are the differences of sections over the two lines. -/
def IsBoundary (d : Int) (h : Int →₀ k) : Prop :=
  ∃ f g : Int →₀ k, OnFirst f ∧ OnSecond d g ∧ g - f = h

/-- The global sections have the exponents from 0 to `d`. -/
theorem isGlobal_iff (d : Int) (f : Int →₀ k) :
    IsGlobal d f ↔ ∀ n, n ∉ Finset.Icc 0 d → f n = 0 := by
  constructor
  · intro h n hn
    rw [Finset.mem_Icc] at hn
    by_cases h0 : n < 0
    · exact h.1 n h0
    · exact h.2 n (by omega)
  · intro h
    exact ⟨fun n hn => h n (by rw [Finset.mem_Icc]; omega),
      fun n hn => h n (by rw [Finset.mem_Icc]; omega)⟩

/-- The boundaries are the Laurent polynomials without an exponent strictly between `d` and 0. -/
theorem isBoundary_iff (d : Int) (h : Int →₀ k) :
    IsBoundary d h ↔ ∀ n ∈ Finset.Ioo d 0, h n = 0 := by
  constructor
  · rintro ⟨f, g, hf, hg, rfl⟩ n hn
    rw [Finset.mem_Ioo] at hn
    rw [Finsupp.sub_apply, hf n hn.2, hg n hn.1, sub_zero]
  · intro hh
    refine ⟨-h.filter (d < ·), h.filter (· ≤ d), fun n hn => ?_, fun n hn => ?_, ?_⟩
    · rw [Finsupp.neg_apply, Finsupp.filter_apply]
      split
      · rename_i h1
        rw [hh n (Finset.mem_Ioo.2 ⟨h1, hn⟩), neg_zero]
      · exact neg_zero
    · exact Finsupp.filter_apply_neg _ _ (not_le.2 hn)
    · ext n
      rw [Finsupp.sub_apply, Finsupp.neg_apply, sub_neg_eq_add, Finsupp.filter_apply,
        Finsupp.filter_apply]
      by_cases h1 : n ≤ d
      · rw [if_pos h1, if_neg (not_lt.2 h1), add_zero]
      · rw [if_neg h1, if_pos (not_le.1 h1), zero_add]

/-! ## Dimensions -/

/-- The dimension of the space of global sections: the number of exponents from 0 to `d`. -/
def h0 (d : Int) : Nat := (Finset.Icc 0 d).card

/-- The dimension of the first cohomology: the number of exponents strictly between `d` and 0. -/
def h1 (d : Int) : Nat := (Finset.Ioo d 0).card

/-- The value of `h⁰`. -/
theorem h0_eq (d : Int) : h0 d = (d + 1).toNat := by
  rw [h0, Int.card_Icc, sub_zero]

/-- The value of `h¹`. -/
theorem h1_eq (d : Int) : h1 d = (-d - 1).toNat := by
  rw [h1, Int.card_Ioo, zero_sub]

/-- The Euler characteristic. -/
def eulerChar (d : Int) : Int := h0 d - h1 d

/-- The theorem of Riemann and Roch for the projective line. -/
noncomputable def riemannRoch (d : Int) : Path (eulerChar d) (d + 1) :=
  Path.stepChain (by
    rw [eulerChar, h0_eq, h1_eq]
    omega)

/-- Serre duality for the dimensions; the canonical bundle is `O(-2)`. -/
noncomputable def serreDualityPath (d : Int) : Path (h1 d) (h0 (-2 - d)) :=
  Path.stepChain (by
    rw [h0_eq, h1_eq]
    omega)

/-- Riemann-Roch for the sum of line bundles: the Euler characteristic is the degree plus the
rank. -/
noncomputable def riemannRochSum (l : List Int) :
    Path (l.map eulerChar).sum (l.sum + l.length) :=
  Path.stepChain (by
    induction l with
    | nil => rfl
    | cons d l ih =>
        rw [List.map_cons, List.sum_cons, List.sum_cons, ih, (riemannRoch d).toEq, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        omega)

/-- The pairing of Serre duality: a Laurent polynomial is a boundary exactly if its product with
every section `xᵐ` of `O(-2 - d)` has the residue 0.  The residue is the coefficient at the
exponent -1. -/
theorem residue_pairing (d : Int) (h : Int →₀ k) :
    IsBoundary d h ↔ ∀ m ∈ Finset.Icc 0 (-2 - d), h (-1 - m) = 0 := by
  rw [isBoundary_iff]
  constructor
  · intro hh m hm
    rw [Finset.mem_Icc] at hm
    exact hh _ (Finset.mem_Ioo.2 (by omega))
  · intro hh n hn
    rw [Finset.mem_Ioo] at hn
    have h1 := hh (-1 - n) (Finset.mem_Icc.2 (by omega))
    rwa [show -1 - (-1 - n) = n by omega] at h1

/-- The monomial `x⁻¹` isn't a boundary for `O(-2)`, and it is one for `O(-1)`. -/
theorem inverse_monomial {a : k} (ha : a ≠ 0) :
    ¬ IsBoundary (-2) (Finsupp.single (-1) a) ∧ IsBoundary (-1) (Finsupp.single (-1) a) := by
  constructor
  · intro h
    exact ha (Finsupp.single_eq_same.symm.trans
      ((isBoundary_iff _ _).1 h (-1) (by decide)))
  · refine (isBoundary_iff _ _).2 (fun n hn => ?_)
    rw [Finset.mem_Ioo] at hn
    omega

/-- The Euler characteristic is additive in the exact sequence from `O(-2)` over the sum of two
copies of `O(-1)` to `O(0)`, and `h⁰` isn't. -/
theorem eulerSequence :
    eulerChar (-1) + eulerChar (-1) = eulerChar (-2) + eulerChar 0 ∧
      h0 (-1) + h0 (-1) ≠ h0 (-2) + h0 0 := by
  decide

/-- For a curve of genus 1 the Euler characteristic would be the degree, and the canonical bundle
would have the degree 0.  Both fail here. -/
theorem wrong_genus : eulerChar 0 ≠ 0 ∧ h1 (-2) ≠ h0 (0 - -2) := by
  decide

end Cohomology
end AlgebraicGeometry
end ComputationalPaths
