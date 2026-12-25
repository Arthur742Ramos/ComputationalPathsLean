/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Motivic Homotopy Theory

This module formalizes naive A¹-homotopies in the computational paths framework:
two points of a scheme over a ring `K` are homotopic if they are the values at 0
and 1 of a point over `K[t]`. The schemes are the affine line, the multiplicative
group and the general linear group. The last section has the gluing condition for
functions on a Zariski cover, the simplest case of descent.

## Mathematical Background

Motivic homotopy theory (Morel–Voevodsky) provides a homotopy theory for
algebraic varieties in which the affine line A¹ is contractible. Motivic spaces
and spectra, the Nisnevich topology and algebraic K-theory are not formalized
here.

## Key Results

| Definition/Theorem | Description |
|-------------------|-------------|
| `affine_line_contractible` | All points of A¹ are homotopic |
| `units_rigid` | Homotopic points of the multiplicative group are equal |
| `A1Homotopic` | Homotopy of invertible matrices |
| `A1Homotopic.mul` | Homotopies can be multiplied |
| `A1Homotopic.det` | Homotopic matrices have the same determinant |
| `elementary_homotopic` | Elementary matrices are homotopic to the identity |
| `whitehead_homotopic` | So is the diagonal matrix with entries `u` and `u⁻¹` |
| `glue` | Functions on a cover of an affine scheme can be glued |
| `glue_needs_cover` | This fails if the sets don't cover it |

## References

- Morel–Voevodsky, "A¹-homotopy theory of schemes"
- Voevodsky, "Motivic cohomology with Z/2-coefficients"
- Jardine, "Motivic Symmetric Spectra"
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace MotivicHomotopy

universe u v

open Polynomial

variable {K : Type u} [CommRing K]

/-! ## The affine line and the multiplicative group -/

/-- Any two points of the affine line are homotopic. -/
theorem affine_line_contractible (x y : K) : ∃ h : K[X], h.eval 0 = x ∧ h.eval 1 = y :=
  ⟨C x + X * C (y - x), by simp, by simp⟩

/-- Homotopic points of the multiplicative group of a domain are equal, because a unit of `K[t]`
is constant. -/
noncomputable def units_rigid [IsDomain K] (h : K[X]) (hh : IsUnit h) :
    Path (h.eval 0) (h.eval 1) :=
  Path.stepChain (by
    obtain ⟨r, _, rfl⟩ := Polynomial.isUnit_iff.1 hh
    rw [eval_C, eval_C])

/-- In particular 1 and -1 are not homotopic in the multiplicative group of the integers, although
they are in the affine line. -/
theorem units_not_connected : ¬ ∃ h : Int[X], IsUnit h ∧ h.eval 0 = 1 ∧ h.eval 1 = -1 := by
  rintro ⟨h, hh, h0, h1⟩
  have h2 := (units_rigid h hh).toEq
  rw [h0, h1] at h2
  exact absurd h2 (by decide)

/-! ## Invertible matrices -/

section Matrices

variable {n : Type v} [Fintype n] [DecidableEq n]

/-- The value of a matrix of polynomials at a point. -/
noncomputable def evalAt (c : K) (H : Matrix n n K[X]) : Matrix n n K :=
  (evalRingHom c).mapMatrix H

/-- A homotopy of invertible matrices: an invertible matrix over `K[t]` with the given values at
0 and 1. -/
def A1Homotopic (A B : Matrix n n K) : Prop :=
  ∃ H : Matrix n n K[X], IsUnit H.det ∧ evalAt 0 H = A ∧ evalAt 1 H = B

/-- Every invertible matrix is homotopic to itself. -/
theorem A1Homotopic.refl (A : Matrix n n K) (hA : IsUnit A.det) : A1Homotopic A A := by
  have h : ∀ c : K, evalAt c (C.mapMatrix A) = A := by
    intro c
    ext i j
    show (C (A i j)).eval c = A i j
    exact eval_C
  refine ⟨C.mapMatrix A, ?_, h 0, h 1⟩
  rw [← RingHom.map_det]
  exact hA.map C

/-- The product of two homotopies. -/
theorem A1Homotopic.mul {A B A' B' : Matrix n n K} (h : A1Homotopic A B)
    (h' : A1Homotopic A' B') : A1Homotopic (A * A') (B * B') := by
  obtain ⟨H, hH, rfl, rfl⟩ := h
  obtain ⟨H', hH', rfl, rfl⟩ := h'
  refine ⟨H * H', ?_, map_mul _ _ _, map_mul _ _ _⟩
  rw [Matrix.det_mul]
  exact hH.mul hH'

/-- Homotopic matrices over a domain have the same determinant. -/
noncomputable def A1Homotopic.det [IsDomain K] {A B : Matrix n n K} (h : A1Homotopic A B) :
    Path A.det B.det :=
  Path.stepChain (by
    obtain ⟨H, hH, rfl, rfl⟩ := h
    have key : ∀ c : K, (evalAt c H).det = H.det.eval c := fun c =>
      (RingHom.map_det (evalRingHom c) H).symm
    rw [key, key]
    exact (units_rigid H.det hH).toEq)

end Matrices

/-- The matrix with an entry above the diagonal is homotopic to the identity. -/
theorem elementary_homotopic (a : K) :
    A1Homotopic (1 : Matrix (Fin 2) (Fin 2) K) !![1, a; 0, 1] := by
  refine ⟨!![1, C a * X; 0, 1], ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [evalAt]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [evalAt]

/-- So is the one with an entry below it. -/
theorem elementary_homotopic' (a : K) :
    A1Homotopic (1 : Matrix (Fin 2) (Fin 2) K) !![1, 0; a, 1] := by
  refine ⟨!![1, 0; C a * X, 1], ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [evalAt]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [evalAt]

/-- The diagonal matrix with the entries `u` and `u⁻¹` is homotopic to the identity, because it
is a product of elementary matrices.  The unit `u` itself isn't homotopic to 1. -/
theorem whitehead_homotopic (u v : K) (h : u * v = 1) :
    A1Homotopic (1 : Matrix (Fin 2) (Fin 2) K) !![u, 0; 0, v] := by
  have h1 := (((((elementary_homotopic u).mul (elementary_homotopic' (-v))).mul
    (elementary_homotopic u)).mul (elementary_homotopic (-1))).mul
    (elementary_homotopic' (1 : K))).mul (elementary_homotopic (-1))
  simp only [mul_one] at h1
  have h2 : !![1, u; 0, 1] * !![1, 0; -v, 1] * !![1, u; 0, 1] * !![1, -1; 0, 1] *
      !![1, 0; 1, 1] * !![1, -1; 0, 1] = !![u, 0; 0, v] := by
    simp only [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;>
      first
        | linear_combination h
        | linear_combination -h
        | linear_combination u * h
        | linear_combination (-u) * h
        | linear_combination (u - 1) * h
        | linear_combination (1 - u) * h
        | linear_combination (2 * u) * h
        | ring
  rwa [h2] at h1

/-- The diagonal matrix with the entries 1 and -1 is not homotopic to the identity over the
integers. -/
theorem reflection_not_homotopic :
    ¬ A1Homotopic (1 : Matrix (Fin 2) (Fin 2) Int) !![1, 0; 0, -1] := by
  intro h
  have h1 := h.det.toEq
  rw [Matrix.det_one, Matrix.det_fin_two_of] at h1
  exact absurd h1 (by decide)

/-! ## Gluing -/

/-- Let `f` and `g` generate the unit ideal of `A`, so that the open sets where they are
invertible cover the affine scheme of `A`.  An element `x` of a larger ring that becomes a
function on both open sets, that is, `fⁿ x` and `gᵐ x` are in `A`, is a function. -/
theorem glue {A : Type u} {F : Type v} [CommRing A] [CommRing F] (ι : A →+* F) (f g : A)
    (hfg : IsCoprime f g) (x : F) (n m : Nat) (a b : A) (ha : ι (f ^ n) * x = ι a)
    (hb : ι (g ^ m) * x = ι b) : ∃ c, ι c = x := by
  obtain ⟨r, s, h⟩ := hfg.pow (m := n) (n := m)
  refine ⟨r * a + s * b, ?_⟩
  rw [map_add, map_mul, map_mul, ← ha, ← hb]
  have h1 : ι r * ι (f ^ n) + ι s * ι (g ^ m) = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, h, map_one]
  linear_combination x * h1

/-- For `f = g = 2` the open sets don't cover the scheme of the integers, and the function
`1/2` on them doesn't extend. -/
theorem glue_needs_cover :
    ((2 : Int) : Rat) * (1 / 2) = ((1 : Int) : Rat) ∧ ¬ ∃ c : Int, (c : Rat) = 1 / 2 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨c, h⟩
  have h1 : ((2 * c : Int) : Rat) = ((1 : Int) : Rat) := by
    push_cast
    rw [h]
    norm_num
  have h2 := Int.cast_injective h1
  omega

end MotivicHomotopy
end Algebra
end Path
end ComputationalPaths
