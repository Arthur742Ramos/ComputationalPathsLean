/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Geometric Langlands Program

This module formalizes two computations for rank two that occur in the geometric
Langlands program: the Hitchin map with its section, on the level of matrices,
and the Hecke relations at one prime with their Satake parameters. The
correspondence itself, D-modules and the affine Grassmannian are not formalized.

## Main Results

- `hitchin_conj`: the Hitchin map is invariant under conjugation
- `hitchinData`: it has a section, the Kostant section
- `hitchin_not_injective`: it is not injective, because of the nilpotent cone
- `kostant_slice`: a regular element is conjugate to one value of the section
- `satake_recursion`: the characters `xⁿ + xⁿ⁻¹y + ⋯ + yⁿ` satisfy the Hecke relations
- `hecke_eigenvalues_unique`: an eigenvalue system is determined by its Satake parameters
- `divisor_sum`: the parameters `p` and 1 give the sum of the divisors of `pⁿ`

## References

- Frenkel, "Lectures on the Langlands program and conformal field theory"
- Beilinson-Drinfeld, "Quantization of Hitchin's integrable system"
- Mirkovic-Vilonen, "Geometric Langlands duality and representations"
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace GeometricLanglandsPaths

universe u v

/-! ## Higgs fields of rank two -/

/-- A traceless matrix of size two: a Higgs field at a point. -/
@[ext] structure Higgs (R : Type u) where
  /-- The diagonal entry. -/
  a : R
  /-- The entry above the diagonal. -/
  b : R
  /-- The entry below the diagonal. -/
  c : R

section Hitchin

variable {R : Type u} [CommRing R]

/-- The Hitchin map: the determinant. -/
def hitchinMap (φ : Higgs R) : R := -(φ.a * φ.a) - φ.b * φ.c

/-- Conjugation by the matrix with the rows `(p, q)` and `(r, s)` of determinant 1. -/
def conj (p q r s : R) (φ : Higgs R) : Higgs R where
  a := (p * φ.a + q * φ.c) * s - (p * φ.b - q * φ.a) * r
  b := (p * φ.b - q * φ.a) * p - (p * φ.a + q * φ.c) * q
  c := (r * φ.a + s * φ.c) * s - (r * φ.b - s * φ.a) * r

/-- The Hitchin map is invariant under conjugation. -/
noncomputable def hitchin_conj (p q r s : R) (h : p * s - q * r = 1) (φ : Higgs R) :
    Path (hitchinMap (conj p q r s φ)) (hitchinMap φ) :=
  Path.stepChain (by
    have h2 : hitchinMap (conj p q r s φ) = (p * s - q * r) ^ 2 * hitchinMap φ := by
      simp only [hitchinMap, conj]
      ring
    rw [h2, h, one_pow, one_mul])

/-- A map with a section, as for the Hitchin fibration. -/
structure HitchinData (Moduli : Type u) (Base : Type v) where
  /-- The Hitchin map. -/
  hitchin_map : Moduli → Base
  /-- The section. -/
  hitchin_section : Base → Moduli
  /-- It is a section. -/
  section_spec : ∀ b, Path (hitchin_map (hitchin_section b)) b

/-- The Hitchin map of rank two with the Kostant section. -/
noncomputable def hitchinData (R : Type u) [CommRing R] : HitchinData (Higgs R) R where
  hitchin_map := hitchinMap
  hitchin_section := fun d => ⟨0, -d, 1⟩
  section_spec := fun d => Path.stepChain (by
    show -(0 * 0) - -d * 1 = d
    ring)

/-- The Hitchin map is not injective: a nilpotent matrix has the same image as zero. -/
theorem hitchin_not_injective :
    hitchinMap (⟨0, 1, 0⟩ : Higgs Int) = hitchinMap ⟨0, 0, 0⟩ ∧
      (⟨0, 1, 0⟩ : Higgs Int) ≠ ⟨0, 0, 0⟩ :=
  ⟨by decide, fun h => absurd (_root_.congrArg Higgs.b h) (by decide)⟩

/-- Kostant's slice: a Higgs field with lower entry 1 is conjugate to the value of the section
by exactly one unipotent upper triangular matrix. -/
theorem kostant_slice (φ : Higgs R) (h : φ.c = 1) :
    ∃! x : R, conj 1 x 0 1 φ = (hitchinData R).hitchin_section (hitchinMap φ) := by
  refine ⟨-φ.a, ?_, ?_⟩
  · ext
    · show (1 * φ.a + -φ.a * φ.c) * 1 - (1 * φ.b - -φ.a * φ.a) * 0 = 0
      rw [h]
      ring
    · show (1 * φ.b - -φ.a * φ.a) * 1 - (1 * φ.a + -φ.a * φ.c) * -φ.a =
        -(-(φ.a * φ.a) - φ.b * φ.c)
      rw [h]
      ring
    · show (0 * φ.a + 1 * φ.c) * 1 - (0 * φ.b - 1 * φ.a) * 0 = 1
      rw [h]
      ring
  · intro x hx
    have h1 : (1 * φ.a + x * φ.c) * 1 - (1 * φ.b - x * φ.a) * 0 = 0 := _root_.congrArg Higgs.a hx
    rw [h] at h1
    linear_combination h1

end Hitchin

/-! ## Hecke relations and Satake parameters -/

section Hecke

variable {R : Type u} [CommRing R]

/-- The character of the `n`-th symmetric power at the Satake parameters `x` and `y`. -/
def character (x y : R) (n : Nat) : R := ∑ i ∈ Finset.range (n + 1), x ^ i * y ^ (n - i)

/-- The recursion by the last power. -/
theorem character_succ (x y : R) (n : Nat) :
    character x y (n + 1) = y * character x y n + x ^ (n + 1) := by
  unfold character
  rw [Finset.sum_range_succ, Finset.mul_sum, Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have h : n + 1 - i = (n - i) + 1 := by
    have := Finset.mem_range.1 hi
    omega
  rw [h, pow_succ]
  ring

/-- The characters satisfy the relation of the Hecke operators `T(pⁿ)`, where `q` is the
product of the parameters. -/
noncomputable def satake_recursion (x y : R) (n : Nat) :
    Path (character x y 1 * character x y (n + 1))
      (character x y (n + 2) + x * y * character x y n) :=
  Path.stepChain (by
    have h1 : character x y 1 = y + x := by
      simp [character, Finset.sum_range_succ]
    have h2 := character_succ x y n
    have h3 := character_succ x y (n + 1)
    rw [h1, h3]
    have h4 : x ^ (n + 1 + 1) = x * x ^ (n + 1) := pow_succ' x (n + 1)
    linear_combination x * h2 - h4)

/-- The eigenvalues of the Hecke operators at one prime. -/
structure HeckeEigensystem (R : Type u) [CommRing R] (q : R) where
  /-- The eigenvalue of `T(pⁿ)`. -/
  eigenvalue : Nat → R
  /-- The operator `T(1)` is the identity. -/
  at_one : eigenvalue 0 = 1
  /-- The Hecke relation. -/
  relation : ∀ n, Path (eigenvalue 1 * eigenvalue (n + 1))
    (eigenvalue (n + 2) + q * eigenvalue n)

/-- The eigensystem of two Satake parameters. -/
noncomputable def ofSatake (x y : R) : HeckeEigensystem R (x * y) where
  eigenvalue := character x y
  at_one := by simp [character]
  relation := satake_recursion x y

/-- An eigensystem is determined by its Satake parameters: the roots of the polynomial
`t² - a₁ t + q`. -/
theorem hecke_eigenvalues_unique {q : R} (X : HeckeEigensystem R q) (x y : R) (hq : x * y = q)
    (h1 : x + y = X.eigenvalue 1) (n : Nat) : X.eigenvalue n = character x y n := by
  subst hq
  have key : X.eigenvalue n = character x y n ∧
      X.eigenvalue (n + 1) = character x y (n + 1) := by
    induction n with
    | zero =>
        refine ⟨X.at_one.trans (ofSatake x y).at_one.symm, ?_⟩
        rw [← h1]
        simp [character, Finset.sum_range_succ, add_comm]
    | succ n ih =>
        refine ⟨ih.2, ?_⟩
        have e1 := (X.relation n).toEq
        have e2 := (satake_recursion x y n).toEq
        have e3 : character x y 1 = X.eigenvalue 1 := by
          rw [← h1]
          simp [character, Finset.sum_range_succ, add_comm]
        rw [ih.1, ih.2] at e1
        rw [e3] at e2
        exact add_right_cancel (e1.symm.trans e2)
  exact key.1

end Hecke

/-- The parameters `p` and 1 give the sum of the divisors of `pⁿ`: the eigenvalues of the
Eisenstein series. -/
theorem divisor_sum (p : Nat) (hp : p.Prime) (n : Nat) :
    character (p : Int) 1 n = ((∑ d ∈ (p ^ n).divisors, d : Nat) : Int) := by
  rw [Nat.sum_divisors_prime_pow hp]
  unfold character
  push_cast
  exact Finset.sum_congr rfl (fun i _ => by rw [one_pow, mul_one])

end GeometricLanglandsPaths
end Algebra
end Path
end ComputationalPaths
