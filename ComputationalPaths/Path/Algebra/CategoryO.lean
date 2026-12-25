/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Category O

This module formalizes computations with Verma modules of the Lie algebra `sl₂`
using computational paths: the action on finite sums of weight vectors, its local
nilpotence, central characters, and dimensions of weight spaces.  The coefficients
are integers.

The last section has numerical and polynomial preliminaries only.  The category O
itself, projective covers, filtrations by Verma modules and the identification of
Kazhdan-Lusztig polynomials are not formalized, so the reciprocity of Bernstein,
Gelfand and Gelfand is not proved here.

## Key Constructions

| Definition/Theorem       | Description                                    |
|--------------------------|------------------------------------------------|
| `Sl2Action`              | Operators with the relations of `sl₂`          |
| `Sl2Action.casimir_comm` | The Casimir element is central                 |
| `verma`                  | Verma module, with finite sums as elements     |
| `raise_locally_nilpotent` | A power of the raising operator kills a vector |
| `verma_casimir`          | It acts by `λ (λ + 2)` on a Verma module       |
| `linkage`                | Verma modules with the same central character  |
| `singular_iff`           | Singular vectors of a Verma module             |
| `character_sequence`     | Weights of a Verma module and its quotient     |
| `KLPolynomial.eval_one`  | The value at 1 of a polynomial given by a list |
| `bgg_reciprocity`        | The matrix `DᵀD` for a table `D` of multiplicities |

## References

- Humphreys, "Representations of Semisimple Lie Algebras in the BGG Category O"
- Kazhdan–Lusztig, "Representations of Coxeter groups and Hecke algebras"
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace CategoryO

universe u

/-! ## Representations of `sl₂` -/

/-- Three elements of a ring with the relations of `sl₂`. -/
structure Sl2Action (A : Type u) [Ring A] where
  /-- The raising operator. -/
  e : A
  /-- The lowering operator. -/
  f : A
  /-- The weight operator. -/
  h : A
  /-- `[e, f] = h`. -/
  ef : Path (e * f) (f * e + h)
  /-- `[h, e] = 2 e`. -/
  he : Path (h * e) (e * h + 2 * e)
  /-- `[h, f] = -2 f`. -/
  hf : Path (h * f) (f * h - 2 * f)

namespace Sl2Action

variable {A : Type u} [Ring A] (S : Sl2Action A)

/-- The Casimir element `4 f e + h² + 2 h`. -/
def casimir : A := 4 * (S.f * S.e) + S.h * S.h + 2 * S.h

/-- It commutes with the raising operator. -/
noncomputable def casimir_comm : Path (S.casimir * S.e) (S.e * S.casimir) :=
  Path.stepChain (by
    have h1 := S.ef.toEq
    have h2 := S.he.toEq
    have e1 : S.h * S.h * S.e = S.e * S.h * S.h + 4 * (S.e * S.h) + 4 * S.e := by
      calc S.h * S.h * S.e = S.h * (S.h * S.e) := mul_assoc _ _ _
        _ = S.h * (S.e * S.h + 2 * S.e) := by rw [h2]
        _ = S.h * S.e * S.h + 2 * (S.h * S.e) := by noncomm_ring
        _ = _ := by rw [h2]; noncomm_ring
    have e2 : S.e * (S.f * S.e) = S.f * S.e * S.e + S.e * S.h + 2 * S.e := by
      rw [← mul_assoc, h1, add_mul, h2]
      noncomm_ring
    calc S.casimir * S.e
        = 4 * (S.f * S.e * S.e) + S.h * S.h * S.e + 2 * (S.h * S.e) := by
          unfold casimir; noncomm_ring
      _ = 4 * (S.f * S.e * S.e) + (S.e * S.h * S.h + 4 * (S.e * S.h) + 4 * S.e) +
          2 * (S.e * S.h + 2 * S.e) := by rw [e1, h2]
      _ = 4 * (S.f * S.e * S.e + S.e * S.h + 2 * S.e) + S.e * S.h * S.h + 2 * (S.e * S.h) := by
          noncomm_ring
      _ = 4 * (S.e * (S.f * S.e)) + S.e * S.h * S.h + 2 * (S.e * S.h) := by rw [e2]
      _ = S.e * S.casimir := by unfold casimir; noncomm_ring)

end Sl2Action

/-! ## Verma modules -/

/-- The finite sums `Σ xₖ vₖ` of weight vectors, where `vₖ` has the weight `λ - 2 k`. -/
abbrev WeightVectors : Type := Nat →₀ Int

/-- `f vₖ = vₖ₊₁`. -/
noncomputable def lower : AddMonoid.End WeightVectors where
  toFun := fun x => Finsupp.onFinset (x.support.image Nat.succ)
    (fun k => match k with
      | 0 => 0
      | k + 1 => x k)
    (fun k hk => by
      cases k with
      | zero => exact absurd rfl hk
      | succ k => exact Finset.mem_image.2 ⟨k, Finsupp.mem_support_iff.2 hk, rfl⟩)
  map_zero' := by
    refine Finsupp.ext (fun k => ?_)
    cases k <;> rfl
  map_add' := fun x y => by
    refine Finsupp.ext (fun k => ?_)
    cases k with
    | zero => exact (add_zero (0 : Int)).symm
    | succ k => rfl

/-- `e vₖ = k (λ - k + 1) vₖ₋₁`. -/
noncomputable def raise (wt : Int) : AddMonoid.End WeightVectors where
  toFun := fun x => Finsupp.onFinset (x.support.image Nat.pred)
    (fun k => ((k : Int) + 1) * (wt - k) * x (k + 1))
    (fun k hk => Finset.mem_image.2
      ⟨k + 1, Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hk), rfl⟩)
  map_zero' := Finsupp.ext (fun k => mul_zero (((k : Int) + 1) * (wt - k)))
  map_add' := fun x y =>
    Finsupp.ext (fun k => mul_add (((k : Int) + 1) * (wt - k)) (x (k + 1)) (y (k + 1)))

/-- `h vₖ = (λ - 2 k) vₖ`. -/
noncomputable def weight (wt : Int) : AddMonoid.End WeightVectors where
  toFun := fun x => Finsupp.onFinset x.support (fun k => (wt - 2 * k) * x k)
    (fun _ hk => Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hk))
  map_zero' := Finsupp.ext (fun k => mul_zero (wt - 2 * (k : Int)))
  map_add' := fun x y => Finsupp.ext (fun k => mul_add (wt - 2 * (k : Int)) (x k) (y k))

/-- A vector without coefficients from `N` on is killed by the `N`-th power of the raising
operator. -/
theorem raise_pow_eq_zero (wt : Int) (N : Nat) :
    ∀ x : WeightVectors, (∀ k, N ≤ k → x k = 0) → (raise wt ^ N) x = 0 := by
  induction N with
  | zero => exact fun x hx => Finsupp.ext (fun k => hx k (Nat.zero_le k))
  | succ N ih =>
      intro x hx
      rw [pow_succ]
      show (raise wt ^ N) (raise wt x) = 0
      refine ih _ (fun k hk => ?_)
      show ((k : Int) + 1) * (wt - k) * x (k + 1) = 0
      rw [hx (k + 1) (Nat.succ_le_succ hk), mul_zero]

/-- The raising operator is locally nilpotent, as the modules in category O require.  This
fails for infinite sums. -/
theorem raise_locally_nilpotent (wt : Int) (x : WeightVectors) :
    ∃ N : Nat, (raise wt ^ N) x = 0 := by
  obtain ⟨N, hN⟩ := x.support.exists_nat_subset_range
  refine ⟨N, raise_pow_eq_zero wt N x (fun k hk => ?_)⟩
  by_contra h
  exact absurd (Finset.mem_range.1 (hN (Finsupp.mem_support_iff.2 h))) (Nat.not_lt.2 hk)

/-- The Verma module with a highest weight, over the integers. -/
noncomputable def verma (wt : Int) : Sl2Action (AddMonoid.End WeightVectors) where
  e := raise wt
  f := lower
  h := weight wt
  ef := Path.stepChain (by
    refine AddMonoidHom.ext (fun x => Finsupp.ext (fun k => ?_))
    cases k with
    | zero =>
        show ((0 : Nat) + 1 : Int) * (wt - (0 : Nat)) * x 0 = 0 + (wt - 2 * (0 : Nat)) * x 0
        push_cast
        ring
    | succ k =>
        show (((k + 1 : Nat) : Int) + 1) * (wt - (k + 1 : Nat)) * x (k + 1) =
          ((k : Int) + 1) * (wt - k) * x (k + 1) + (wt - 2 * (k + 1 : Nat)) * x (k + 1)
        push_cast
        ring)
  he := Path.stepChain (by
    refine AddMonoidHom.ext (fun x => Finsupp.ext (fun k => ?_))
    rw [two_mul]
    show (wt - 2 * k) * (((k : Int) + 1) * (wt - k) * x (k + 1)) =
      ((k : Int) + 1) * (wt - k) * ((wt - 2 * (k + 1 : Nat)) * x (k + 1)) +
        (((k : Int) + 1) * (wt - k) * x (k + 1) + ((k : Int) + 1) * (wt - k) * x (k + 1))
    push_cast
    ring)
  hf := Path.stepChain (by
    refine AddMonoidHom.ext (fun x => Finsupp.ext (fun k => ?_))
    rw [two_mul]
    cases k with
    | zero =>
        show (wt - 2 * (0 : Nat)) * 0 = 0 - (0 + 0)
        ring
    | succ k =>
        show (wt - 2 * (k + 1 : Nat)) * x k = (wt - 2 * k) * x k - (x k + x k)
        push_cast
        ring)

/-- The central character of a Verma module. -/
def centralCharacter (wt : Int) : Int := wt * (wt + 2)

/-- The Casimir element acts by this number. -/
noncomputable def verma_casimir (wt : Int) (x : WeightVectors) (k : Nat) :
    Path ((verma wt).casimir x k) (centralCharacter wt * x k) :=
  Path.stepChain (by
    have h4 : (4 : AddMonoid.End WeightVectors) = 1 + 1 + (1 + 1) := by norm_num
    have h2 : (2 : AddMonoid.End WeightVectors) = 1 + 1 := by norm_num
    unfold Sl2Action.casimir centralCharacter
    rw [h4, h2]
    simp only [add_mul, one_mul]
    cases k with
    | zero =>
        show (0 : Int) + 0 + (0 + 0) + (wt - 2 * (0 : Nat)) * ((wt - 2 * (0 : Nat)) * x 0) +
          ((wt - 2 * (0 : Nat)) * x 0 + (wt - 2 * (0 : Nat)) * x 0) = _
        push_cast
        ring
    | succ k =>
        show ((k : Int) + 1) * (wt - k) * x (k + 1) + ((k : Int) + 1) * (wt - k) * x (k + 1) +
          (((k : Int) + 1) * (wt - k) * x (k + 1) + ((k : Int) + 1) * (wt - k) * x (k + 1)) +
          (wt - 2 * (k + 1 : Nat)) * ((wt - 2 * (k + 1 : Nat)) * x (k + 1)) +
          ((wt - 2 * (k + 1 : Nat)) * x (k + 1) + (wt - 2 * (k + 1 : Nat)) * x (k + 1)) = _
        push_cast
        ring)

/-! ## Blocks -/

/-- Two Verma modules have the same central character exactly if the weights are equal or
related by the reflection `λ ↦ -λ - 2`. -/
theorem linkage (wt μ : Int) :
    centralCharacter wt = centralCharacter μ ↔ μ = wt ∨ μ = -wt - 2 := by
  unfold centralCharacter
  constructor
  · intro h
    have h1 : (μ - wt) * (μ + wt + 2) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 h1 with h2 | h2
    · left; omega
    · right; omega
  · rintro (rfl | rfl) <;> ring

/-- The vector `vₖ` with `k > 0` is killed by the raising operator exactly if `k = λ + 1`.
Then it generates a Verma module inside the first one. -/
theorem singular_iff (wt : Int) (k : Nat) :
    (k : Int) * (wt - k + 1) = 0 ↔ k = 0 ∨ (k : Int) = wt + 1 := by
  rw [mul_eq_zero]
  constructor
  · rintro (h | h)
    · left; exact_mod_cast h
    · right; omega
  · rintro (h | h)
    · left; exact_mod_cast h
    · right; omega

/-- The coefficient in `singular_iff` is that of the raising operator. -/
theorem raise_basis (wt : Int) (k j : Nat) :
    raise wt (Finsupp.single (k + 1) 1) j =
      if j = k then ((k + 1 : Nat) : Int) * (wt - (k + 1 : Nat) + 1) else 0 := by
  show ((j : Int) + 1) * (wt - j) * (Finsupp.single (k + 1) (1 : Int)) (j + 1) = _
  by_cases h : j = k
  · subst h
    rw [Finsupp.single_eq_same, if_pos rfl]
    push_cast
    ring
  · rw [if_neg h, Finsupp.single_apply, if_neg (by omega), mul_zero]

/-! ## Characters -/

/-- The dimension of a weight space of the Verma module with highest weight `wt`. -/
def vermaDim (wt μ : Int) : Nat := if μ ≤ wt ∧ (wt - μ) % 2 = 0 then 1 else 0

/-- The dimension of a weight space of the simple module with highest weight `n`. -/
def simpleDim (n : Nat) (μ : Int) : Nat :=
  if -(n : Int) ≤ μ ∧ μ ≤ n ∧ ((n : Int) - μ) % 2 = 0 then 1 else 0

/-- The Verma module with highest weight `n ≥ 0` consists of the simple module and the Verma
module with the linked weight `-n - 2`. -/
noncomputable def character_sequence (n : Nat) (μ : Int) :
    Path (vermaDim n μ) (simpleDim n μ + vermaDim (-n - 2) μ) :=
  Path.stepChain (by
    unfold vermaDim simpleDim
    split_ifs <;> omega)

/-! ## Numerical and polynomial preliminaries

A type for the coefficients of a Kazhdan-Lusztig polynomial, and the numbers that the
reciprocity of Bernstein, Gelfand and Gelfand predicts for a block with two weights. -/

/-- A polynomial with natural coefficients, the type of the Kazhdan-Lusztig polynomials.
No polynomial is identified here as the one of a pair of Weyl group elements. -/
structure KLPolynomial where
  /-- The coefficients, beginning with the leading one. -/
  coeffs : List Nat

/-- The value of the polynomial, by Horner's rule: `[a, b]` has the value `a q + b`. -/
def KLPolynomial.eval (p : KLPolynomial) (q : Nat) : Nat :=
  p.coeffs.foldl (fun acc c => acc * q + c) 0

/-- The order of the coefficients: `q + 2` at 3 is 5. -/
theorem KLPolynomial.eval_example : KLPolynomial.eval ⟨[1, 2]⟩ 3 = 5 := by decide

/-- The value at 1 is the sum of the coefficients. -/
noncomputable def KLPolynomial.eval_one (p : KLPolynomial) : Path (p.eval 1) p.coeffs.sum :=
  Path.stepChain (by
    have key : ∀ (l : List Nat) (a : Nat),
        l.foldl (fun acc c => acc * 1 + c) a = a + l.sum := by
      intro l
      induction l with
      | nil => exact fun _ => rfl
      | cons b l ih =>
          intro a
          rw [List.foldl_cons, ih, List.sum_cons, Nat.mul_one, Nat.add_assoc]
    exact (key p.coeffs 0).trans (Nat.zero_add _))

/-- A table for the multiplicities of the simple modules in the Verma modules of a block with
two weights.  The index `true` is the dominant weight.  The table is a definition; its first
row agrees with the dimensions of the weight spaces by `multiplicity_dim`. -/
def multiplicity : Bool → Bool → Nat
  | true, _ => 1
  | false, true => 0
  | false, false => 1

/-- The matrix `DᵀD` for the table `D` of multiplicities.  By reciprocity it is the Cartan
matrix of the block, which is not proved here. -/
def cartan (s t : Bool) : Nat :=
  multiplicity true s * multiplicity true t + multiplicity false s * multiplicity false t

/-- The entries of `cartan`.  These are the numbers that the reciprocity of Bernstein, Gelfand
and Gelfand predicts for the multiplicities of the simple modules in the projective covers.
Only the matrix product is computed: there are no projective covers in this file. -/
theorem bgg_reciprocity :
    (cartan true true, cartan true false, cartan false true, cartan false false) =
      (1, 1, 1, 2) := by
  decide

/-- The row of `multiplicity` for the dominant weight agrees with `character_sequence`: the
dimensions of the weight spaces add up. -/
theorem multiplicity_dim (n : Nat) (μ : Int) :
    vermaDim n μ = multiplicity true true * simpleDim n μ +
      multiplicity true false * vermaDim (-n - 2) μ := by
  rw [(character_sequence n μ).toEq]
  simp [multiplicity]

end CategoryO
end Algebra
end Path
end ComputationalPaths
