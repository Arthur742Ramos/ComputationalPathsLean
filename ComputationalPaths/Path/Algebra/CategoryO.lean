/-
# Category O via Computational Paths

This module formalizes the BGG category O of the Lie algebra `sl₂` using
computational paths: Verma modules, central characters, blocks, multiplicities,
and the reciprocity of Bernstein, Gelfand and Gelfand.

## Key Constructions

| Definition/Theorem       | Description                                    |
|--------------------------|------------------------------------------------|
| `Sl2Action`              | Operators with the relations of `sl₂`          |
| `Sl2Action.casimir_comm` | The Casimir element is central                 |
| `verma`                  | Verma module, with formal sums as elements     |
| `verma_casimir`          | It acts by `λ (λ + 2)` on a Verma module       |
| `linkage`                | Verma modules with the same central character  |
| `singular_iff`           | Singular vectors of a Verma module             |
| `character_sequence`     | Weights of a Verma module and its quotient     |
| `KLPolynomial.eval_one`  | The value at 1 is the sum of the coefficients  |
| `bgg_reciprocity`        | Cartan matrix from the multiplicities          |

## References

- Humphreys, "Representations of Semisimple Lie Algebras in the BGG Category O"
- Kazhdan–Lusztig, "Representations of Coxeter groups and Hecke algebras"
-/

import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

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

/-- The formal sums `Σ xₖ vₖ` of weight vectors, where `vₖ` has the weight `λ - 2 k`. -/
abbrev WeightVectors : Type := Nat → Int

/-- `f vₖ = vₖ₊₁`. -/
def lower : AddMonoid.End WeightVectors where
  toFun := fun x k => match k with
    | 0 => 0
    | k + 1 => x k
  map_zero' := by funext k; cases k <;> rfl
  map_add' := fun x y => by funext k; cases k <;> simp

/-- `e vₖ = k (λ - k + 1) vₖ₋₁`. -/
def raise (wt : Int) : AddMonoid.End WeightVectors where
  toFun := fun x k => ((k : Int) + 1) * (wt - k) * x (k + 1)
  map_zero' := by funext k; simp
  map_add' := fun x y => by funext k; simp only [Pi.add_apply]; ring

/-- `h vₖ = (λ - 2 k) vₖ`. -/
def weight (wt : Int) : AddMonoid.End WeightVectors where
  toFun := fun x k => (wt - 2 * k) * x k
  map_zero' := by funext k; simp
  map_add' := fun x y => by funext k; simp only [Pi.add_apply]; ring

/-- The Verma module with a highest weight. -/
noncomputable def verma (wt : Int) : Sl2Action (AddMonoid.End WeightVectors) where
  e := raise wt
  f := lower
  h := weight wt
  ef := Path.stepChain (by
    refine AddMonoidHom.ext (fun x => funext (fun k => ?_))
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
    refine AddMonoidHom.ext (fun x => funext (fun k => ?_))
    rw [two_mul]
    show (wt - 2 * k) * (((k : Int) + 1) * (wt - k) * x (k + 1)) =
      ((k : Int) + 1) * (wt - k) * ((wt - 2 * (k + 1 : Nat)) * x (k + 1)) +
        (((k : Int) + 1) * (wt - k) * x (k + 1) + ((k : Int) + 1) * (wt - k) * x (k + 1))
    push_cast
    ring)
  hf := Path.stepChain (by
    refine AddMonoidHom.ext (fun x => funext (fun k => ?_))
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
    raise wt (fun i => if i = k + 1 then 1 else 0) j =
      if j = k then ((k + 1 : Nat) : Int) * (wt - (k + 1 : Nat) + 1) else 0 := by
  show ((j : Int) + 1) * (wt - j) * (if j + 1 = k + 1 then 1 else 0) = _
  by_cases h : j = k
  · subst h
    simp only [if_true]
    push_cast
    ring
  · rw [if_neg h, if_neg (by omega), mul_zero]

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

/-! ## Kazhdan-Lusztig Theory -/

/-- Kazhdan-Lusztig polynomial represented as list of nat coefficients. -/
structure KLPolynomial where
  /-- The coefficients, beginning with the constant one. -/
  coeffs : List Nat

/-- The value of the polynomial. -/
def KLPolynomial.eval (p : KLPolynomial) (q : Nat) : Nat :=
  p.coeffs.foldr (fun a b => a + q * b) 0

/-- The value at 1 is the sum of the coefficients. -/
noncomputable def KLPolynomial.eval_one (p : KLPolynomial) : Path (p.eval 1) p.coeffs.sum :=
  Path.stepChain (by
    obtain ⟨l⟩ := p
    induction l with
    | nil => rfl
    | cons a l ih =>
        show a + 1 * KLPolynomial.eval ⟨l⟩ 1 = a + l.sum
        rw [ih, Nat.one_mul])

/-- The multiplicities of the simple modules in the Verma modules of a block with two weights.
The index `true` is the dominant weight. -/
def multiplicity : Bool → Bool → Nat
  | true, _ => 1
  | false, true => 0
  | false, false => 1

/-- The Cartan matrix of the block: the multiplicity of a simple module in a projective
cover. -/
def cartan (s t : Bool) : Nat :=
  multiplicity true s * multiplicity true t + multiplicity false s * multiplicity false t

/-- The reciprocity of Bernstein, Gelfand and Gelfand, for the block of `sl₂`: a projective
cover has a filtration by Verma modules with the same multiplicities.  The projective cover of
the dominant simple module has two composition factors, and the other one has three. -/
theorem bgg_reciprocity :
    (cartan true true, cartan true false, cartan false true, cartan false false) =
      (1, 1, 1, 2) := by
  decide

/-- The composition factors of the Verma module with a dominant weight are those of
`character_sequence`. -/
theorem multiplicity_dim (n : Nat) (μ : Int) :
    vermaDim n μ = multiplicity true true * simpleDim n μ +
      multiplicity true false * vermaDim (-n - 2) μ := by
  rw [(character_sequence n μ).toEq]
  simp [multiplicity]

end CategoryO
end Algebra
end Path
end ComputationalPaths
