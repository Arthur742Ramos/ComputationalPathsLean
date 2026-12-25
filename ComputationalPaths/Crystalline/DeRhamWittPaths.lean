/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.PUnit
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# De Rham-Witt complexes

The relations between the restriction `R`, the Frobenius `F`, the Verschiebung `V` and
the differential `d` of a de Rham-Witt complex in the degrees 0 and 1, as
computational paths. The restriction is given in the degree 0 only. The
example is the target of the ghost map for polynomials: sequences of polynomials,
in which the ghost components of a truncated Witt vector are.

## Key Results

- `DeRhamWittPathData`: the levels, the operators and their relations
- `differential_one`, `differential_frobenius`: consequences, such as `d F = p F d`
- `ghostData`: the ghost sequences satisfy all relations
- `frobenius_verschiebung_not_id`: `F V` is multiplication by `p`, not the identity
- `frobenius_not_restriction`: `F` in place of `R` doesn't satisfy `R [a] = [a]`
- `naive_differential`: the componentwise derivative doesn't satisfy `F d V = d`

## References

- Illusie, "Complexe de de Rham-Witt et cohomologie cristalline"
- Hesselholt and Madsen, "On the de Rham-Witt complex in mixed characteristic"
-/

namespace ComputationalPaths
namespace Crystalline
namespace DeRhamWittPaths

open Path

universe u

/-- The degrees 0 and 1 of a de Rham-Witt complex over a ring. The level `n` consists of the
Witt vectors of length `n`. -/
structure DeRhamWittPathData (Ring : Type u) [CommRing Ring] where
  /-- The prime. -/
  prime : Nat
  /-- It is a prime. -/
  isPrime : prime.Prime
  /-- The Witt vectors of length `n`. -/
  level : Nat → Type u
  /-- The forms of degree 1. -/
  form : Nat → Type u
  /-- The Witt vectors are a ring. -/
  [levelRing : ∀ n, CommRing (level n)]
  /-- The forms are a group. -/
  [formGroup : ∀ n, AddCommGroup (form n)]
  /-- The forms are a module over the Witt vectors. -/
  [formModule : ∀ n, Module (level n) (form n)]
  /-- The Frobenius homomorphism. -/
  frobenius : (n : Nat) → level (n + 1) →+* level n
  /-- The Verschiebung. -/
  verschiebung : (n : Nat) → level n →+ level (n + 1)
  /-- The restriction. -/
  projection : (n : Nat) → level (n + 1) →+* level n
  /-- The Frobenius on forms. -/
  formFrobenius : (n : Nat) → form (n + 1) →+ form n
  /-- The differential. -/
  differential : (n : Nat) → level n →+ form n
  /-- The Teichmüller representatives. -/
  teichmuller : (n : Nat) → Ring →* level n
  /-- `R [a] = [a]`. -/
  projectionTeichmullerPath :
    ∀ (n : Nat) (a : Ring), Path (projection n (teichmuller (n + 1) a)) (teichmuller n a)
  /-- `R F = F R`. -/
  projectionFrobeniusPath :
    ∀ (n : Nat) (x : level (n + 2)),
      Path (projection n (frobenius (n + 1) x)) (frobenius n (projection (n + 1) x))
  /-- `R V = V R`. -/
  projectionVerschiebungPath :
    ∀ (n : Nat) (x : level (n + 1)),
      Path (projection (n + 1) (verschiebung (n + 1) x)) (verschiebung n (projection n x))
  /-- `F V = p`. -/
  frobeniusVerschiebungPath :
    ∀ (n : Nat) (x : level n), Path (frobenius n (verschiebung n x)) (prime * x)
  /-- `V (x F y) = V x · y`. -/
  projectionFormulaPath :
    ∀ (n : Nat) (x : level n) (y : level (n + 1)),
      Path (verschiebung n (x * frobenius n y)) (verschiebung n x * y)
  /-- The Frobenius on forms is semilinear. -/
  formFrobeniusPath :
    ∀ (n : Nat) (x : level (n + 1)) (ω : form (n + 1)),
      Path (formFrobenius n (x • ω)) (frobenius n x • formFrobenius n ω)
  /-- The product rule. -/
  leibnizPath :
    ∀ (n : Nat) (x y : level n),
      Path (differential n (x * y)) (x • differential n y + y • differential n x)
  /-- `F d V = d`. -/
  frobeniusDifferentialPath :
    ∀ (n : Nat) (x : level n),
      Path (formFrobenius n (differential (n + 1) (verschiebung n x))) (differential n x)
  /-- `F [a] = [aᵖ]`. -/
  frobeniusTeichmullerPath :
    ∀ (n : Nat) (a : Ring), Path (frobenius n (teichmuller (n + 1) a)) (teichmuller n (a ^ prime))
  /-- `F d[a] = [a]ᵖ⁻¹ d[a]`. -/
  differentialTeichmullerPath :
    ∀ (n : Nat) (a : Ring),
      Path (formFrobenius n (differential (n + 1) (teichmuller (n + 1) a)))
        (teichmuller n (a ^ (prime - 1)) • differential n (teichmuller n a))

namespace DeRhamWittPathData

attribute [instance] DeRhamWittPathData.levelRing DeRhamWittPathData.formGroup
  DeRhamWittPathData.formModule

variable {Ring : Type u} [CommRing Ring] (W : DeRhamWittPathData Ring)

/-- The differential of 1 is 0. -/
noncomputable def differential_one (n : Nat) : Path (W.differential n 1) 0 :=
  Path.stepChain (by
    have h := (W.leibnizPath n 1 1).toEq
    rw [one_mul, one_smul] at h
    exact left_eq_add.1 h)

/-- The differential of a natural number is 0. -/
theorem differential_natCast (n k : Nat) : W.differential n (k : W.level n) = 0 := by
  rw [← nsmul_one, map_nsmul, (W.differential_one n).toEq, smul_zero]

/-- `V 1 · y = V (F y)`. -/
noncomputable def verschiebung_one_mul (n : Nat) (y : W.level (n + 1)) :
    Path (W.verschiebung n 1 * y) (W.verschiebung n (W.frobenius n y)) :=
  Path.trans (Path.symm (W.projectionFormulaPath n 1 y))
    (Path.stepChain (by rw [one_mul]))

/-- `d F = p F d`: this follows from `F d V = d`, the product rule and `F V = p`. -/
noncomputable def differential_frobenius (n : Nat) (y : W.level (n + 1)) :
    Path (W.differential n (W.frobenius n y))
      ((W.prime : W.level n) • W.formFrobenius n (W.differential (n + 1) y)) :=
  Path.stepChain (by
    rw [← (W.frobeniusDifferentialPath n (W.frobenius n y)).toEq,
      ← (W.verschiebung_one_mul n y).toEq, (W.leibnizPath _ _ _).toEq, map_add,
      (W.formFrobeniusPath _ _ _).toEq, (W.formFrobeniusPath _ _ _).toEq,
      (W.frobeniusVerschiebungPath _ _).toEq, (W.frobeniusDifferentialPath n 1).toEq,
      (W.differential_one n).toEq, smul_zero, add_zero, mul_one])

end DeRhamWittPathData

/-- Trivial de Rham-Witt path package on `PUnit`. -/
noncomputable def trivialDeRhamWittPathData (Ring : Type u) [CommRing Ring] :
    DeRhamWittPathData Ring where
  prime := 2
  isPrime := by norm_num
  level := fun _ => PUnit
  form := fun _ => PUnit
  frobenius := fun _ => RingHom.id _
  verschiebung := fun _ => 0
  projection := fun _ => RingHom.id _
  formFrobenius := fun _ => 0
  differential := fun _ => 0
  teichmuller := fun _ => 1
  projectionTeichmullerPath := fun _ _ => Path.refl PUnit.unit
  projectionFrobeniusPath := fun _ _ => Path.refl PUnit.unit
  projectionVerschiebungPath := fun _ _ => Path.refl PUnit.unit
  frobeniusVerschiebungPath := fun _ _ => Path.refl PUnit.unit
  projectionFormulaPath := fun _ _ _ => Path.refl PUnit.unit
  formFrobeniusPath := fun _ _ _ => Path.refl PUnit.unit
  leibnizPath := fun _ _ _ => Path.refl PUnit.unit
  frobeniusDifferentialPath := fun _ _ => Path.refl PUnit.unit
  frobeniusTeichmullerPath := fun _ _ => Path.refl PUnit.unit
  differentialTeichmullerPath := fun _ _ => Path.refl PUnit.unit

/-! ## Ghost sequences -/

section Ghost

open Polynomial

/-- The sequences of `n` rational polynomials. -/
abbrev Ghost (n : Nat) : Type := Fin n → ℚ[X]

/-- The Frobenius drops the first component. -/
def ghostF (n : Nat) : Ghost (n + 1) →+* Ghost n where
  toFun := fun w i => w i.succ
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- The Verschiebung multiplies by `p` and puts 0 in front. -/
noncomputable def ghostV (p n : Nat) : Ghost n →+ Ghost (n + 1) where
  toFun := fun w => Fin.cons 0 (fun i => (p : ℚ[X]) * w i)
  map_zero' := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    show (p : ℚ[X]) * 0 = 0
    ring
  map_add' := fun v w => by
    funext i
    refine Fin.cases (zero_add _).symm (fun j => ?_) i
    show (p : ℚ[X]) * (v j + w j) = p * v j + p * w j
    ring

/-- The restriction drops the last component. -/
def ghostR (n : Nat) : Ghost (n + 1) →+* Ghost n where
  toFun := fun w i => w i.castSucc
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- The differential: the derivative of the component `i`, divided by `pⁱ`. -/
noncomputable def ghostD (p n : Nat) : Ghost n →+ Ghost n where
  toFun := fun w i => C ((p : ℚ) ^ (i : Nat))⁻¹ * derivative (w i)
  map_zero' := by
    funext i
    show _ * derivative (0 : ℚ[X]) = 0
    rw [derivative_zero, mul_zero]
  map_add' := fun v w => by
    funext i
    show C ((p : ℚ) ^ (i : Nat))⁻¹ * derivative (v i + w i) =
      C ((p : ℚ) ^ (i : Nat))⁻¹ * derivative (v i) + C ((p : ℚ) ^ (i : Nat))⁻¹ * derivative (w i)
    rw [derivative_add, mul_add]

/-- The ghost components of the Teichmüller representative of `a` are `a`, `aᵖ`, `aᵖᵖ` and so
on. -/
noncomputable def ghostTeichmuller (p n : Nat) : ℚ[X] →* Ghost n where
  toFun := fun a i => a ^ p ^ (i : Nat)
  map_one' := funext fun _ => one_pow _
  map_mul' := fun _ _ => funext fun _ => mul_pow _ _ _

/-- `d V` in the component `i + 1` is `d` in the component `i`. -/
theorem ghostD_ghostV {p : Nat} (hp : p.Prime) (n : Nat) (w : Ghost n) (i : Fin n) :
    ghostD p (n + 1) (ghostV p n w) i.succ = ghostD p n w i := by
  have h0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  show C ((p : ℚ) ^ ((i : Nat) + 1))⁻¹ * derivative ((p : ℚ[X]) * w i) =
    C ((p : ℚ) ^ (i : Nat))⁻¹ * derivative (w i)
  rw [derivative_natCast_mul, ← mul_assoc, ← C_eq_natCast, ← C_mul]
  congr 2
  rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ h0, mul_one]

/-- The differential of a Teichmüller representative has the components `aᵖ^ⁱ⁻¹ a'`, without a
denominator. -/
theorem ghostD_teichmuller {p : Nat} (hp : p.Prime) (n : Nat) (a : ℚ[X]) (i : Fin n) :
    ghostD p n (ghostTeichmuller p n a) i = a ^ (p ^ (i : Nat) - 1) * derivative a := by
  have h0 : (p : ℚ) ^ (i : Nat) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  show C ((p : ℚ) ^ (i : Nat))⁻¹ * derivative (a ^ p ^ (i : Nat)) = _
  rw [derivative_pow, ← mul_assoc, ← mul_assoc, ← C_mul, Nat.cast_pow, inv_mul_cancel₀ h0,
    C_1, one_mul]

/-- The ghost sequences satisfy all relations of a de Rham-Witt complex. -/
noncomputable def ghostData (p : Nat) (hp : p.Prime) : DeRhamWittPathData ℚ[X] where
  prime := p
  isPrime := hp
  level := Ghost
  form := Ghost
  frobenius := ghostF
  verschiebung := ghostV p
  projection := ghostR
  formFrobenius := fun n => (ghostF n).toAddMonoidHom
  differential := ghostD p
  teichmuller := ghostTeichmuller p
  projectionTeichmullerPath := fun _ _ => Path.stepChain rfl
  projectionFrobeniusPath := fun _ _ => Path.stepChain rfl
  projectionVerschiebungPath := fun n x => Path.stepChain (by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    rfl)
  frobeniusVerschiebungPath := fun _ _ => Path.stepChain rfl
  projectionFormulaPath := fun n x y => Path.stepChain (by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · show (0 : ℚ[X]) = 0 * y 0
      ring
    · show (p : ℚ[X]) * (x j * y j.succ) = p * x j * y j.succ
      ring)
  formFrobeniusPath := fun _ _ _ => Path.stepChain rfl
  leibnizPath := fun n x y => Path.stepChain (by
    funext i
    show C ((p : ℚ) ^ (i : Nat))⁻¹ * derivative (x i * y i) =
      x i * (C ((p : ℚ) ^ (i : Nat))⁻¹ * derivative (y i)) +
        y i * (C ((p : ℚ) ^ (i : Nat))⁻¹ * derivative (x i))
    rw [derivative_mul]
    ring)
  frobeniusDifferentialPath := fun n x => Path.stepChain (funext (ghostD_ghostV hp n x))
  frobeniusTeichmullerPath := fun n a => Path.stepChain (by
    funext i
    show a ^ p ^ ((i : Nat) + 1) = (a ^ p) ^ p ^ (i : Nat)
    rw [← pow_mul, pow_succ'])
  differentialTeichmullerPath := fun n a => Path.stepChain (by
    funext i
    refine (ghostD_teichmuller hp (n + 1) a i.succ).trans ?_
    show a ^ (p ^ ((i : Nat) + 1) - 1) * derivative a =
      (a ^ (p - 1)) ^ p ^ (i : Nat) * ghostD p n (ghostTeichmuller p n a) i
    rw [ghostD_teichmuller hp, ← mul_assoc, ← pow_mul, ← pow_add]
    congr 2
    have h1 : 1 ≤ p := hp.one_le
    have h2 : 1 ≤ p ^ (i : Nat) := Nat.one_le_pow _ _ hp.pos
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [pow_succ', Nat.add_sub_cancel_left, Nat.add_mul, Nat.one_mul]
    omega)

/-- `F V` is multiplication by `p` and not the identity. -/
theorem frobenius_verschiebung_not_id {p : Nat} (hp : p.Prime) :
    ghostF 1 (ghostV p 1 1) ≠ 1 := by
  intro h
  have h1 : (p : ℚ[X]) * 1 = 1 := congrFun h 0
  rw [mul_one] at h1
  have h2 : p = 1 := by exact_mod_cast h1
  exact hp.one_lt.ne' h2

/-- The Frobenius can't replace the restriction: it sends the Teichmüller representative of `X` to
that of `Xᵖ`, and this isn't the one of `X`. -/
theorem frobenius_not_restriction {p : Nat} (hp : p.Prime) :
    ghostF 1 (ghostTeichmuller p 2 X) ≠ ghostTeichmuller p 1 X := by
  intro h
  have h1 : (X : ℚ[X]) ^ p ^ (0 + 1) = X ^ p ^ 0 := congrFun h 0
  have h2 := _root_.congrArg (fun f : ℚ[X] => eval 2 f) h1
  simp only [eval_pow, eval_X, Nat.zero_add, pow_one, pow_zero] at h2
  have h3 : 2 ^ p = 2 := by exact_mod_cast h2
  have h4 : p < 2 ^ p := Nat.lt_two_pow_self
  have h5 := hp.two_le
  omega

/-- The componentwise derivative, without the denominators, doesn't satisfy `F d V = d`. -/
theorem naive_differential {p : Nat} (hp : p.Prime) :
    ¬ ∀ w : Ghost 1, (fun i : Fin 1 => derivative (ghostV p 1 w i.succ)) =
      fun i => derivative (w i) := by
  intro h
  have h1 : derivative ((p : ℚ[X]) * X) = derivative (X : ℚ[X]) := congrFun (h (fun _ => X)) 0
  rw [derivative_natCast_mul, derivative_X, mul_one] at h1
  have h2 : p = 1 := by exact_mod_cast h1
  exact hp.one_lt.ne' h2

end Ghost

end DeRhamWittPaths
end Crystalline
end ComputationalPaths
