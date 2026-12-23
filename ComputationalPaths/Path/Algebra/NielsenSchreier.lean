/-
# Path witnesses for the free group on one generator

This module records `Path` witnesses for computations in F₁ from `BouquetN` and
`FreeGroupProperties`.  The Nielsen-Schreier theorem for F₁, that every subgroup is generated
by one power of the generator and has the expected index, is
`freeGroupOne_subgroup` in `FreeGroupProperties`.  `freeGroupOne_coset_iff` describes the cosets
of the subgroup of the k-th powers directly.

## Key Results
- `freeGroupOne_coset_iff`: two elements are in the same left coset of the subgroup generated
  by `g ^ k` if and only if their exponents are equal modulo k.
- `freeGroupOne_index_path`: one direction of this, as a `Path`.
- `freeGroup_rank_formula_one_path`: the arithmetic `1 = 1 + k * (1 - 1)` only.
- `intToFreeGroupOne_eq_genPow_path`: Path witness for the generator power form.
- `freeGroupOneToInt_mul_path`: Path witness for multiplication in F1.
- `freeGroupOneToInt_pow_path`: Path witness for powers in F1.
- `freeGroupOneToInt_intToFreeGroupOne_path`: Path witness of the Int round-trip.
- `intToFreeGroupOne_freeGroupOneToInt_path`: Path witness of the F1 round-trip.

## References
- Nielsen-Schreier theorem (base case)
- de Queiroz et al., SAJL 2016
-/

import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Algebra.FreeGroupProperties

namespace ComputationalPaths
namespace Path
namespace Algebra

open CompPath

noncomputable section

/-! ## Path witnesses -/

/-- The arithmetic of the rank formula `1 + k * (n - 1)` for `n = 1`.  No subgroup or index
occurs in it. -/
noncomputable def freeGroup_rank_formula_one_path (k : Nat) :
    Path (freeGroupRank 1) (1 + k * (1 - 1)) :=
  freeGroup_rank_formula_one k

/-- Two elements of F₁ are in the same left coset of the subgroup of powers of `g ^ k` if and
only if their exponents have the same remainder modulo `k`.  Every integer is an exponent
(`freeGroupOneToInt_genPow`), so for `k > 0` there are `k` cosets. -/
theorem freeGroupOne_coset_iff (k : Nat) (x y : BouquetFreeGroup 1) :
    (∃ m : Int, BouquetFreeGroup.mul (BouquetFreeGroup.inv x) y =
      BouquetFreeGroup.genPow Fin'B.fzero (m * k)) ↔
      freeGroupOneToInt x % k = freeGroupOneToInt y % k := by
  constructor
  · rintro ⟨m, hm⟩
    have e := _root_.congrArg freeGroupOneToInt hm
    rw [freeGroupOneToInt_mul, freeGroupOneToInt_inv, freeGroupOneToInt_genPow] at e
    rw [show freeGroupOneToInt y = freeGroupOneToInt x + m * k by omega,
      Int.add_mul_emod_self_right]
  · intro h
    obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h.symm)
    refine ⟨m, freeGroupOneToInt_injective ?_⟩
    rw [freeGroupOneToInt_mul, freeGroupOneToInt_inv, freeGroupOneToInt_genPow,
      Int.mul_comm m, ← hm]
    omega

/-- The exponents of two elements of the same left coset of the subgroup of powers of `g ^ k`
have the same remainder modulo `k`.  For the converse see `freeGroupOne_coset_iff`. -/
noncomputable def freeGroupOne_index_path (k : Nat) (x y : BouquetFreeGroup 1)
    (h : ∃ m : Int, BouquetFreeGroup.mul (BouquetFreeGroup.inv x) y =
      BouquetFreeGroup.genPow Fin'B.fzero (m * k)) :
    Path (freeGroupOneToInt x % k) (freeGroupOneToInt y % k) :=
  Path.stepChain ((freeGroupOne_coset_iff k x y).1 h)

/-- Path witness for the generator power form in F1. -/
noncomputable def intToFreeGroupOne_eq_genPow_path (k : Int) :
    Path (intToFreeGroupOne k) (BouquetFreeGroup.genPow Fin'B.fzero k) :=
  intToFreeGroupOne_eq_genPow k

/-- Path witness for multiplication in F1 under the Int encoding. -/
noncomputable def freeGroupOneToInt_mul_path (x y : BouquetFreeGroup 1) :
    Path (freeGroupOneToInt (BouquetFreeGroup.mul x y))
      (freeGroupOneToInt x + freeGroupOneToInt y) :=
  Path.stepChain (freeGroupOneToInt_mul x y)

/-- Path witness for powers in F1 under the Int encoding. -/
noncomputable def freeGroupOneToInt_pow_path (x : BouquetFreeGroup 1) (k : Nat) :
    Path (freeGroupOneToInt (BouquetFreeGroup.pow (n := 1) x k))
      ((Int.ofNat k) * freeGroupOneToInt x) :=
  Path.stepChain (freeGroupOneToInt_pow x k)

/-- Path witness of the Int -> F1 -> Int round-trip. -/
noncomputable def freeGroupOneToInt_intToFreeGroupOne_path (k : Int) :
    Path (freeGroupOneToInt (intToFreeGroupOne k)) k :=
  Path.stepChain (freeGroupOneToInt_intToFreeGroupOne k)

/-- Path witness of the F1 -> Int -> F1 round-trip. -/
noncomputable def intToFreeGroupOne_freeGroupOneToInt_path (x : BouquetFreeGroup 1) :
    Path (intToFreeGroupOne (freeGroupOneToInt x)) x := by
  refine Path.stepChain ?_
  refine Quot.inductionOn x ?_
  intro w
  simp [freeGroupOneToInt]
  exact (bouquetWord_one_equiv_single w).symm


theorem freeGroup_rank_formula_one_path_toEq (k : Nat) :
    (freeGroup_rank_formula_one_path k).toEq = (freeGroup_rank_formula_one k).toEq := by
  simp


theorem intToFreeGroupOne_eq_genPow_path_toEq (k : Int) :
    (intToFreeGroupOne_eq_genPow_path k).toEq = (intToFreeGroupOne_eq_genPow k).toEq := by
  simp

theorem freeGroupOneToInt_mul_path_toEq (x y : BouquetFreeGroup 1) :
    (freeGroupOneToInt_mul_path x y).toEq = freeGroupOneToInt_mul x y := by
  simp

theorem freeGroupOneToInt_pow_path_toEq (x : BouquetFreeGroup 1) (k : Nat) :
    (freeGroupOneToInt_pow_path x k).toEq = freeGroupOneToInt_pow x k := by
  simp

theorem freeGroupOneToInt_intToFreeGroupOne_path_toEq (k : Int) :
    (freeGroupOneToInt_intToFreeGroupOne_path k).toEq = freeGroupOneToInt_intToFreeGroupOne k := by
  simp

theorem intToFreeGroupOne_freeGroupOneToInt_path_refl_right (x : BouquetFreeGroup 1) :
    Path.trans (intToFreeGroupOne_freeGroupOneToInt_path x) (Path.refl x) =
      intToFreeGroupOne_freeGroupOneToInt_path x :=
  Path.trans_refl_right _

theorem freeGroupOneToInt_intToFreeGroupOne_path_refl_right (k : Int) :
    Path.trans (freeGroupOneToInt_intToFreeGroupOne_path k) (Path.refl k) =
      freeGroupOneToInt_intToFreeGroupOne_path k :=
  Path.trans_refl_right _



theorem freeGroupOneToInt_mul_path_functorial_id (x y : BouquetFreeGroup 1) :
    Path.congrArg (fun z : Int => z) (freeGroupOneToInt_mul_path x y) =
      freeGroupOneToInt_mul_path x y := by
  simp [Path.congrArg]


theorem freeGroupOneToInt_mul_path_assoc_refl (x y : BouquetFreeGroup 1) :
    Path.trans
      (Path.trans (freeGroupOneToInt_mul_path x y)
        (Path.refl (freeGroupOneToInt x + freeGroupOneToInt y)))
      (Path.refl (freeGroupOneToInt x + freeGroupOneToInt y)) =
      Path.trans
        (freeGroupOneToInt_mul_path x y)
        (Path.trans
          (Path.refl (freeGroupOneToInt x + freeGroupOneToInt y))
          (Path.refl (freeGroupOneToInt x + freeGroupOneToInt y))) :=
  Path.trans_assoc _ _ _

end

/-! ## Summary -/

/-
We provide `Path` witnesses for F₁: exponents modulo k along a coset, generator power
normalization, multiplicativity, power law, and the two round-trip equalities between F1 and
Int.
-/

end Algebra
end Path
end ComputationalPaths
