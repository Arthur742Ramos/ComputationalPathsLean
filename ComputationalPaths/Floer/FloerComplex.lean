import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Floer.FloerHomologyPaths
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel

/-!
# Floer theory paths: Floer complexes

This module packages a minimal chain-level Floer complex interface with explicit
computational paths. Differential-square, continuation compatibility, and action
filtration transport are represented with `Path`, normalized by `Path.Step`,
and compared by `RwEq`.

The example is the complex of a function on the circle with `n + 1` maxima and as many
minima, with coefficients modulo 2. From each maximum one flow line goes to each of the two
neighbouring minima. Its homology is that of the circle for every `n`.

## Key Results

- `continuation_zero`: a continuation map preserves zero
- `boundary_eq_zero_iff`: the cycles are the multiples of the sum of all maxima
- `mem_range_boundary_iff`: the boundaries are the chains with an even number of minima
- `circleComplex`: the complex as an instance of `FloerComplexPathData`
- `homology_ne_zero`: the homology isn't zero in either degree
- `swap_not_complex`: a map whose square isn't zero is no differential

## References

- Audin and Damian, "Morse Theory and Floer Homology"
-/

namespace ComputationalPaths
namespace Floer
namespace FloerComplex

open Path
open FloerHomologyPaths

universe u

/-- Domain-specific rewrite tags for Floer-complex coherence moves. -/
inductive FloerComplexStep : Type
  | differentialSquare
  | continuationChain
  | actionFiltration
  | continuationOfSquare
  | cancellation

/-- Minimal computational-path data for Floer chain complexes. -/
structure FloerComplexPathData (Gen : Type u) where
  zero : Gen
  differential : Gen → Gen
  continuation : Gen → Gen
  actionLevel : Gen → Nat
  differentialSquarePath :
    ∀ x : Gen, Path (differential (differential x)) zero
  continuationChainPath :
    ∀ x : Gen, Path (continuation (differential x)) (differential (continuation x))
  actionFiltrationPath :
    ∀ x : Gen, Path (actionLevel (continuation x)) (actionLevel x)

namespace FloerComplexPathData

variable {Gen : Type u} (F : FloerComplexPathData Gen)

/-- Transport of differential-square along continuation. -/
noncomputable def continuationOfSquarePath (x : Gen) :
    Path (F.continuation (F.differential (F.differential x))) (F.continuation F.zero) :=
  Path.congrArg F.continuation (F.differentialSquarePath x)

/-- Step witness: right-unit normalization for differential-square coherence. -/
noncomputable def differentialSquare_step (x : Gen) :
    Path.Step
      (Path.trans (F.differentialSquarePath x) (Path.refl F.zero))
      (F.differentialSquarePath x) :=
  Path.Step.trans_refl_right (F.differentialSquarePath x)

noncomputable def differentialSquare_rweq (x : Gen) :
    RwEq
      (Path.trans (F.differentialSquarePath x) (Path.refl F.zero))
      (F.differentialSquarePath x) :=
  rweq_of_step (F.differentialSquare_step x)

/-- Step witness: right-unit normalization for continuation-chain compatibility. -/
noncomputable def continuationChain_step (x : Gen) :
    Path.Step
      (Path.trans (F.continuationChainPath x) (Path.refl (F.differential (F.continuation x))))
      (F.continuationChainPath x) :=
  Path.Step.trans_refl_right (F.continuationChainPath x)

noncomputable def continuationChain_rweq (x : Gen) :
    RwEq
      (Path.trans (F.continuationChainPath x) (Path.refl (F.differential (F.continuation x))))
      (F.continuationChainPath x) :=
  rweq_of_step (F.continuationChain_step x)

/-- Step witness: left-unit normalization for action filtration transport. -/
noncomputable def actionFiltration_step (x : Gen) :
    Path.Step
      (Path.trans (Path.refl (F.actionLevel (F.continuation x))) (F.actionFiltrationPath x))
      (F.actionFiltrationPath x) :=
  Path.Step.trans_refl_left (F.actionFiltrationPath x)

noncomputable def actionFiltration_rweq (x : Gen) :
    RwEq
      (Path.trans (Path.refl (F.actionLevel (F.continuation x))) (F.actionFiltrationPath x))
      (F.actionFiltrationPath x) :=
  rweq_of_step (F.actionFiltration_step x)

/-- Step witness: right-unit normalization for continued differential-square paths. -/
noncomputable def continuationOfSquare_step (x : Gen) :
    Path.Step
      (Path.trans (F.continuationOfSquarePath x) (Path.refl (F.continuation F.zero)))
      (F.continuationOfSquarePath x) :=
  Path.Step.trans_refl_right (F.continuationOfSquarePath x)

noncomputable def continuationOfSquare_rweq (x : Gen) :
    RwEq
      (Path.trans (F.continuationOfSquarePath x) (Path.refl (F.continuation F.zero)))
      (F.continuationOfSquarePath x) :=
  rweq_of_step (F.continuationOfSquare_step x)

noncomputable def continuationChain_cancel_rweq (x : Gen) :
    RwEq
      (Path.trans (Path.symm (F.continuationChainPath x)) (F.continuationChainPath x))
      (Path.refl (F.differential (F.continuation x))) :=
  rweq_cmpA_inv_left (F.continuationChainPath x)

/-- A continuation map preserves zero, because zero is a square of the differential. -/
noncomputable def continuation_zero : Path (F.continuation F.zero) F.zero :=
  Path.trans (Path.symm (F.continuationOfSquarePath F.zero))
    (Path.trans (F.continuationChainPath _)
      (Path.trans (Path.congrArg F.differential (F.continuationChainPath F.zero))
        (F.differentialSquarePath _)))

/-- Bridge from chain-level data to the Floer-homology path package. -/
noncomputable def toFloerHomologyPathData : FloerHomologyPathData Gen where
  zero := F.zero
  differential := F.differential
  continuation := F.continuation
  pss := F.continuation
  actionLevel := F.actionLevel
  differentialSquarePath := F.differentialSquarePath
  continuationChainPath := F.continuationChainPath
  pssChainPath := F.continuationChainPath
  continuationPSSPath := fun x => Path.refl (F.continuation x)
  filtrationPath := F.actionFiltrationPath

end FloerComplexPathData

/-- Trivial model instantiating the Floer-complex computational-path interface. -/
noncomputable def trivialFloerComplexPathData : FloerComplexPathData PUnit where
  zero := PUnit.unit
  differential := fun _ => PUnit.unit
  continuation := fun _ => PUnit.unit
  actionLevel := fun _ => 0
  differentialSquarePath := fun _ => Path.refl PUnit.unit
  continuationChainPath := fun _ => Path.refl PUnit.unit
  actionFiltrationPath := fun _ => Path.refl 0

/-- The exchange of two integers isn't the differential of a complex with zero `(0, 0)`. -/
theorem swap_not_complex :
    ¬ ∃ F : FloerComplexPathData (Int × Int), F.zero = 0 ∧ F.differential = Prod.swap := by
  rintro ⟨F, h1, h2⟩
  have h := (F.differentialSquarePath (1, 0)).toEq
  rw [h1, h2] at h
  exact absurd h (by decide)

/-! ## The circle -/

section Circle

variable {n : Nat}

/-- The boundary of a chain of maxima: the coefficient of the minimum `i` is the sum of the
coefficients of its two neighbours `i` and `i + 1`. -/
def boundary (c : Fin (n + 1) → ZMod 2) (i : Fin (n + 1)) : ZMod 2 := c i + c (i + 1)

/-- The cycles are the chains with equal coefficients. -/
theorem boundary_eq_zero_iff (c : Fin (n + 1) → ZMod 2) :
    boundary c = 0 ↔ ∀ i, c i = c 0 := by
  constructor
  · intro h
    have h1 : ∀ i, c i = c (i + 1) := fun i => CharTwo.add_eq_zero.1 (congrFun h i)
    refine Fin.induction rfl (fun i ih => ?_)
    rw [← Fin.coeSucc_eq_succ, ← h1, ih]
  · intro h
    funext i
    show c i + c (i + 1) = 0
    rw [h i, h (i + 1), CharTwo.add_self_eq_zero]

/-- The boundaries are the chains of minima whose coefficients have the sum 0. -/
theorem mem_range_boundary_iff (b : Fin (n + 1) → ZMod 2) :
    (∃ c, boundary c = b) ↔ ∑ i, b i = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    show ∑ i, (c i + c (i + 1)) = 0
    have h : ∑ i, c (i + 1) = ∑ i, c i := Equiv.sum_comp (Equiv.addRight 1) c
    rw [Finset.sum_add_distrib, h, CharTwo.add_self_eq_zero]
  · intro h
    let c : Fin (n + 1) → ZMod 2 := fun i => ∑ j : Fin (n + 1), if j < i then b j else 0
    refine ⟨c, funext fun i => ?_⟩
    show c i + c (i + 1) = b i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h1 : c (Fin.last n + 1) = 0 := by
        rw [Fin.last_add_one]
        exact Finset.sum_eq_zero fun j _ => if_neg (Fin.not_lt_zero j)
      rw [h1, add_zero]
      have h2 : c (Fin.last n) + b (Fin.last n) = 0 := by
        rw [← h, Fin.sum_univ_castSucc]
        congr 1
        show (∑ j : Fin (n + 1), if j < Fin.last n then b j else 0) = _
        rw [Fin.sum_univ_castSucc, if_neg (lt_irrefl _), add_zero]
        exact Finset.sum_congr rfl fun j _ => if_pos (Fin.castSucc_lt_last j)
      exact CharTwo.add_eq_zero.1 h2
    · rw [Fin.coeSucc_eq_succ]
      have h1 : c j.succ = c j.castSucc + b j.castSucc := by
        have h2 : b j.castSucc = ∑ k : Fin (n + 1), if k = j.castSucc then b k else 0 := by
          rw [Finset.sum_ite_eq' Finset.univ j.castSucc b, if_pos (Finset.mem_univ _)]
        rw [h2]
        show (∑ k : Fin (n + 1), if k < j.succ then b k else 0) =
          (∑ k : Fin (n + 1), if k < j.castSucc then b k else 0) + _
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h3 : k < j.succ ↔ k < j.castSucc ∨ k = j.castSucc := by
          rw [Fin.lt_def, Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
          omega
        by_cases h4 : k < j.castSucc
        · rw [if_pos (h3.2 (Or.inl h4)), if_pos h4, if_neg h4.ne, add_zero]
        · by_cases h5 : k = j.castSucc
          · rw [if_pos (h3.2 (Or.inr h5)), if_neg h4, if_pos h5, zero_add]
          · rw [if_neg (fun h' => (h3.1 h').elim h4 h5), if_neg h4, if_neg h5, add_zero]
      rw [h1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- The complex of the circle: pairs of a chain of maxima and a chain of minima. The continuation
map is the identity, and the action of a chain is 1 if it contains a maximum. -/
noncomputable def circleComplex (n : Nat) :
    FloerComplexPathData ((Fin (n + 1) → ZMod 2) × (Fin (n + 1) → ZMod 2)) where
  zero := 0
  differential := fun x => (0, boundary x.1)
  continuation := fun x => x
  actionLevel := fun x => if x.1 = 0 then 0 else 1
  differentialSquarePath := fun _ => Path.stepChain (Prod.ext rfl
    ((boundary_eq_zero_iff _).2 fun _ => rfl))
  continuationChainPath := fun _ => Path.refl _
  actionFiltrationPath := fun _ => Path.refl _

/-- The sum of all maxima is a cycle that isn't zero, and a single minimum is a chain that isn't a
boundary. So the homology of the circle isn't zero in either degree. -/
theorem homology_ne_zero :
    boundary (fun _ : Fin (n + 1) => 1) = 0 ∧ (fun _ : Fin (n + 1) => (1 : ZMod 2)) ≠ 0 ∧
      ¬ ∃ c, boundary c = Pi.single (0 : Fin (n + 1)) 1 := by
  refine ⟨(boundary_eq_zero_iff _).2 fun _ => rfl, fun h => ?_, ?_⟩
  · have h1 : (1 : ZMod 2) = 0 := congrFun h 0
    exact absurd h1 (by decide)
  · rw [mem_range_boundary_iff, Finset.sum_pi_single', if_pos (Finset.mem_univ _)]
    decide

end Circle

end FloerComplex
end Floer
end ComputationalPaths
