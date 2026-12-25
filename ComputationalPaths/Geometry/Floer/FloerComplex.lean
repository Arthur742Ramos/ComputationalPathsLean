/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Geometry.Floer.FloerHomologyPaths
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Abel

/-!
# Floer complexes

This module records an abelian group with a differential, a continuation map and an action
level, which is the algebra of a Floer complex. The laws are given by `Path`s, normalized by
`Path.Step`, and compared by `RwEq`. That the groups come from a Hamiltonian system isn't part
of the data.

The differential and the continuation map are homomorphisms, and they don't raise the action.
So the chains of action at most `n` form a subcomplex (`sublevel`).

The example is the complex of a function on the circle with `n + 1` maxima and as many
minima, with coefficients modulo 2. From each maximum one flow line goes to each of the two
neighbouring minima. Its homology is that of the circle for every `n`.

## Key Results

- `continuation_zero`: a continuation map preserves zero
- `sublevel_differential`, `sublevel_continuation`: the filtration by the action
- `boundary_eq_zero_iff`: the cycles are the multiples of the sum of all maxima
- `mem_range_boundary_iff`: the boundaries are the chains with an even number of minima
- `circleComplex`: the complex as an instance of `FloerComplexPathData`
- `circleHomologyEquiv`: the homology is the homology of the circle, `ℤ/2 × ℤ/2`, for every `n`
- `homology_ne_zero`: the homology isn't zero in either degree
- `swap_not_complex`: a map whose square isn't zero is no differential
- `raising_not_filtered`: a continuation map that raises the action is excluded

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

/-- A complex of Floer type: an abelian group of chains, a differential with square zero, a
continuation map and an action level. The action of a sum is at most the larger one, and neither
the differential nor the continuation map raises it. An inequality `m ≤ n` is written as the path
from `max m n` to `n`. The grading is added in `GradedPaths`. -/
structure FloerComplexPathData (Gen : Type u) [AddCommGroup Gen] where
  differential : Gen →+ Gen
  continuation : Gen →+ Gen
  actionLevel : Gen → Nat
  differentialSquarePath :
    ∀ x : Gen, Path (differential (differential x)) 0
  continuationChainPath :
    ∀ x : Gen, Path (continuation (differential x)) (differential (continuation x))
  actionZeroPath : Path (actionLevel 0) 0
  actionNegPath : ∀ x : Gen, Path (actionLevel (-x)) (actionLevel x)
  actionAddPath :
    ∀ x y : Gen, Path (max (actionLevel (x + y)) (max (actionLevel x) (actionLevel y)))
      (max (actionLevel x) (actionLevel y))
  actionDifferentialPath :
    ∀ x : Gen, Path (max (actionLevel (differential x)) (actionLevel x)) (actionLevel x)
  actionFiltrationPath :
    ∀ x : Gen, Path (max (actionLevel (continuation x)) (actionLevel x)) (actionLevel x)

namespace FloerComplexPathData

variable {Gen : Type u} [AddCommGroup Gen] (F : FloerComplexPathData Gen)

/-- The zero chain. -/
def zero (_F : FloerComplexPathData Gen) : Gen := 0

/-- The homology of the complex, in all degrees together. -/
abbrev homology : Type u := Homology F.differential

/-- The chains of action at most `n`. -/
def sublevel (n : Nat) : AddSubgroup Gen where
  carrier := {x | F.actionLevel x ≤ n}
  zero_mem' := (F.actionZeroPath.toEq.trans_le (Nat.zero_le n) : F.actionLevel 0 ≤ n)
  neg_mem' := fun {x} hx => ((F.actionNegPath x).toEq.trans_le hx : F.actionLevel (-x) ≤ n)
  add_mem' := fun {x y} hx hy =>
    (max_eq_right_iff.1 (F.actionAddPath x y).toEq).trans (max_le hx hy)

/-- The differential preserves the chains of action at most `n`. -/
theorem sublevel_differential {n : Nat} {x : Gen} (hx : x ∈ F.sublevel n) :
    F.differential x ∈ F.sublevel n :=
  (max_eq_right_iff.1 (F.actionDifferentialPath x).toEq).trans hx

/-- The continuation map preserves the chains of action at most `n`. -/
theorem sublevel_continuation {n : Nat} {x : Gen} (hx : x ∈ F.sublevel n) :
    F.continuation x ∈ F.sublevel n :=
  (max_eq_right_iff.1 (F.actionFiltrationPath x).toEq).trans hx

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

/-- The path `differentialSquarePath`, composed with the reflexive path, reduces to itself. -/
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

/-- The path `continuationChainPath`, composed with the reflexive path, reduces to itself. -/
noncomputable def continuationChain_rweq (x : Gen) :
    RwEq
      (Path.trans (F.continuationChainPath x) (Path.refl (F.differential (F.continuation x))))
      (F.continuationChainPath x) :=
  rweq_of_step (F.continuationChain_step x)

/-- Step witness: left-unit normalization for action filtration transport. -/
noncomputable def actionFiltration_step (x : Gen) :
    Path.Step
      (Path.trans (Path.refl (max (F.actionLevel (F.continuation x)) (F.actionLevel x)))
      (F.actionFiltrationPath x))
      (F.actionFiltrationPath x) :=
  Path.Step.trans_refl_left (F.actionFiltrationPath x)

/-- The reflexive path, composed with `actionFiltrationPath`, reduces to `actionFiltrationPath`. -/
noncomputable def actionFiltration_rweq (x : Gen) :
    RwEq
      (Path.trans (Path.refl (max (F.actionLevel (F.continuation x)) (F.actionLevel x)))
      (F.actionFiltrationPath x))
      (F.actionFiltrationPath x) :=
  rweq_of_step (F.actionFiltration_step x)

/-- Step witness: right-unit normalization for continued differential-square paths. -/
noncomputable def continuationOfSquare_step (x : Gen) :
    Path.Step
      (Path.trans (F.continuationOfSquarePath x) (Path.refl (F.continuation F.zero)))
      (F.continuationOfSquarePath x) :=
  Path.Step.trans_refl_right (F.continuationOfSquarePath x)

/-- The path `continuationOfSquarePath`, composed with the reflexive path, reduces to itself. -/
noncomputable def continuationOfSquare_rweq (x : Gen) :
    RwEq
      (Path.trans (F.continuationOfSquarePath x) (Path.refl (F.continuation F.zero)))
      (F.continuationOfSquarePath x) :=
  rweq_of_step (F.continuationOfSquare_step x)

/-- The inverse of `continuationChainPath`, composed with it, is trivial. -/
noncomputable def continuationChain_cancel_rweq (x : Gen) :
    RwEq
      (Path.trans (Path.symm (F.continuationChainPath x)) (F.continuationChainPath x))
      (Path.refl (F.differential (F.continuation x))) :=
  rweq_cmpA_inv_left (F.continuationChainPath x)

/-- A continuation map preserves zero. This follows from the laws of the complex alone, since zero
is a square of the differential. -/
noncomputable def continuation_zero : Path (F.continuation F.zero) F.zero :=
  Path.trans (Path.symm (F.continuationOfSquarePath F.zero))
    (Path.trans (F.continuationChainPath _)
      (Path.trans (Path.congrArg F.differential (F.continuationChainPath F.zero))
        (F.differentialSquarePath _)))

/-- If the continuation map is homotopic to the identity, the complex can play the role of the
complex of the manifold too, with the identity as PSS map. This is the situation for a small
Hamiltonian that doesn't depend on time. -/
noncomputable def toFloerHomologyPathData (h : Gen →+ Gen)
    (hh : ∀ x, Path (F.continuation x) (x + F.differential (h x) + h (F.differential x))) :
    FloerHomologyPathData Gen where
  Morse := Gen
  morseDifferential := F.differential
  differential := F.differential
  continuation := F.continuation
  pss := AddMonoidHom.id Gen
  pssHomotopy := h
  pssInverse := AddMonoidHom.id Gen
  pssLeftHomotopy := 0
  pssRightHomotopy := 0
  actionLevel := F.actionLevel
  morseSquarePath := F.differentialSquarePath
  differentialSquarePath := F.differentialSquarePath
  continuationChainPath := F.continuationChainPath
  pssChainPath := fun _ => Path.refl _
  continuationPSSPath := hh
  pssInverseChainPath := fun _ => Path.refl _
  pssLeftPath := fun x => Path.stepChain (by
    show x = x + F.differential 0 + 0
    rw [map_zero, add_zero, add_zero])
  pssRightPath := fun x => Path.stepChain (by
    show x = x + F.differential 0 + 0
    rw [map_zero, add_zero, add_zero])
  filtrationPath := F.actionFiltrationPath

/-- A continuation map that is homotopic to the identity is the identity on homology. -/
theorem continuationHomology_eq (h : Gen →+ Gen)
    (hh : ∀ x, Path (F.continuation x) (x + F.differential (h x) + h (F.differential x)))
    (c : F.homology) : (F.toFloerHomologyPathData h hh).continuationHomology c = c := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact (F.toFloerHomologyPathData h hh).continuation_pss_homology (homologyClass _ x hx)

end FloerComplexPathData

/-- The trivial model: the group is zero. -/
noncomputable def trivialFloerComplexPathData : FloerComplexPathData PUnit.{u + 1} where
  differential := 0
  continuation := 0
  actionLevel := fun _ => 0
  differentialSquarePath := fun _ => Path.refl _
  continuationChainPath := fun _ => Path.refl _
  actionZeroPath := Path.refl 0
  actionNegPath := fun _ => Path.refl 0
  actionAddPath := fun _ _ => Path.refl 0
  actionDifferentialPath := fun _ => Path.refl 0
  actionFiltrationPath := fun _ => Path.refl 0

/-- The exchange of two integers isn't the differential of a complex. -/
theorem swap_not_complex :
    ¬ ∃ F : FloerComplexPathData (Int × Int), ⇑F.differential = Prod.swap := by
  rintro ⟨F, h⟩
  have h1 := (F.differentialSquarePath (1, 0)).toEq
  rw [h] at h1
  exact absurd h1 (by decide)

/-- Doubling isn't a continuation map if the action of an integer is its absolute value, because it
raises the action of 1. -/
theorem raising_not_filtered :
    ¬ ∃ F : FloerComplexPathData Int, F.actionLevel = Int.natAbs ∧ ∀ x,
    F.continuation x = 2 * x := by
  rintro ⟨F, h1, h2⟩
  have h := (F.actionFiltrationPath 1).toEq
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

/-- The boundary as a homomorphism. -/
def boundaryHom (n : Nat) : (Fin (n + 1) → ZMod 2) →+ (Fin (n + 1) → ZMod 2) where
  toFun := boundary
  map_zero' := (boundary_eq_zero_iff _).2 fun _ => rfl
  map_add' := fun c d => funext fun i => add_add_add_comm (c i) (d i) (c (i + 1)) (d (i + 1))

/-- The differential on pairs of a chain of maxima and a chain of minima. -/
def circleDifferential (n : Nat) :
    (Fin (n + 1) → ZMod 2) × (Fin (n + 1) → ZMod 2) →+
      (Fin (n + 1) → ZMod 2) × (Fin (n + 1) → ZMod 2) :=
  (AddMonoidHom.inr _ _).comp ((boundaryHom n).comp (AddMonoidHom.fst _ _))

/-- The complex of the circle: pairs of a chain of maxima and a chain of minima. The continuation
map is the identity, and the action of a chain is 1 if it contains a maximum. -/
noncomputable def circleComplex (n : Nat) :
    FloerComplexPathData ((Fin (n + 1) → ZMod 2) × (Fin (n + 1) → ZMod 2)) where
  differential := circleDifferential n
  continuation := AddMonoidHom.id _
  actionLevel := fun x => if x.1 = 0 then 0 else 1
  differentialSquarePath := fun _ => Path.stepChain (Prod.ext rfl
    ((boundary_eq_zero_iff _).2 fun _ => rfl))
  continuationChainPath := fun _ => Path.refl _
  actionZeroPath := Path.stepChain (if_pos rfl)
  actionNegPath := fun x => Path.stepChain (by
    show (if -x.1 = 0 then 0 else 1) = _
    simp only [neg_eq_zero])
  actionAddPath := fun x y => Path.stepChain (max_eq_right (by
    show (if x.1 + y.1 = 0 then 0 else 1) ≤ _
    by_cases hx : x.1 = 0
    · rw [if_pos hx, hx, zero_add, Nat.zero_max]
    · rw [if_neg hx]
      exact le_trans (by split <;> decide) (le_max_left _ _)))
  actionDifferentialPath := fun x => Path.stepChain (max_eq_right (by
    show (if (0 : Fin (n + 1) → ZMod 2) = 0 then 0 else 1) ≤ _
    rw [if_pos rfl]
    exact Nat.zero_le _))
  actionFiltrationPath := fun _ => Path.stepChain (max_self _)

/-- The coefficient of the first maximum and the sum of the coefficients of the minima. -/
def circleInvariant (n : Nat) :
    (circleComplex n).differential.ker →+ ZMod 2 × ZMod 2 where
  toFun := fun x => (x.1.1 0, ∑ i, x.1.2 i)
  map_zero' := Prod.ext rfl Finset.sum_const_zero
  map_add' := fun _ _ => Prod.ext rfl Finset.sum_add_distrib

theorem circleInvariant_surjective (n : Nat) : Function.Surjective (circleInvariant n) := by
  rintro ⟨a, b⟩
  refine ⟨⟨(fun _ => a, Pi.single 0 b), Prod.ext rfl ((boundary_eq_zero_iff _).2 fun _ => rfl)⟩,
    Prod.ext rfl ?_⟩
  show ∑ i, (Pi.single 0 b : Fin (n + 1) → ZMod 2) i = b
  rw [Finset.sum_pi_single', if_pos (Finset.mem_univ _)]

/-- The boundaries are the cycles on which both numbers vanish. -/
theorem circleInvariant_ker (n : Nat) : (circleInvariant n).ker =
    (circleComplex n).differential.range.addSubgroupOf (circleComplex n).differential.ker := by
  ext ⟨⟨a, b⟩, h⟩
  have h1 : ∀ i, a i = a 0 := (boundary_eq_zero_iff a).1 (_root_.congrArg Prod.snd h)
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
  constructor
  · intro h2
    obtain ⟨c, hc⟩ := (mem_range_boundary_iff b).2 (_root_.congrArg Prod.snd h2)
    have h3 : a 0 = 0 := _root_.congrArg Prod.fst h2
    exact ⟨(c, 0), Prod.ext (funext fun i => ((h1 i).trans h3).symm) hc⟩
  · rintro ⟨x, hx⟩
    have h2 : 0 = a := _root_.congrArg Prod.fst hx
    have h3 : boundary x.1 = b := _root_.congrArg Prod.snd hx
    exact Prod.ext (congrFun h2 0).symm ((mem_range_boundary_iff b).1 ⟨x.1, h3⟩)

/-- The homology of the complex is `ℤ/2` in each of the two degrees, whatever the number of
critical points: this is the homology of the circle modulo 2. -/
noncomputable def circleHomologyEquiv (n : Nat) :
    (circleComplex n).homology ≃+ ZMod 2 × ZMod 2 :=
  (QuotientAddGroup.quotientAddEquivOfEq (circleInvariant_ker n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (circleInvariant_surjective n))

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
