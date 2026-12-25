/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Perm.Support
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Braid Groups

This module formalizes braid groups using computational paths: braid words with
the Artin relations as rewrite steps, pure braids, the Burau representation of
the group on three strands, and the Jones polynomial of its closures.

## Key Constructions

| Definition/Theorem              | Description                                     |
|---------------------------------|-------------------------------------------------|
| `BraidWord`, `BraidStep`        | Braid words and the Artin relations             |
| `BraidRep`                      | Elements of a group that satisfy the relations  |
| `BraidStep.evalPath`            | A step doesn't change the value of a word       |
| `permutationRep`                | The permutation of the strands                  |
| `full_twist_pure`               | A pure braid that is not trivial                |
| `burau`                         | The reduced Burau representation of `B₃`        |
| `jones`                         | The Jones polynomial, normalized by the exponent sum |
| `jones_conj`, `jones_step`      | Conjugation and the Artin relations don't change it |
| `jones_unknot`, `jones_trefoil` | Its values on the unknot and the trefoil        |

## References

- Birman, "Braids, Links, and Mapping Class Groups"
- Kassel & Turaev, "Braid Groups"
- Jones, "A polynomial invariant for knots via von Neumann algebras"
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace BraidGroups

universe u

/-! ## Braid words -/

/-- A braid word on `n + 1` strands: crossings of the strands `i` and `i + 1`, with `true` for
a positive crossing. -/
abbrev BraidWord (n : Nat) : Type := List (Fin n × Bool)

/-- The Artin relations as rewrite steps. -/
inductive BraidStep {n : Nat} : BraidWord n → BraidWord n → Type
  /-- A crossing cancels with its inverse. -/
  | cancel (v w : BraidWord n) (i : Fin n) (b : Bool) :
      BraidStep (v ++ (i, b) :: (i, !b) :: w) (v ++ w)
  /-- Crossings that are far apart commute. -/
  | far (v w : BraidWord n) (i j : Fin n) (h : i.val + 2 ≤ j.val) :
      BraidStep (v ++ (i, true) :: (j, true) :: w) (v ++ (j, true) :: (i, true) :: w)
  /-- The braid relation. -/
  | braid (v w : BraidWord n) (i j : Fin n) (h : j.val = i.val + 1) :
      BraidStep (v ++ (i, true) :: (j, true) :: (i, true) :: w)
        (v ++ (j, true) :: (i, true) :: (j, true) :: w)

/-- Elements of a group that satisfy the Artin relations. -/
structure BraidRep (n : Nat) (G : Type u) [Group G] where
  /-- The generators. -/
  sigma : Fin n → G
  /-- Generators that are far apart commute. -/
  far_comm : ∀ i j : Fin n, i.val + 2 ≤ j.val →
    Path (sigma i * sigma j) (sigma j * sigma i)
  /-- The braid relation. -/
  braid_rel : ∀ i j : Fin n, j.val = i.val + 1 →
    Path (sigma i * sigma j * sigma i) (sigma j * sigma i * sigma j)

namespace BraidRep

variable {n : Nat} {G : Type u} [Group G] (ρ : BraidRep n G)

/-- The value of a word. -/
def eval (w : BraidWord n) : G :=
  (w.map (fun x => if x.2 then ρ.sigma x.1 else (ρ.sigma x.1)⁻¹)).prod

/-- The value of a composition of words. -/
theorem eval_append (v w : BraidWord n) : ρ.eval (v ++ w) = ρ.eval v * ρ.eval w := by
  simp [eval]

/-- The value of a word with one more crossing. -/
theorem eval_cons (x : Fin n × Bool) (w : BraidWord n) :
    ρ.eval (x :: w) = (if x.2 then ρ.sigma x.1 else (ρ.sigma x.1)⁻¹) * ρ.eval w := by
  simp [eval]

end BraidRep

/-- A step doesn't change the value of a word. -/
noncomputable def BraidStep.evalPath {n : Nat} {G : Type u} [Group G] (ρ : BraidRep n G)
    {v w : BraidWord n} (s : BraidStep v w) : Path (ρ.eval v) (ρ.eval w) :=
  Path.stepChain (by
    cases s with
    | cancel v w i b =>
        rw [ρ.eval_append, ρ.eval_append, ρ.eval_cons, ρ.eval_cons]
        cases b <;> simp
    | far v w i j h =>
        simp only [ρ.eval_append, ρ.eval_cons, if_true]
        rw [← mul_assoc (ρ.sigma i), (ρ.far_comm i j h).toEq, mul_assoc]
    | braid v w i j h =>
        simp only [ρ.eval_append, ρ.eval_cons, if_true]
        have key : ∀ g : G, ρ.sigma i * (ρ.sigma j * (ρ.sigma i * g)) =
            ρ.sigma j * (ρ.sigma i * (ρ.sigma j * g)) := fun g => by
          rw [← mul_assoc, ← mul_assoc, (ρ.braid_rel i j h).toEq, mul_assoc, mul_assoc]
        rw [key])

/-! ## Pure braids -/

/-- The permutation of the strands. -/
noncomputable def permutationRep (n : Nat) : BraidRep n (Equiv.Perm (Fin (n + 1))) where
  sigma := fun i => Equiv.swap i.castSucc i.succ
  far_comm := fun i j h => Path.stepChain (by
    refine Equiv.Perm.Disjoint.commute ?_
    refine Equiv.Perm.disjoint_swap_swap ?_
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ, not_false_iff, List.nodup_nil, and_true]
    omega)
  braid_rel := fun i j h => Path.stepChain (by
    have e : j.castSucc = i.succ := Fin.ext (by simp [h])
    have h1 : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
    have h2 : i.castSucc ≠ j.succ := by simp [Fin.ext_iff]; omega
    have h3 : i.succ ≠ j.succ := by simp [Fin.ext_iff]; omega
    rw [e, Equiv.swap_mul_swap_mul_swap h1 h2, Equiv.swap_comm i.castSucc i.succ,
      Equiv.swap_comm i.succ j.succ, Equiv.swap_mul_swap_mul_swap h3.symm h2.symm,
      Equiv.swap_comm])

/-- A braid is pure if every strand ends where it starts. -/
def IsPure {n : Nat} (w : BraidWord n) : Prop :=
  (permutationRep n).eval w = 1

/-- The square of a generator is pure. -/
theorem square_pure {n : Nat} (i : Fin n) : IsPure [(i, true), (i, true)] := by
  simp [IsPure, BraidRep.eval, permutationRep]

/-- A generator isn't. -/
theorem generator_not_pure {n : Nat} (i : Fin n) : ¬ IsPure [(i, true)] := by
  intro h
  have h1 : Equiv.swap i.castSucc i.succ = 1 := by
    simpa [IsPure, BraidRep.eval, permutationRep] using h
  have h2 := DFunLike.congr_fun h1 i.castSucc
  rw [Equiv.swap_apply_left] at h2
  exact absurd (_root_.congrArg Fin.val h2) (by simp)

/-! ## Burau representation -/

open Matrix

/-- An invertible matrix of size two over a commutative ring. -/
abbrev GL2 (R : Type u) [CommRing R] : Type u := (Matrix (Fin 2) (Fin 2) R)ˣ

/-- The first generator of the reduced Burau representation. -/
def burau₁ {R : Type u} [CommRing R] (t : Rˣ) : GL2 R where
  val := !![-(t : R), 1; 0, 1]
  inv := !![-((t⁻¹ : Rˣ) : R), ((t⁻¹ : Rˣ) : R); 0, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- The second generator. -/
def burau₂ {R : Type u} [CommRing R] (t : Rˣ) : GL2 R where
  val := !![1, 0; (t : R), -(t : R)]
  inv := !![1, 0; 1, -((t⁻¹ : Rˣ) : R)]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

/-- The reduced Burau representation of the braid group on three strands, with the parameter
`t` in any commutative ring. -/
noncomputable def burau {R : Type u} [CommRing R] (t : Rˣ) : BraidRep 2 (GL2 R) where
  sigma := fun i => if i = 0 then burau₁ t else burau₂ t
  far_comm := fun i j h => absurd h (by omega)
  braid_rel := fun i j h => Path.stepChain (by
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi hj
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [burau₁, burau₂])

/-- The value of a word as a matrix. -/
noncomputable def burauMatrix {R : Type u} [CommRing R] (t : Rˣ) (w : BraidWord 2) :
    Matrix (Fin 2) (Fin 2) R :=
  ((burau t).eval w : GL2 R)

/-- For `t = -1` the generators don't commute. -/
theorem burau_not_comm :
    burauMatrix (-1 : ℤˣ) [(0, true), (1, true)] ≠
      burauMatrix (-1 : ℤˣ) [(1, true), (0, true)] := by
  intro h
  have h1 := congrFun (congrFun h 0) 0
  simp [burauMatrix, BraidRep.eval, burau, burau₁, burau₂] at h1

/-- The full twist of two strands is pure, and it isn't trivial. -/
theorem full_twist_pure :
    IsPure (n := 2) [(0, true), (0, true)] ∧
      burauMatrix (-1 : ℤˣ) [(0, true), (0, true)] ≠ 1 := by
  refine ⟨square_pure 0, fun h => ?_⟩
  have h1 := congrFun (congrFun h 0) 1
  simp [burauMatrix, BraidRep.eval, burau, burau₁] at h1

/-! ## Jones polynomial -/

/-- The sum of the signs of the crossings. -/
def exponentSum {n : Nat} (w : BraidWord n) : Int :=
  (w.map (fun x => if x.2 then (1 : Int) else -1)).sum

/-- The exponent sum of a composition of words. -/
theorem exponentSum_append {n : Nat} (v w : BraidWord n) :
    exponentSum (v ++ w) = exponentSum v + exponentSum w := by
  simp [exponentSum]

/-- The exponent sum of a word with one more crossing. -/
theorem exponentSum_cons {n : Nat} (x : Fin n × Bool) (w : BraidWord n) :
    exponentSum (x :: w) = (if x.2 then 1 else -1) + exponentSum w := by
  simp [exponentSum]

/-- A step doesn't change the exponent sum. -/
theorem BraidStep.exponentSum_eq {n : Nat} {v w : BraidWord n} (s : BraidStep v w) :
    exponentSum v = exponentSum w := by
  cases s with
  | cancel v w i b =>
      cases b <;> simp [exponentSum_append, exponentSum_cons]
  | far v w i j h => simp only [exponentSum_append, exponentSum_cons]
  | braid v w i j h => simp only [exponentSum_append, exponentSum_cons]

/-- The Jones polynomial of the closure of a braid on three strands, at a unit `t` of a
commutative ring: `t^k (t + t⁻¹ + trace)`, where `2 k` is the exponent sum.  The proof `hk`
makes `k` a function of the word, so a word has only one value.  A word with an odd exponent
sum needs a square root of `t` and is not covered. -/
noncomputable def jones {R : Type u} [CommRing R] (t : Rˣ) (k : Int) (w : BraidWord 2)
    (_hk : exponentSum w = 2 * k) : R :=
  ((t ^ k : Rˣ) : R) * ((t : R) + ((t⁻¹ : Rˣ) : R) + (burauMatrix t w).trace)

/-- The value depends on the word alone: two normalizations of the same word agree. -/
theorem jones_unique {R : Type u} [CommRing R] (t : Rˣ) {k l : Int} {w : BraidWord 2}
    (hk : exponentSum w = 2 * k) (hl : exponentSum w = 2 * l) :
    jones t k w hk = jones t l w hl := by
  have h : k = l := by omega
  subst h
  rfl

/-- A Markov move of the first kind doesn't change the closure, and it doesn't change the
polynomial. -/
noncomputable def jones_conj {R : Type u} [CommRing R] (t : Rˣ) (k : Int) (v w : BraidWord 2)
    (hk : exponentSum (v ++ w) = 2 * k) :
    Path (jones t k (v ++ w) hk) (jones t k (w ++ v)
      (by rw [exponentSum_append] at hk ⊢; omega)) :=
  Path.stepChain (by
    unfold jones burauMatrix
    rw [BraidRep.eval_append, BraidRep.eval_append, Units.val_mul, Units.val_mul,
      Matrix.trace_mul_comm])

/-- A step doesn't change it either. -/
noncomputable def jones_step {R : Type u} [CommRing R] (t : Rˣ) (k : Int) {v w : BraidWord 2}
    (s : BraidStep v w) (hk : exponentSum v = 2 * k) :
    Path (jones t k v hk) (jones t k w (s.exponentSum_eq.symm.trans hk)) :=
  Path.congrArg (fun g : GL2 R =>
    ((t ^ k : Rˣ) : R) * ((t : R) + ((t⁻¹ : Rˣ) : R) + Matrix.trace g.val))
    (s.evalPath (burau t))

/-- The closure of the braid with two crossings is the unknot. -/
def unknotWord : BraidWord 2 := [(0, true), (1, true)]

/-- The closure of this braid is the trefoil. -/
def trefoilWord : BraidWord 2 := [(0, true), (0, true), (0, true), (1, true)]

/-- The exponent sum of the unknot word. -/
theorem unknot_exponent : exponentSum unknotWord = 2 * 1 := rfl

/-- The exponent sum of the trefoil word. -/
theorem trefoil_exponent : exponentSum trefoilWord = 2 * 2 := rfl

/-- The polynomial of the unknot is 1. -/
noncomputable def jones_unknot {R : Type u} [CommRing R] (t : Rˣ) :
    Path (jones t 1 unknotWord unknot_exponent) 1 :=
  Path.stepChain (by
    simp [jones, burauMatrix, BraidRep.eval, burau, burau₁, burau₂, unknotWord,
      Matrix.trace_fin_two])

/-- The polynomial of the trefoil is `t + t³ - t⁴`. -/
noncomputable def jones_trefoil {R : Type u} [CommRing R] (t : Rˣ) :
    Path (jones t 2 trefoilWord trefoil_exponent) ((t : R) + t ^ 3 - t ^ 4) :=
  Path.stepChain (by
    have h : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := by simp
    simp [jones, burauMatrix, BraidRep.eval, burau, burau₁, burau₂, trefoilWord,
      Matrix.trace_fin_two]
    linear_combination (t : R) * h)

/-- For `t = 2` modulo 5 the two values are 1 and 4. -/
theorem trefoil_ne_unknot :
    ∃ t : (ZMod 5)ˣ, jones t 2 trefoilWord trefoil_exponent ≠
      jones t 1 unknotWord unknot_exponent := by
  refine ⟨⟨2, 3, by decide, by decide⟩, ?_⟩
  rw [(jones_trefoil _).toEq, (jones_unknot _).toEq]
  decide

end BraidGroups
end Algebra
end Path
end ComputationalPaths
