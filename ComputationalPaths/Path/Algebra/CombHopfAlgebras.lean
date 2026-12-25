/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Abel

/-!
# Combinatorial Hopf Algebras

This module formalizes combinatorial Hopf algebras using computational paths:
compositions and their refinement, the antipode of the noncommutative symmetric
functions, and dendriform algebras.

## Key Constructions

| Definition/Theorem         | Description                                       |
|----------------------------|---------------------------------------------------|
| `Composition`              | Compositions, with refinement                      |
| `Composition.refines_size` | A refinement has the same size                     |
| `compositions`             | The list of all compositions of a number           |
| `antipode_right`           | The signed sum over compositions is a right inverse |
| `antipode_left`            | It is a left inverse as well                       |
| `DendriformAlgebra`        | Dendriform algebra with Path axioms                |
| `DendriformAlgebra.mul_assoc'` | The sum of the two products is associative     |
| `RotaBaxter.dendriform`    | The dendriform algebra of a Rota-Baxter operator   |

## References

- Aguiar & Mahajan, "Monoidal Functors, Species and Hopf Algebras"
- Grinberg & Reiner, "Hopf algebras in combinatorics"
- Loday & Ronco, "Hopf Algebra of the Planar Binary Trees"
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace CombHopfAlgebras

universe u

/-! ## Compositions -/

/-- A composition: a list of positive integers. -/
@[ext] structure Composition where
  /-- The parts. -/
  parts : List Nat
  /-- They are positive. -/
  pos : ∀ p, p ∈ parts → 0 < p

/-- The size: the sum of the parts. -/
def Composition.size (α : Composition) : Nat := α.parts.sum

/-- The first composition refines the second one: consecutive parts are added. -/
def Composition.Refines (α β : Composition) : Prop :=
  ∃ blocks : List (List Nat), α.parts = blocks.flatten ∧ β.parts = blocks.map List.sum

/-- A refinement has the same size. -/
theorem Composition.refines_size {α β : Composition} (h : α.Refines β) : α.size = β.size := by
  obtain ⟨l, h1, h2⟩ := h
  unfold Composition.size
  rw [h1, h2, List.sum_flatten]

/-- Every composition refines itself. -/
theorem Composition.refines_refl (α : Composition) : α.Refines α :=
  ⟨α.parts.map (fun p => [p]), by simp [← List.flatMap_def], by simp [Function.comp_def]⟩

/-- The composition `1 + 2` of 3. -/
def oneTwo : Composition := ⟨[1, 2], by decide⟩

/-- The composition `2 + 1` of 3. -/
def twoOne : Composition := ⟨[2, 1], by decide⟩

/-- `1 + 2` and `2 + 1` have the same size, but the first one doesn't refine the second. -/
theorem oneTwo_not_refines : oneTwo.size = twoOne.size ∧ ¬ oneTwo.Refines twoOne := by
  refine ⟨rfl, ?_⟩
  rintro ⟨l, h1, h2⟩
  have h1' : [1, 2] = l.flatten := h1
  have h2' : [2, 1] = l.map List.sum := h2
  match l, h2' with
  | [], h2' => exact absurd h2' (by simp)
  | [_], h2' => exact absurd h2' (by simp)
  | _ :: _ :: _ :: _, h2' => exact absurd h2' (by simp)
  | [b, c], h2' =>
      have hb : 2 = b.sum := by simpa using (List.cons.inj h2').1
      have hc : 1 = c.sum := by simpa using (List.cons.inj (List.cons.inj h2').2).1
      have h3 : [1, 2] = b ++ c := by simpa using h1'
      match b, hb, h3 with
      | [], hb, _ => exact absurd hb (by decide)
      | [x], hb, h3 =>
          have hx : 1 = x := (List.cons.inj h3).1
          subst hx
          exact absurd hb (by decide)
      | [x, y], hb, h3 =>
          have hx : 1 = x := (List.cons.inj h3).1
          have hy : 2 = y := (List.cons.inj (List.cons.inj h3).2).1
          subst hx hy
          exact absurd hb (by decide)
      | _ :: _ :: _ :: _, _, h3 => exact absurd h3 (by simp)

/-- The list of the compositions of a number, by the first part. -/
def compositions : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (List.finRange (n + 1)).flatMap (fun i =>
      (compositions (n - i.val)).map (fun α => (i.val + 1) :: α))

/-- The compositions of `n` have size `n`. -/
theorem compositions_sum (n : Nat) : ∀ α ∈ compositions n, α.sum = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro α hα
      cases n with
      | zero =>
          rw [compositions] at hα
          rw [List.mem_singleton.1 hα]
          rfl
      | succ n =>
          rw [compositions] at hα
          simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hα
          obtain ⟨i, β, hβ, rfl⟩ := hα
          have h := ih (n - i.val) (by omega) β hβ
          have hi := i.isLt
          rw [List.sum_cons, h]
          omega

/-! ## The antipode of the noncommutative symmetric functions -/

section Antipode

variable {A : Type u} [Ring A] (h : Nat → A)

/-- The term of a composition: the product of the elements `-h k` for its parts. -/
def term (α : List Nat) : A := (α.map (fun k => -h k)).prod

/-- The antipode of `h n`: the sum of the terms of all compositions of `n`. -/
def antipode (n : Nat) : A := ((compositions n).map (term h)).sum

/-- The sum of a list that is put together from lists. -/
theorem sum_flatMap_map {ι : Type} (l : List ι) (f : ι → List A) :
    (l.flatMap f).sum = (l.map (fun i => (f i).sum)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- The recursion by the first part. -/
theorem antipode_succ (n : Nat) :
    antipode h (n + 1) = ∑ i : Fin (n + 1), -h (i.val + 1) * antipode h (n - i.val) := by
  unfold antipode
  rw [compositions, List.map_flatMap, sum_flatMap_map, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left (fun i _ => ?_)
  rw [List.map_map, ← List.sum_map_mul_left]
  rfl

open PowerSeries Finset

/-- The generating series is a right inverse of that of the generators.  In the Hopf algebra
with the coproduct `Δ h n = Σ h i ⊗ h (n - i)` this is one of the laws of the antipode. -/
noncomputable def antipode_right (h0 : h 0 = 1) :
    Path (PowerSeries.mk h * PowerSeries.mk (antipode h)) 1 :=
  Path.stepChain (by
    ext n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
    simp only [PowerSeries.coeff_mk]
    cases n with
    | zero =>
        have h1 : antipode h 0 = 1 := by simp [antipode, compositions, term]
        simp [h0, h1]
    | succ n =>
        rw [Finset.Nat.sum_antidiagonal_succ, h0, one_mul, antipode_succ,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => h (i + 1) * antipode h j),
          Finset.sum_range, ← Finset.sum_add_distrib, if_neg (Nat.succ_ne_zero n)]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [neg_mul, neg_add_cancel])

/-- It is a left inverse as well, although the generators needn't commute: the series of the
antipode has a right inverse itself. -/
noncomputable def antipode_left (h0 : h 0 = 1) :
    Path (PowerSeries.mk (antipode h) * PowerSeries.mk h) 1 :=
  Path.stepChain (by
    have h1 := (antipode_right h h0).toEq
    have h2 := (antipode_right (antipode h) (by simp [antipode, compositions, term])).toEq
    have h3 : PowerSeries.mk h = PowerSeries.mk (antipode (antipode h)) := by
      calc PowerSeries.mk h
          = PowerSeries.mk h * (PowerSeries.mk (antipode h) *
              PowerSeries.mk (antipode (antipode h))) := by rw [h2, mul_one]
        _ = _ := by rw [← mul_assoc, h1, one_mul]
    calc PowerSeries.mk (antipode h) * PowerSeries.mk h
        = PowerSeries.mk (antipode h) * PowerSeries.mk (antipode (antipode h)) := by
          rw [← h3]
      _ = 1 := h2)

/-- So the square of the antipode is the identity on the generators. -/
theorem antipode_involutive (h0 : h 0 = 1) (n : Nat) : antipode (antipode h) n = h n := by
  have h1 := (antipode_left h h0).toEq
  have h2 := (antipode_right (antipode h) (by simp [antipode, compositions, term])).toEq
  have h3 : PowerSeries.mk (antipode (antipode h)) = PowerSeries.mk h := by
    calc PowerSeries.mk (antipode (antipode h))
        = PowerSeries.mk h * PowerSeries.mk (antipode h) *
            PowerSeries.mk (antipode (antipode h)) := by
          rw [(antipode_right h h0).toEq, one_mul]
      _ = PowerSeries.mk h := by rw [mul_assoc, h2, mul_one]
  have h4 := _root_.congrArg (PowerSeries.coeff n) h3
  simpa only [PowerSeries.coeff_mk] using h4

end Antipode

/-- The second value is `h₁² - h₂`. -/
theorem antipode_two {A : Type u} [Ring A] (h : Nat → A) : antipode h 2 = h 1 * h 1 - h 2 := by
  have h1 : compositions 2 = [[1, 1], [2]] := by decide +kernel
  simp [antipode, h1, term]
  abel

/-- For the series `1 + t + t² + ⋯` the antipode is `1 - t`: a number `n ≥ 2` has as many
compositions with an even number of parts as with an odd number.  Here are the first cases. -/
theorem antipode_geometric :
    (List.range 6).map (antipode (fun _ => (1 : Int))) = [1, -1, 0, 0, 0, 0] := by
  decide +kernel

/-! ## Dendriform Algebras -/

/-- A dendriform algebra: a product that is split into two parts. -/
structure DendriformAlgebra (D : Type u) [AddCommGroup D] where
  /-- The left part. -/
  prec : D →+ D →+ D
  /-- The right part. -/
  succ : D →+ D →+ D
  /-- The first law. -/
  dendri_1 : ∀ x y z, Path (prec (prec x y) z) (prec x (prec y z + succ y z))
  /-- The second law. -/
  dendri_2 : ∀ x y z, Path (prec (succ x y) z) (succ x (prec y z))
  /-- The third law. -/
  dendri_3 : ∀ x y z, Path (succ (prec x y + succ x y) z) (succ x (succ y z))

namespace DendriformAlgebra

variable {D : Type u} [AddCommGroup D] (X : DendriformAlgebra D)

/-- The product. -/
def mul (x y : D) : D := X.prec x y + X.succ x y

/-- It is associative, by all three laws. -/
noncomputable def mul_assoc' (x y z : D) : Path (X.mul (X.mul x y) z) (X.mul x (X.mul y z)) :=
  Path.stepChain (by
    show X.prec (X.prec x y + X.succ x y) z + X.succ (X.prec x y + X.succ x y) z =
      X.prec x (X.prec y z + X.succ y z) + X.succ x (X.prec y z + X.succ y z)
    rw [(X.dendri_3 x y z).toEq, map_add, AddMonoidHom.add_apply, (X.dendri_1 x y z).toEq,
      (X.dendri_2 x y z).toEq, map_add (X.succ x)]
    abel)

end DendriformAlgebra

/-- A Rota-Baxter operator, such as integration of functions. -/
structure RotaBaxter (A : Type u) [Ring A] where
  /-- The operator. -/
  toFun : A →+ A
  /-- Integration by parts. -/
  parts : ∀ x y, Path (toFun x * toFun y) (toFun (x * toFun y + toFun x * y))

/-- Its dendriform algebra. -/
noncomputable def RotaBaxter.dendriform {A : Type u} [Ring A] (R : RotaBaxter A) :
    DendriformAlgebra A where
  prec := AddMonoidHom.mk' (fun x => (AddMonoidHom.mulLeft x).comp R.toFun) (fun x y => by
    ext z
    simp [add_mul])
  succ := AddMonoidHom.mk' (fun x => AddMonoidHom.mulLeft (R.toFun x)) (fun x y => by
    ext z
    simp [add_mul])
  dendri_1 := fun x y z => Path.stepChain (by
    show x * R.toFun y * R.toFun z = x * R.toFun (y * R.toFun z + R.toFun y * z)
    rw [mul_assoc, (R.parts y z).toEq])
  dendri_2 := fun x y z => Path.stepChain (mul_assoc _ _ _)
  dendri_3 := fun x y z => Path.stepChain (by
    show R.toFun (x * R.toFun y + R.toFun x * y) * z = R.toFun x * (R.toFun y * z)
    rw [← (R.parts x y).toEq, mul_assoc])

open DualNumber TrivSqZeroExt

/-- The operator `a + b ε ↦ a ε` on the dual numbers. -/
noncomputable def dualShift : RotaBaxter (DualNumber Int) where
  toFun :=
    { toFun := fun x => inr (fst x)
      map_zero' := by simp
      map_add' := fun x y => by rw [fst_add, inr_add] }
  parts := fun x y => Path.stepChain (by
    show (inr (fst x) * inr (fst y) : DualNumber Int) =
      inr (fst (x * inr (fst y) + inr (fst x) * y))
    rw [inr_mul_inr, fst_add, fst_mul, fst_mul, fst_inr, fst_inr, mul_zero, zero_mul, add_zero,
      inr_zero])

/-- Its products are not zero.  The identity is not a Rota-Baxter operator, because
`1 · 1 ≠ 1 · 1 + 1 · 1`. -/
theorem dualShift_products :
    dualShift.dendriform.prec 1 1 = ε ∧
      ¬ ∀ x y : Int, x * y = x * y + x * y := by
  refine ⟨?_, fun h => absurd (h 1 1) (by decide)⟩
  show (1 : DualNumber Int) * inr (fst (1 : DualNumber Int)) = ε
  rw [one_mul, fst_one]
  rfl

end CombHopfAlgebras
end Algebra
end Path
end ComputationalPaths
