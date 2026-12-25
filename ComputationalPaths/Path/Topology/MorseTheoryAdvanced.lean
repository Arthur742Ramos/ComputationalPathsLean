/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Advanced Morse Theory

This module formalizes the counting of critical points: the strong Morse
inequalities, Morse-Bott functions, functions with a symmetry, Cerf theory,
and the dimensions of the Morse-Smale complex.

## Mathematical Background

- **Morse-Bott**: generalization where critical sets are submanifolds
- **Equivariant Morse theory**: Morse theory with group actions
- **Morse homology**: chain complex from gradient flow, isomorphic to singular homology
- **Cerf theory**: one-parameter families of functions, birth-death singularities
- **Morse-Smale complex**: CW-decomposition from stable/unstable manifolds

## Main results

- `weak_morse_inequality`, `strong_morse_inequality`: the Morse inequalities
- `morse_euler`: the alternating sum of the Morse numbers is the Euler characteristic
- `MorseBottFunction.euler_perturb`: a Morse-Bott function and its perturbations agree
- `equivariant_count`: critical points and fixed critical points agree modulo `p`
- `CerfStep.euler_eq`, `torus_sphere_not_cerf`: births and deaths keep the Euler
  characteristic

## References

- Bott, "Morse theory indomitable"
- Cerf, "La stratification naturelle des espaces de fonctions"
- Schwarz, "Morse Homology"
- Milnor, "Lectures on the h-cobordism theorem"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace MorseTheoryAdvanced

universe u v

/-! ## Morse Functions -/

/-- A Morse function, by its critical points. -/
structure MorseFunctionExt where
  /-- The critical points. -/
  critical : Type u
  /-- The list of all of them. -/
  criticalPoints : List critical
  /-- Every point is listed once. -/
  nodup : criticalPoints.Nodup
  /-- The index. -/
  index : critical → Nat
  /-- Dimension of the manifold. -/
  dim : Nat
  /-- The index is at most the dimension. -/
  index_le_dim : ∀ p, p ∈ criticalPoints → index p ≤ dim

/-- Number of critical points of index `k`. -/
def morseNumberExt (f : MorseFunctionExt.{u}) (k : Nat) : Nat :=
  (f.criticalPoints.filter (fun p => f.index p == k)).length

/-- The alternating sum over the critical points. -/
def euler (f : MorseFunctionExt.{u}) : Int :=
  (f.criticalPoints.map (fun p => (-1) ^ f.index p)).sum

/-- It is the alternating sum of the Morse numbers. -/
theorem euler_eq_morse (f : MorseFunctionExt.{u}) :
    euler f = ∑ k ∈ Finset.range (f.dim + 1), (-1) ^ k * (morseNumberExt f k : Int) := by
  obtain ⟨C, l, nd, i, d, h⟩ := f
  show (l.map (fun p => (-1) ^ i p)).sum = ∑ k ∈ Finset.range (d + 1),
    (-1) ^ k * (((l.filter (fun p => i p == k)).length : Nat) : Int)
  clear nd
  induction l with
  | nil => simp
  | cons p l ih =>
      have h1 : ∀ k, (-1 : Int) ^ k * ((((p :: l).filter (fun p => i p == k)).length : Nat) : Int) =
          (-1) ^ k * (((l.filter (fun p => i p == k)).length : Nat) : Int) +
            if i p = k then (-1) ^ k else 0 := by
        intro k
        by_cases hk : i p = k <;> simp [hk]
        ring
      rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_add_distrib,
        ← ih (fun q hq => h q (List.mem_cons_of_mem _ hq)), Finset.sum_ite_eq,
        if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le (h p List.mem_cons_self)))]
      simp only [List.map_cons, List.sum_cons]
      ring

/-! ## Morse Homology -/

/-- The Betti numbers of the Morse complex and the ranks of its boundary maps. -/
structure MorseHomologyGroup (f : MorseFunctionExt.{u}) where
  /-- The Betti numbers. -/
  betti : Nat → Nat
  /-- The rank of the boundary map from degree `k` to degree `k - 1`. -/
  rank : Nat → Nat
  /-- There is nothing below degree 0. -/
  rank_zero : Path (rank 0) 0
  /-- A chain group consists of homology, boundaries, and chains with a boundary. -/
  rank_nullity : ∀ k, Path (betti k + rank k + rank (k + 1)) (morseNumberExt f k)

/-- The weak Morse inequalities. -/
theorem weak_morse_inequality {f : MorseFunctionExt.{u}} (h : MorseHomologyGroup f)
    (k : Nat) : h.betti k ≤ morseNumberExt f k := by
  have h1 := (h.rank_nullity k).toEq
  omega

/-- The difference of the alternating sums up to degree `k` is the rank of the next boundary
map. -/
noncomputable def strong_morse_defect {f : MorseFunctionExt.{u}} (h : MorseHomologyGroup f)
    (k : Nat) :
    Path (∑ i ∈ Finset.range (k + 1), (-1 : Int) ^ (k + i) * (morseNumberExt f i : Int))
      (∑ i ∈ Finset.range (k + 1), (-1 : Int) ^ (k + i) * (h.betti i : Int) +
        (h.rank (k + 1) : Int)) :=
  Path.stepChain (by
    induction k with
    | zero =>
        have h1 : h.betti 0 + h.rank 0 + h.rank 1 = morseNumberExt f 0 :=
          (h.rank_nullity 0).toEq
        have h2 := h.rank_zero.toEq
        simp
        omega
    | succ k ih =>
        have hs : ∀ g : Nat → Int, ∑ i ∈ Finset.range (k + 1 + 1), (-1 : Int) ^ (k + 1 + i) * g i =
            - (∑ i ∈ Finset.range (k + 1), (-1 : Int) ^ (k + i) * g i) + g (k + 1) := by
          intro g
          rw [Finset.sum_range_succ, ← Finset.sum_neg_distrib,
            Even.neg_one_pow ⟨k + 1, rfl⟩, one_mul]
          congr 1
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [show k + 1 + i = k + i + 1 by omega, pow_succ]
          ring
        have h1 := (h.rank_nullity (k + 1)).toEq
        rw [hs, hs, ih, ← h1]
        push_cast
        ring)

/-- The strong Morse inequalities. -/
theorem strong_morse_inequality {f : MorseFunctionExt.{u}} (h : MorseHomologyGroup f)
    (k : Nat) :
    ∑ i ∈ Finset.range (k + 1), (-1 : Int) ^ (k + i) * (h.betti i : Int) ≤
      ∑ i ∈ Finset.range (k + 1), (-1 : Int) ^ (k + i) * (morseNumberExt f i : Int) := by
  rw [(strong_morse_defect h k).toEq]
  have h1 : (0 : Int) ≤ (h.rank (k + 1) : Int) := Int.natCast_nonneg _
  linarith

/-- The Euler characteristic from the Betti numbers and from the critical points. -/
theorem morse_euler {f : MorseFunctionExt.{u}} (h : MorseHomologyGroup f)
    (hd : h.rank (f.dim + 1) = 0) :
    ∑ i ∈ Finset.range (f.dim + 1), (-1 : Int) ^ i * (h.betti i : Int) = euler f := by
  have h1 := (strong_morse_defect h f.dim).toEq
  rw [hd] at h1
  have hs : ∀ g : Nat → Int, ∑ i ∈ Finset.range (f.dim + 1), (-1 : Int) ^ (f.dim + i) * g i =
      (-1) ^ f.dim * ∑ i ∈ Finset.range (f.dim + 1), (-1 : Int) ^ i * g i := by
    intro g
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [pow_add, mul_assoc]
  rw [hs, hs, Nat.cast_zero, add_zero] at h1
  rw [euler_eq_morse]
  exact (mul_left_cancel₀ (pow_ne_zero _ (by decide)) h1).symm

/-- A Morse function with given indices.  The critical points are the positions in the list,
so that points with the same index are different. -/
def ofIndices (d : Nat) (l : List Nat) (h : ∀ i, i ∈ l → i ≤ d) : MorseFunctionExt.{0} where
  critical := Fin l.length
  criticalPoints := List.finRange l.length
  nodup := List.nodup_finRange l.length
  index := l.get
  dim := d
  index_le_dim := fun p _ => h _ (List.get_mem l p)

/-- The positions in a list give its entries. -/
theorem map_get_positions (l : List Nat) : (List.finRange l.length).map l.get = l :=
  List.ext_getElem (by simp) (fun i h₁ h₂ => by simp)

/-- The Morse numbers count how often an index is in the list. -/
theorem morseNumberExt_ofIndices (d : Nat) (l : List Nat) (h : ∀ i, i ∈ l → i ≤ d) (k : Nat) :
    morseNumberExt (ofIndices d l h) k = (l.filter (fun i => i == k)).length := by
  have h1 : ((List.finRange l.length).filter (fun p => l.get p == k)).length =
      (((List.finRange l.length).map l.get).filter (fun i => i == k)).length := by
    rw [List.filter_map, List.length_map]
    rfl
  rw [map_get_positions] at h1
  exact h1

/-- The Euler characteristic is the alternating sum over the list. -/
theorem euler_ofIndices (d : Nat) (l : List Nat) (h : ∀ i, i ∈ l → i ≤ d) :
    euler (ofIndices d l h) = (l.map (fun i => (-1) ^ i)).sum := by
  have h1 : ((List.finRange l.length).map (fun p => (-1 : Int) ^ l.get p)).sum =
      (((List.finRange l.length).map l.get).map (fun i => (-1 : Int) ^ i)).sum := by
    rw [List.map_map]
    rfl
  rw [map_get_positions] at h1
  exact h1

/-- The height of a torus: a minimum, two saddles and a maximum. -/
def torusHeight : MorseFunctionExt.{0} := ofIndices 2 [0, 1, 1, 2] (by decide)

/-- A sphere with a dent: a minimum, a saddle and two maxima. -/
def dentedSphere : MorseFunctionExt.{0} := ofIndices 2 [0, 1, 2, 2] (by decide)

/-- The Euler characteristics are 0 and 2. -/
theorem euler_examples : euler torusHeight = 0 ∧ euler dentedSphere = 2 := by
  unfold torusHeight dentedSphere
  rw [euler_ofIndices, euler_ofIndices]
  decide

/-- The torus has two critical points of index 1. -/
theorem torus_saddles : morseNumberExt torusHeight 1 = 2 := by
  unfold torusHeight
  rw [morseNumberExt_ofIndices]
  decide

/-- The homology of the sphere from the dented one: a maximum and the saddle cancel. -/
noncomputable def dentedSphereHomology : MorseHomologyGroup dentedSphere where
  betti := fun k => if k = 0 ∨ k = 2 then 1 else 0
  rank := fun k => if k = 2 then 1 else 0
  rank_zero := Path.stepChain rfl
  rank_nullity := fun k => Path.stepChain (by
    unfold dentedSphere
    rw [morseNumberExt_ofIndices]
    match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 => simp)

/-- The torus has no Morse homology like that of the sphere. -/
theorem torus_not_sphere (h : MorseHomologyGroup torusHeight) (hr : h.rank 3 = 0) :
    ¬ (h.betti 0 = 1 ∧ h.betti 1 = 0 ∧ h.betti 2 = 1) := by
  rintro ⟨h0, h1, h2⟩
  have he : ∑ i ∈ Finset.range 3, (-1 : Int) ^ i * (h.betti i : Int) = 0 :=
    (morse_euler h hr).trans euler_examples.1
  simp [Finset.sum_range_succ, h0, h1, h2] at he

/-! ## Morse-Bott Theory -/

/-- A Morse-Bott function: critical manifolds, each with a Morse function on it and with the
index in the normal direction. -/
structure MorseBottFunction where
  /-- The indices on each critical manifold, and the normal index. -/
  criticalManifolds : List (List Nat × Nat)

/-- The Euler characteristic of a list of indices. -/
def listEuler (l : List Nat) : Int := (l.map (fun i => (-1) ^ i)).sum

/-- The sum of the Euler characteristics of the critical manifolds, with the sign of the
normal index. -/
def MorseBottFunction.euler (f : MorseBottFunction) : Int :=
  (f.criticalManifolds.map (fun c => (-1) ^ c.2 * listEuler c.1)).sum

/-- The indices after a small perturbation: the index on the critical manifold is added to
the normal index. -/
def MorseBottFunction.perturb (f : MorseBottFunction) : List Nat :=
  f.criticalManifolds.flatMap (fun c => c.1.map (fun i => c.2 + i))

/-- The perturbation has the same Euler characteristic. -/
noncomputable def MorseBottFunction.euler_perturb (f : MorseBottFunction) :
    Path (listEuler f.perturb) f.euler :=
  Path.stepChain (by
    obtain ⟨l⟩ := f
    unfold MorseBottFunction.euler MorseBottFunction.perturb
    induction l with
    | nil => rfl
    | cons c l ih =>
        have h : ∀ (n : Nat) (m : List Nat), listEuler (m.map (fun i => n + i)) =
            (-1) ^ n * listEuler m := by
          intro n m
          induction m with
          | nil => simp [listEuler]
          | cons i m im =>
              simp only [listEuler, List.map_cons, List.sum_cons, List.map_map] at *
              rw [im, pow_add]
              ring
        have ha : ∀ a b : List Nat, listEuler (a ++ b) = listEuler a + listEuler b := by
          intro a b
          simp [listEuler]
        simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
        rw [ha, h]
        exact _root_.congrArg _ ih)

/-- The square of the height on the sphere: the equator is a circle of minima, and the poles
are maxima. -/
def heightSquared : MorseBottFunction := ⟨[([0, 1], 0), ([0], 2), ([0], 2)]⟩

/-- A torus that lies on a table: a circle of minima and a circle of maxima. -/
def lyingTorus : MorseBottFunction := ⟨[([0, 1], 0), ([0, 1], 1)]⟩

/-- They give the Euler characteristics of the sphere and of the torus. -/
theorem morse_bott_examples : heightSquared.euler = 2 ∧ lyingTorus.euler = 0 := by
  decide

/-! ## Equivariant Morse Theory -/

/-- If a group of prime power order acts on the critical points, their number is congruent to
the number of fixed ones. -/
theorem equivariant_count {G : Type u} [Group G] {p : Nat} [Fact p.Prime] (hG : IsPGroup p G)
    (C : Type v) [MulAction G C] [Finite C] :
    Nat.card C ≡ Nat.card (MulAction.fixedPoints G C) [MOD p] :=
  hG.card_modEq_card_fixedPoints C

/-- So without fixed critical points the number is divisible by `p`. -/
theorem free_count {G : Type u} [Group G] {p : Nat} [Fact p.Prime] (hG : IsPGroup p G)
    (C : Type v) [MulAction G C] [Finite C] (h : IsEmpty (MulAction.fixedPoints G C)) :
    p ∣ Nat.card C := by
  have h1 := equivariant_count hG C
  rw [Nat.card_eq_zero.2 (Or.inl h)] at h1
  exact (Nat.modEq_zero_iff_dvd).1 h1

/-! ## Cerf Theory -/

/-- What happens to the critical points in a generic family of functions. -/
inductive CerfStep : List Nat → List Nat → Type
  /-- Two critical points of neighbouring index are born. -/
  | birth (l : List Nat) (k : Nat) : CerfStep l (k :: (k + 1) :: l)
  /-- Two critical points cancel. -/
  | death (l : List Nat) (k : Nat) : CerfStep (k :: (k + 1) :: l) l
  /-- Two critical values cross. -/
  | crossing {l m : List Nat} (h : l.Perm m) : CerfStep l m

theorem listEuler_pair (l : List Nat) (k : Nat) : listEuler (k :: (k + 1) :: l) = listEuler l := by
  simp only [listEuler, List.map_cons, List.sum_cons, pow_succ]
  ring

/-- A step keeps the Euler characteristic. -/
noncomputable def CerfStep.euler_eq {l m : List Nat} (s : CerfStep l m) :
    Path (listEuler l) (listEuler m) :=
  Path.stepChain (by
    cases s with
    | birth => exact (listEuler_pair _ _).symm
    | death => exact listEuler_pair _ _
    | crossing h => exact (h.map _).sum_eq)

/-- Functions that are joined by a generic family. -/
inductive CerfPath : List Nat → List Nat → Type
  /-- The constant family. -/
  | refl (l : List Nat) : CerfPath l l
  /-- One more step. -/
  | step {l m n : List Nat} : CerfPath l m → CerfStep m n → CerfPath l n

/-- The Euler characteristic is constant in a family. -/
noncomputable def CerfPath.euler_eq {l m : List Nat} :
    CerfPath l m → Path (listEuler l) (listEuler m)
  | .refl _ => Path.refl _
  | .step p s => Path.trans p.euler_eq s.euler_eq

/-- The dented sphere and the round sphere are joined by a family. -/
def dentedToRound : CerfPath [0, 1, 2, 2] [0, 2] :=
  .step (.step (.refl _) (.crossing (show [0, 1, 2, 2].Perm [1, 2, 0, 2] by decide)))
    (.death [0, 2] 1)

/-- The torus and the sphere are not. -/
theorem torus_sphere_not_cerf (p : CerfPath [0, 1, 1, 2] [0, 2]) : False :=
  absurd p.euler_eq.toEq (by decide)

/-! ## Morse-Smale Complex -/

/-- The flow lines between two critical points, by their dimensions. -/
structure MorseSmaleCondition where
  /-- Dimension of the manifold. -/
  dim : Nat
  /-- Index of the upper point. -/
  upper : Nat
  /-- Index of the lower point. -/
  lower : Nat
  /-- The index of the upper point is at most the dimension. -/
  upper_le : upper ≤ dim
  /-- The index of the lower point is at most the dimension. -/
  lower_le : lower ≤ dim
  /-- Dimension of the stable manifold of the lower point. -/
  stableDim : Nat
  /-- The stable and the unstable manifold of a point have complementary dimensions. -/
  stable_eq : Path (stableDim + lower) dim
  /-- Dimension of the space of points on flow lines between the two. -/
  intersectionDim : Nat
  /-- The unstable and the stable manifold are transverse. -/
  transverse : Path (intersectionDim + dim) (upper + stableDim)

/-- The dimension is the difference of the indices. -/
theorem MorseSmaleCondition.intersection_dim (c : MorseSmaleCondition) :
    c.intersectionDim + c.lower = c.upper := by
  have h1 := c.stable_eq.toEq
  have h2 := c.transverse.toEq
  omega

/-- A flow line has dimension one, so the index drops along it. -/
theorem MorseSmaleCondition.index_drops (c : MorseSmaleCondition)
    (h : 1 ≤ c.intersectionDim) : c.lower < c.upper := by
  have h1 := c.intersection_dim
  omega

end MorseTheoryAdvanced
end Topology
end Path
end ComputationalPaths
