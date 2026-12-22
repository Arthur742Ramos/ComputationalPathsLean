/-
# Handle Decompositions via Computational Paths

This module formalizes handle decompositions of manifolds using the
computational paths framework. We define handles of various indices, the
Euler characteristic of a decomposition, handle cancellation, connected sums,
and cobordisms with handles in two neighbouring indices.

## Mathematical Background

A handle decomposition expresses a manifold as built by successively
attaching handles:
- **k-handle**: D^k × D^{n-k} attached along ∂D^k × D^{n-k}
- **Handle slide**: isotopy of the attaching sphere
- **Handle cancellation**: complementary handles (k and k+1) cancel
- **Every cobordism admits a handle decomposition** (Morse theory)

## Main results

- `chi_eq_counts`: the Euler characteristic from the numbers of handles
- `HandleCancellation.chi_eq`: cancellation keeps it, and `removal_changes_chi` shows that
  removing one handle does not
- `surface_chi`: a closed surface of genus `g` has Euler characteristic `2 - 2 g`
- `connectedSum_chi`: the Euler characteristic of a connected sum
- `isHCobordism_iff`: a cobordism with handles in two neighbouring indices is an
  h-cobordism if and only if its incidence matrix has determinant 1 or -1

## References

- Milnor, "Lectures on the h-Cobordism Theorem"
- Gompf-Stipsicz, "4-Manifolds and Kirby Calculus"
- Kosinski, "Differential Manifolds"
-/

import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ComputationalPaths
namespace Path
namespace Topology
namespace HandleDecomposition

/-! ## Handles -/

/-- A handle in dimension `n`. -/
structure Handle (n : Nat) where
  /-- The index. -/
  index : Nat
  /-- It is at most the dimension. -/
  index_le : index ≤ n

/-- A 0-handle: a ball. -/
def zeroHandle (n : Nat) : Handle n := ⟨0, Nat.zero_le n⟩

/-- A handle of top index: a ball that closes a boundary sphere. -/
def topHandle (n : Nat) : Handle n := ⟨n, le_refl n⟩

/-- The attaching sphere of a handle of positive index. -/
structure AttachingSphere (n : Nat) (h : Handle n) where
  /-- Its dimension. -/
  sphereDim : Nat
  /-- The dimension of the belt sphere. -/
  beltDim : Nat
  /-- The attaching sphere bounds the core. -/
  dim_eq : Path (sphereDim + 1) h.index
  /-- The belt sphere bounds the cocore. -/
  belt_eq : Path (h.index + beltDim + 1) n

/-- The attaching sphere and the belt sphere have dimensions that add up to `n - 2`.  In the
boundary, of dimension `n - 1`, they link. -/
theorem AttachingSphere.dims {n : Nat} {h : Handle n} (a : AttachingSphere n h) :
    a.sphereDim + a.beltDim + 2 = n := by
  have h1 := a.dim_eq.toEq
  have h2 := a.belt_eq.toEq
  omega

/-! ## Handle Decomposition -/

/-- A handle decomposition: handles in the order in which they are attached. -/
structure Decomposition (n : Nat) where
  /-- The handles. -/
  handles : List (Handle n)
  /-- The indices don't decrease. -/
  ordered : handles.Pairwise (fun h k => h.index ≤ k.index)

/-- Number of handles of index `k`. -/
def count {n : Nat} (l : List (Handle n)) (k : Nat) : Nat :=
  (l.filter (fun h => h.index == k)).length

/-- The Euler characteristic of a list of handles. -/
def chi {n : Nat} (l : List (Handle n)) : Int :=
  (l.map (fun h => (-1) ^ h.index)).sum

@[simp] theorem chi_nil {n : Nat} : chi ([] : List (Handle n)) = 0 := rfl

@[simp] theorem chi_cons {n : Nat} (h : Handle n) (l : List (Handle n)) :
    chi (h :: l) = (-1) ^ h.index + chi l := by
  simp [chi]

theorem chi_append {n : Nat} (l m : List (Handle n)) : chi (l ++ m) = chi l + chi m := by
  simp [chi]

/-- The Euler characteristic from the numbers of handles. -/
theorem chi_eq_counts {n : Nat} (l : List (Handle n)) :
    chi l = ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (count l k : Int) := by
  induction l with
  | nil => simp [count]
  | cons h l ih =>
      have h1 : ∀ k, (-1 : Int) ^ k * (count (h :: l) k : Int) =
          (-1) ^ k * (count l k : Int) + if h.index = k then (-1) ^ k else 0 := by
        intro k
        unfold count
        by_cases hk : h.index = k <;> simp [hk]
        ring
      rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_add_distrib, ← ih,
        Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le h.index_le)),
        chi_cons]
      ring

/-! ## Handle Slides -/

/-- A handle slide: the attaching maps change, the indices don't. -/
structure HandleSlide (n : Nat) where
  /-- The handles before the slide. -/
  before : List (Handle n)
  /-- The handles after the slide. -/
  after : List (Handle n)
  /-- The indices are the same. -/
  same_indices : Path (before.map Handle.index) (after.map Handle.index)

/-- A slide keeps the Euler characteristic. -/
noncomputable def HandleSlide.chi_eq {n : Nat} (s : HandleSlide n) :
    Path (chi s.before) (chi s.after) :=
  Path.stepChain (by
    have h : ∀ l : List (Handle n), chi l = ((l.map Handle.index).map (fun k => (-1) ^ k)).sum := by
      intro l
      rw [List.map_map]
      rfl
    rw [h, h, s.same_indices.toEq])

/-! ## Handle Cancellation -/

/-- Cancellation of a handle of index `k` with one of index `k + 1`. -/
structure HandleCancellation (n : Nat) where
  /-- The handles that are not touched. -/
  rest : List (Handle n)
  /-- The lower handle. -/
  lower : Handle n
  /-- The upper handle. -/
  upper : Handle n
  /-- Their indices are consecutive. -/
  consecutive : Path upper.index (lower.index + 1)

/-- Cancellation removes two handles. -/
noncomputable def HandleCancellation.count_decrease {n : Nat} (c : HandleCancellation n) :
    Path (c.lower :: c.upper :: c.rest).length (c.rest.length + 2) :=
  Path.stepChain (by simp)

/-- Cancellation keeps the Euler characteristic. -/
noncomputable def HandleCancellation.chi_eq {n : Nat} (c : HandleCancellation n) :
    Path (chi (c.lower :: c.upper :: c.rest)) (chi c.rest) :=
  Path.stepChain (by
    rw [chi_cons, chi_cons, c.consecutive.toEq, pow_succ]
    ring)

/-- Removing a single handle changes it. -/
theorem removal_changes_chi {n : Nat} (h : Handle n) (l : List (Handle n)) :
    chi (h :: l) ≠ chi l := by
  rw [chi_cons]
  intro he
  exact pow_ne_zero h.index (show (-1 : Int) ≠ 0 by decide) (by linarith)

/-! ## Closed surfaces -/

/-- The surface of genus `g`: a disc, `2 g` bands and another disc. -/
def surface (g : Nat) : Decomposition 2 where
  handles := zeroHandle 2 :: (List.replicate (2 * g) ⟨1, Nat.le_succ 1⟩ ++ [topHandle 2])
  ordered := by
    rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨fun _ _ => Nat.zero_le _, List.pairwise_replicate.2 (Or.inr (le_refl _)),
      List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.eq_of_mem_replicate ha, List.mem_singleton.1 hb]
    exact Nat.le_succ 1

/-- Its Euler characteristic is `2 - 2 g`. -/
noncomputable def surface_chi (g : Nat) : Path (chi (surface g).handles) (2 - 2 * (g : Int)) :=
  Path.stepChain (by
    have h : ∀ m, chi (List.replicate m (⟨1, Nat.le_succ 1⟩ : Handle 2)) = -(m : Int) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
          rw [List.replicate_succ, chi_cons, ih]
          push_cast
          ring
    show chi (_ :: _) = _
    rw [chi_cons, chi_append, h, chi_cons, chi_nil]
    simp only [zeroHandle, topHandle]
    push_cast
    ring)

/-- Surfaces of different genus have different Euler characteristic, so no slides and
cancellations lead from one to the other. -/
theorem surface_chi_inj (g h : Nat) (e : chi (surface g).handles = chi (surface h).handles) :
    g = h := by
  rw [(surface_chi g).toEq, (surface_chi h).toEq] at e
  omega

/-! ## Connected sums -/

/-- A closed connected manifold: one 0-handle, one top handle and others in between. -/
def closed {n : Nat} (l : List (Handle n)) : List (Handle n) :=
  zeroHandle n :: (l ++ [topHandle n])

/-- The connected sum has the middle handles of both. -/
def connectedSum {n : Nat} (l m : List (Handle n)) : List (Handle n) :=
  closed (l ++ m)

/-- The Euler characteristic of a connected sum: the sum of the Euler characteristics less
that of a sphere. -/
noncomputable def connectedSum_chi {n : Nat} (l m : List (Handle n)) :
    Path (chi (connectedSum l m)) (chi (closed l) + chi (closed m) - (1 + (-1) ^ n)) :=
  Path.stepChain (by
    simp only [connectedSum, closed, chi_cons, chi_append, chi_nil, zeroHandle, topHandle,
      pow_zero]
    ring)

/-! ## Cobordism and Handles -/

/-- A simply connected cobordism with handles of index `k` and `k + 1` only, by the
intersection numbers of the attaching spheres with the belt spheres. -/
structure CobordismHandles where
  /-- Number of handles of index `k`, and of index `k + 1`. -/
  rank : Nat
  /-- The incidence matrix. -/
  incidence : Matrix (Fin rank) (Fin rank) Int

/-- The cobordism is an h-cobordism if the boundary map of the handles is invertible: the
relative homology vanishes. -/
def CobordismHandles.IsHCobordism (W : CobordismHandles) : Prop :=
  IsUnit W.incidence

/-- This holds if and only if the determinant is 1 or -1. -/
theorem isHCobordism_iff (W : CobordismHandles) :
    W.IsHCobordism ↔ W.incidence.det = 1 ∨ W.incidence.det = -1 := by
  unfold CobordismHandles.IsHCobordism
  rw [Matrix.isUnit_iff_isUnit_det, Int.isUnit_iff]

/-- Sliding the handle `i` of index `k + 1` over the handle `j`. -/
def CobordismHandles.slide (W : CobordismHandles) (i j : Fin W.rank) (c : Int) :
    CobordismHandles where
  rank := W.rank
  incidence := Matrix.transvection i j c * W.incidence

/-- A slide keeps the determinant, so it takes h-cobordisms to h-cobordisms. -/
noncomputable def CobordismHandles.slide_det (W : CobordismHandles) (i j : Fin W.rank)
    (c : Int) (h : i ≠ j) : Path (W.slide i j c).incidence.det W.incidence.det :=
  Path.stepChain (by
    show (Matrix.transvection i j c * W.incidence).det = _
    rw [Matrix.det_mul, Matrix.det_transvection_of_ne i j h, one_mul])

/-- One pair of handles with intersection number `d`. -/
def onePair (d : Int) : CobordismHandles where
  rank := 1
  incidence := Matrix.of (fun _ _ => d)

/-- The pair gives an h-cobordism exactly for `d = 1` or `d = -1`.  For `d = 2` the relative
homology has order 2. -/
theorem onePair_isHCobordism (d : Int) : (onePair d).IsHCobordism ↔ d = 1 ∨ d = -1 := by
  rw [isHCobordism_iff]
  have h : (onePair d).incidence.det = d := Matrix.det_fin_one _
  rw [h]

end HandleDecomposition
end Topology
end Path
end ComputationalPaths
