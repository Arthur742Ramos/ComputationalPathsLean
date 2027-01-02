/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Handlebody Theory

This module formalizes handlebody theory using the computational paths
framework. We define handles and their Euler characteristic, the cells
of a handle decomposition, and the linking matrices of Kirby diagrams with
the effect of slides and blow-ups on them.

## Mathematical Background

Handlebody theory studies manifolds built by attaching handles:
- **Handle attachment**: a k-handle D^k × D^{n-k} attached via ∂D^k × D^{n-k}
- **CW structure**: a CW decomposition induced by a handle decomposition
- **Kirby diagrams**: framed link diagrams encoding 4-manifold handle
  decompositions (2-handles on a 0-handle)
- **Handle slides**: isotopy of the attaching sphere over a belt sphere
- **Handle cancellation**: a k-handle and (k+1)-handle cancel when the
  attaching sphere meets the belt sphere transversely in one point

## Main results

- `total_cells`: there is one cell for each handle
- `HandleCancellation.intersection_unit`: spheres that meet in one point have intersection
  number 1 or -1; `three_points_unit`: three signs can also have the sum 1
- `cancel_euler`, `trade_euler`: cancelling or trading handles keeps the Euler
  characteristic
- `KirbyDiagram.slide_det`: a handle slide keeps the determinant of the linking matrix
- `slide_two_components`: the framing after a slide is `n₁ + n₂ + 2 l`
- `KirbyEquivalent.det_natAbs`: the Kirby moves keep the order of the first homology of the
  boundary, so `unknot_not_equivalent` separates two framings of the unknot

A Kirby diagram is represented only by its linking matrix.  So the results here can show
that two diagrams are not related by Kirby moves, but not that they are.

## References

- Gompf-Stipsicz, "4-Manifolds and Kirby Calculus"
- Milnor, "Lectures on the h-Cobordism Theorem"
- Scorpan, "The Wild World of 4-Manifolds"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace HandleBody

universe u

/-! ## Handle Data -/

/-- A handle of index `k` in dimension `n`. -/
structure RichHandle (n : Nat) where
  /-- The index. -/
  index : Nat
  /-- It is at most the dimension. -/
  index_le : index ≤ n
  /-- Dimension of the cocore. -/
  coindex : Nat
  /-- The dimensions of core and cocore add up. -/
  dim_eq : Path (index + coindex) n

/-- The handle of the dual decomposition: core and cocore change places. -/
noncomputable def RichHandle.dual {n : Nat} (h : RichHandle n) : RichHandle n where
  index := h.coindex
  index_le := by
    have h1 := h.dim_eq.toEq
    omega
  coindex := h.index
  dim_eq := Path.trans (Path.stepChain (Nat.add_comm h.coindex h.index)) h.dim_eq

/-- The handle of a given index. -/
noncomputable def standardHandle (n k : Nat) (h : k ≤ n) : RichHandle n where
  index := k
  index_le := h
  coindex := n - k
  dim_eq := Path.stepChain (by omega)

/-! ## Handle decompositions -/

/-- Handles attached in order of their index. -/
structure HandleSequence (n : Nat) where
  /-- The handles. -/
  handles : List (RichHandle n)
  /-- The indices don't decrease. -/
  ordered : handles.Pairwise (fun h k => h.index ≤ k.index)

/-- Number of handles of index `k`. -/
def handleCount {n : Nat} (l : List (RichHandle n)) (k : Nat) : Nat :=
  (l.filter (fun h => h.index == k)).length

/-- The Euler characteristic of a handle decomposition. -/
def euler {n : Nat} (l : List (RichHandle n)) : Int :=
  (l.map (fun h => (-1) ^ h.index)).sum

/-- There is one cell for each handle. -/
theorem total_cells {n : Nat} (l : List (RichHandle n)) :
    ∑ k ∈ Finset.range (n + 1), handleCount l k = l.length := by
  induction l with
  | nil => simp [handleCount]
  | cons h l ih =>
      have h1 : ∀ k, handleCount (h :: l) k = handleCount l k + if h.index = k then 1 else 0 := by
        intro k
        unfold handleCount
        by_cases hk : h.index = k <;> simp [hk]
      rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_add_distrib, ih,
        Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le h.index_le)),
        List.length_cons]

/-- The Euler characteristic is the alternating sum of the numbers of cells. -/
theorem euler_eq_sum {n : Nat} (l : List (RichHandle n)) :
    euler l = ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (handleCount l k : Int) := by
  induction l with
  | nil => simp [handleCount, euler]
  | cons h l ih =>
      have h1 : ∀ k, (-1 : Int) ^ k * (handleCount (h :: l) k : Int) =
          (-1) ^ k * (handleCount l k : Int) + if h.index = k then (-1) ^ k else 0 := by
        intro k
        unfold handleCount
        by_cases hk : h.index = k <;> simp [hk]
        ring
      rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_add_distrib, ← ih,
        Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le h.index_le))]
      simp only [euler, List.map_cons, List.sum_cons]
      ring

/-- Reordering the handles keeps the Euler characteristic. -/
theorem rearrange_euler {n : Nat} {l m : List (RichHandle n)} (h : l.Perm m) :
    euler l = euler m :=
  (h.map _).sum_eq

/-- In even dimension the dual decomposition has the same Euler characteristic, and in odd
dimension the opposite one. -/
theorem dual_euler {n : Nat} (l : List (RichHandle n)) :
    euler (l.map RichHandle.dual) = (-1) ^ n * euler l := by
  induction l with
  | nil => simp [euler]
  | cons h l ih =>
      have h1 : ((-1 : Int)) ^ h.coindex = (-1) ^ n * (-1) ^ h.index := by
        have h2 : ((-1 : Int)) ^ n = (-1) ^ (h.index + h.coindex) :=
          _root_.congrArg _ h.dim_eq.toEq.symm
        rw [h2, pow_add, mul_comm ((-1 : Int) ^ h.index), mul_assoc, ← pow_add,
          Even.neg_one_pow ⟨h.index, rfl⟩, mul_one]
      simp only [euler, List.map_cons, List.sum_cons, RichHandle.dual] at *
      rw [ih, h1]
      ring

/-! ## Handle Cancellation -/

/-- The signed count of intersection points, given by their signs. -/
def signedCount (l : List Bool) : Int :=
  (l.map (fun s => if s then 1 else -1)).sum

/-- A pair of handles that cancel: the attaching sphere of the upper handle meets the belt
sphere of the lower handle in one point.  The points are given by their signs. -/
structure HandleCancellation (n : Nat) where
  /-- The lower handle. -/
  lowerHandle : RichHandle n
  /-- The upper handle. -/
  upperHandle : RichHandle n
  /-- Their indices are consecutive. -/
  consecutive : Path upperHandle.index (lowerHandle.index + 1)
  /-- The signs of the transverse intersections of the two spheres. -/
  signs : List Bool
  /-- There is exactly one intersection. -/
  one_point : Path signs.length 1

/-- The algebraic intersection number. -/
def HandleCancellation.intersectionNumber {n : Nat} (c : HandleCancellation n) : Int :=
  signedCount c.signs

/-- The intersection number is 1 or -1. -/
theorem HandleCancellation.intersection_unit {n : Nat} (c : HandleCancellation n) :
    c.intersectionNumber = 1 ∨ c.intersectionNumber = -1 := by
  obtain ⟨s, hs⟩ := List.length_eq_one_iff.1 c.one_point.toEq
  unfold HandleCancellation.intersectionNumber
  rw [hs]
  cases s
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- So its square is 1. -/
noncomputable def HandleCancellation.intersection_sq_one {n : Nat} (c : HandleCancellation n) :
    Path (c.intersectionNumber * c.intersectionNumber) 1 :=
  Path.stepChain (mul_self_eq_one_iff.2 c.intersection_unit)

/-- Three intersection points with signs +, + and - also have the signed count 1, so the number
alone doesn't say that the spheres meet in one point. -/
theorem three_points_unit : signedCount [true, true, false] = 1 := rfl

/-- Cancelling a pair keeps the Euler characteristic. -/
theorem cancel_euler {n : Nat} (c : HandleCancellation n) (l : List (RichHandle n)) :
    euler (c.lowerHandle :: c.upperHandle :: l) = euler l := by
  simp only [euler, List.map_cons, List.sum_cons]
  rw [c.consecutive.toEq, pow_succ]
  ring

/-- Removing a single handle changes it. -/
theorem remove_one_euler {n : Nat} (h : RichHandle n) (l : List (RichHandle n)) :
    euler (h :: l) ≠ euler l := by
  intro he
  simp only [euler, List.map_cons, List.sum_cons] at he
  have h1 : ((-1 : Int)) ^ h.index = 0 := by linarith
  exact pow_ne_zero _ (by decide) h1

/-- Trading a handle for one of index two higher. -/
structure HandleTrading (n : Nat) where
  /-- The handle that is removed. -/
  original : RichHandle n
  /-- The handle that takes its place. -/
  replacement : RichHandle n
  /-- The index goes up by two. -/
  index_shift : Path replacement.index (original.index + 2)

/-- Trading keeps the Euler characteristic. -/
theorem trade_euler {n : Nat} (t : HandleTrading n) (l : List (RichHandle n)) :
    euler (t.replacement :: l) = euler (t.original :: l) := by
  simp only [euler, List.map_cons, List.sum_cons]
  rw [t.index_shift.toEq, pow_add]
  ring

/-! ## Kirby Diagrams -/

/-- The linking matrix of a framed link, with the framings on the diagonal.  It doesn't
determine the link: the unknot and the trefoil with framing 1 have the same matrix, but
their boundaries are different. -/
structure KirbyDiagram where
  /-- The components. -/
  components : Type
  /-- There are finitely many. -/
  fintype : Fintype components
  /-- Equality of components is decidable. -/
  decEq : DecidableEq components
  /-- The linking matrix. -/
  linking : Matrix components components Int
  /-- It is symmetric. -/
  symm : Path linking.transpose linking

instance (K : KirbyDiagram) : Fintype K.components := K.fintype

instance (K : KirbyDiagram) : DecidableEq K.components := K.decEq

/-- The determinant of the linking matrix.  Its absolute value is the order of the first
homology of the boundary, or 0 if that is infinite. -/
def KirbyDiagram.det (K : KirbyDiagram) : Int :=
  K.linking.det

/-- The effect of the second Kirby move on the linking matrix: the component `i` slides
over the component `j`. -/
noncomputable def KirbyDiagram.slide (K : KirbyDiagram) (i j : K.components) :
    KirbyDiagram where
  components := K.components
  fintype := K.fintype
  decEq := K.decEq
  linking := Matrix.transvection i j 1 * K.linking * (Matrix.transvection i j 1).transpose
  symm := Path.stepChain (by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, K.symm.toEq,
      Matrix.mul_assoc])

/-- A slide keeps the determinant. -/
noncomputable def KirbyDiagram.slide_det (K : KirbyDiagram) (i j : K.components)
    (h : i ≠ j) : Path (K.slide i j).det K.det :=
  Path.stepChain (by
    show (Matrix.transvection i j 1 * K.linking *
      (Matrix.transvection i j 1).transpose).det = K.linking.det
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_transvection_of_ne i j h, one_mul, mul_one])

/-- The effect of the first Kirby move on the linking matrix: a separate unknot with
framing `e` is added. -/
noncomputable def KirbyDiagram.blowUp (K : KirbyDiagram) (e : Int) : KirbyDiagram where
  components := K.components ⊕ Unit
  fintype := inferInstance
  decEq := inferInstance
  linking := Matrix.fromBlocks K.linking 0 0 (Matrix.of (fun _ _ => e))
  symm := Path.stepChain (by
    rw [Matrix.fromBlocks_transpose, K.symm.toEq]
    rfl)

/-- It multiplies the determinant by the framing. -/
noncomputable def KirbyDiagram.blowUp_det (K : KirbyDiagram) (e : Int) :
    Path (K.blowUp e).det (K.det * e) :=
  Path.stepChain (by
    show (Matrix.fromBlocks K.linking 0 0 (Matrix.of (fun (_ _ : Unit) => e))).det = _
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique (n := Unit)]
    rfl)

/-- The effect of the Kirby moves on linking matrices. -/
inductive HandleStep : KirbyDiagram → KirbyDiagram → Prop
  /-- A handle slide. -/
  | slide (K : KirbyDiagram) (i j : K.components) (h : i ≠ j) : HandleStep K (K.slide i j)
  /-- A blow-up with framing 1 or -1. -/
  | blowUp (K : KirbyDiagram) (e : Int) (h : e * e = 1) : HandleStep K (K.blowUp e)

/-- Linking matrices that are related by the effect of Kirby moves.  Framed links that are
related by Kirby moves have equivalent matrices.  The converse is false, so an equivalence
says nothing about the boundaries being the same.  It is only used as an obstruction. -/
inductive KirbyEquivalent : KirbyDiagram → KirbyDiagram → Prop
  /-- Reflexivity. -/
  | refl (K : KirbyDiagram) : KirbyEquivalent K K
  /-- A move forwards. -/
  | forward {K L M : KirbyDiagram} : KirbyEquivalent K L → HandleStep L M → KirbyEquivalent K M
  /-- A move backwards. -/
  | backward {K L M : KirbyDiagram} : KirbyEquivalent K L → HandleStep M L → KirbyEquivalent K M

/-- A move keeps the absolute value of the determinant. -/
theorem HandleStep.det_natAbs {K L : KirbyDiagram} (s : HandleStep K L) :
    L.det.natAbs = K.det.natAbs := by
  cases s with
  | slide i j h => rw [(K.slide_det i j h).toEq]
  | blowUp e h =>
      rw [(K.blowUp_det e).toEq, Int.natAbs_mul]
      rcases mul_self_eq_one_iff.1 h with rfl | rfl <;> simp

/-- So equivalent matrices have determinants with the same absolute value: the first
homology groups of the boundaries have the same order. -/
theorem KirbyEquivalent.det_natAbs {K L : KirbyDiagram} (h : KirbyEquivalent K L) :
    L.det.natAbs = K.det.natAbs := by
  induction h with
  | refl => rfl
  | forward _ s ih => rw [s.det_natAbs, ih]
  | backward _ s ih => rw [← s.det_natAbs, ih]

/-- The linking matrix of the unknot with framing `n`. -/
noncomputable def unknot (n : Int) : KirbyDiagram where
  components := Unit
  fintype := inferInstance
  decEq := inferInstance
  linking := Matrix.of (fun _ _ => n)
  symm := Path.stepChain rfl

/-- Its determinant is the framing. -/
theorem unknot_det (n : Int) : (unknot n).det = n := by
  show (Matrix.of (fun (_ _ : Unit) => n)).det = n
  rw [Matrix.det_unique]
  rfl

/-- Unknots whose framings have different absolute values are not related by Kirby
moves. -/
theorem unknot_not_equivalent (m n : Int) (h : m.natAbs ≠ n.natAbs) :
    ¬ KirbyEquivalent (unknot m) (unknot n) := by
  intro he
  have h1 := he.det_natAbs
  rw [unknot_det, unknot_det] at h1
  exact h h1.symm

/-- The empty diagram, whose boundary is the sphere. -/
noncomputable def emptyDiagram : KirbyDiagram where
  components := Empty
  fintype := inferInstance
  decEq := inferInstance
  linking := Matrix.of (fun _ _ => 0)
  symm := Path.stepChain rfl

/-- If an unknot can be removed by Kirby moves, its framing is 1 or -1. -/
theorem framing_of_removable (n : Int) (h : KirbyEquivalent emptyDiagram (unknot n)) :
    n = 1 ∨ n = -1 := by
  have h1 := h.det_natAbs
  have h2 : emptyDiagram.det = 1 := Matrix.det_isEmpty (n := Empty)
  rw [unknot_det, h2] at h1
  have h3 : n.natAbs = 1 := h1
  omega

/-! ## Two components -/

/-- The link with framings `n₁, n₂` and linking number `l`. -/
def twoComponents (n₁ n₂ l : Int) : Matrix (Fin 2) (Fin 2) Int :=
  Matrix.of (fun i j => if i = j then (if i = 0 then n₁ else n₂) else l)

/-- Sliding the first component over the second one: the framing becomes
`n₁ + n₂ + 2 l`, and the linking number `l + n₂`. -/
theorem slide_two_components (n₁ n₂ l : Int) :
    Matrix.transvection (0 : Fin 2) 1 1 * twoComponents n₁ n₂ l *
        (Matrix.transvection (0 : Fin 2) 1 1).transpose =
      twoComponents (n₁ + n₂ + 2 * l) n₂ (l + n₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection, twoComponents,
      Matrix.single, Matrix.one_apply, Function.swap]; ring

/-- Without the term `2 l` the determinant would change. -/
theorem slide_needs_linking_term :
    (twoComponents (0 + 1) 1 (1 + 1)).det ≠ (twoComponents 0 1 1).det := by
  decide

end HandleBody
end Topology
end Path
end ComputationalPaths
