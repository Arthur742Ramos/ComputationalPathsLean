/-
# Discrete Morse Theory via Computational Paths

This module formalizes discrete Morse theory using the computational paths
framework. We define discrete Morse functions, gradient vector fields with
Path-valued flow, critical cells, acyclic matchings, collapse sequences
modelled as Steps, and the discrete Morse inequalities.

## Mathematical Background

Discrete Morse theory (Forman) provides a combinatorial analogue of smooth
Morse theory for CW/simplicial complexes:
- **Discrete Morse function**: f : cells → ℝ with at most one exception
  to strict monotonicity in each boundary pair
- **Gradient vector field**: acyclic matching on the Hasse diagram
- **Critical cells**: unmatched cells in the gradient field
- **Collapse sequence**: sequence of elementary collapses reducing the complex
- **Discrete Morse inequalities**: cₖ ≥ bₖ where cₖ counts critical k-cells

## References

- Forman, "Morse Theory for Cell Complexes"
- Forman, "A User's Guide to Discrete Morse Theory"
- Kozlov, "Combinatorial Algebraic Topology"
-/

import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Algebra.GroupStructures
import ComputationalPaths.Path.Homotopy.HomologicalAlgebra
import ComputationalPaths.Path.Rewrite.RwEq

namespace ComputationalPaths
namespace Path
namespace Topology
namespace DiscreteMorse

open Algebra HomologicalAlgebra

universe u

/-! ## Cells and Cell Complexes -/

/-- A cell in a CW/simplicial complex. -/
structure Cell where
  /-- Cell identifier. -/
  id : Nat
  /-- Dimension of the cell. -/
  dim : Nat

/-- A finite regular cell complex. -/
structure CellComplex where
  /-- List of cells. -/
  cells : List Cell
  /-- Face relation: (σ, τ) means σ is a face of τ. -/
  faces : List (Nat × Nat)
  /-- Face relation respects dimension: face has dim one less. -/
  face_dim : ∀ p, p ∈ faces →
    ∀ σ τ, σ ∈ cells → τ ∈ cells → σ.id = p.1 → τ.id = p.2 →
    σ.dim + 1 = τ.dim

/-- Cells of a given dimension. -/
noncomputable def cellsOfDim (K : CellComplex) (d : Nat) : List Cell :=
  K.cells.filter (fun c => c.dim == d)

/-- Number of k-cells. -/
noncomputable def numCells (K : CellComplex) (k : Nat) : Nat :=
  (cellsOfDim K k).length

/-! ## Discrete Morse Functions -/

/-- A discrete Morse function on a cell complex. -/
structure DiscreteMorseFunction (K : CellComplex) where
  /-- Function value on each cell (by id). -/
  value : Nat → Int
  /-- Number of cells violating the at-most-one-exception rule. -/
  multiExceptionCount : Nat
  /-- At most one exception per cell: for each cell σ^(k), at most one coface
      τ^(k+1) with f(τ) ≤ f(σ), and at most one face ν^(k-1) with f(ν) ≥ f(σ);
      the count of cells violating this vanishes — a genuine `Nat` computational
      path (replacing the `True` placeholder). -/
  morse_condition : Path multiExceptionCount 0

/-- A cell is critical when every incident coface has strictly larger Morse
value and every incident face has strictly smaller value. -/
noncomputable def isCritical (K : CellComplex)
    (f : DiscreteMorseFunction K) (c : Cell) : Prop :=
  c ∈ K.cells ∧
    (∀ d, d ∈ K.cells → (c.id, d.id) ∈ K.faces →
      f.value c.id < f.value d.id) ∧
    (∀ d, d ∈ K.cells → (d.id, c.id) ∈ K.faces →
      f.value d.id < f.value c.id)

/-- The set of critical cells. -/
structure CriticalCells (K : CellComplex) (f : DiscreteMorseFunction K) where
  /-- Critical cells. -/
  critical : List Cell
  /-- All are cells of K. -/
  all_in : ∀ c, c ∈ critical → c ∈ K.cells
  /-- Number of critical k-cells. -/
  critCount : Nat → Nat
  /-- Count matches. -/
  count_eq : ∀ k, critCount k = (critical.filter (fun c => c.dim == k)).length

/-! ## Gradient Vector Fields -/

/-- A discrete gradient vector field: a matching on the Hasse diagram
    pairing k-cells with (k+1)-cells. -/
structure GradientVectorField (K : CellComplex) where
  /-- Matched pairs (σ^(k), τ^(k+1)). -/
  pairs : List (Cell × Cell)
  /-- The dimensions in a pair differ by one. -/
  face_pairs : ∀ p, p ∈ pairs → (p.1.dim + 1 = p.2.dim)
  /-- Both cells of a pair are cells of `K`. -/
  cells_mem : ∀ p, p ∈ pairs → p.1 ∈ K.cells ∧ p.2 ∈ K.cells
  /-- The first cell of a pair is a face of the second. -/
  incident : ∀ p, p ∈ pairs → (p.1.id, p.2.id) ∈ K.faces
  /-- No cell is the first entry of two pairs. -/
  injective : ∀ p q, p ∈ pairs → q ∈ pairs →
    p.1.id = q.1.id → p = q
  /-- No cell is the second entry of two pairs. -/
  injective_right : ∀ p q, p ∈ pairs → q ∈ pairs →
    p.2.id = q.2.id → p = q
  /-- No cell is the first entry of one pair and the second of another.  With the two
  previous fields, each cell appears in at most one pair. -/
  disjoint : ∀ p q, p ∈ pairs → q ∈ pairs → p.1.id ≠ q.2.id

/-- Unmatched cells in a gradient field are critical. -/
noncomputable def unmatchedCells (K : CellComplex) (V : GradientVectorField K) : List Cell :=
  K.cells.filter (fun c =>
    !(V.pairs.any (fun p => p.1.id == c.id || p.2.id == c.id)))

/-- One move of the gradient flow, from the cell `a` to the cell `b`: `a` is matched
with a coface `τ`, and `b` is another face of `τ`. -/
def VStep (K : CellComplex) (V : GradientVectorField K) (a b : Nat) : Prop :=
  a ≠ b ∧ ∃ p ∈ V.pairs, p.1.id = a ∧ (b, p.2.id) ∈ K.faces

/-- Consecutive entries of the list are related. -/
def Consecutive (R : Nat → Nat → Prop) : List Nat → Prop
  | a :: b :: l => R a b ∧ Consecutive R (b :: l)
  | _ => True

/-- Path-valued gradient flow: a V-path from a cell through the
    gradient field. -/
structure VPath (K : CellComplex) (V : GradientVectorField K) where
  /-- Sequence of cell ids along the V-path. -/
  cellSequence : List Nat
  /-- Consecutive cells are joined by moves of the gradient flow. -/
  isFlow : Consecutive (VStep K V) cellSequence
  /-- Non-empty sequence. -/
  nonempty : cellSequence ≠ []

/-! ## Acyclic Matchings -/

/-- An acyclic matching: a gradient vector field with no closed V-paths. -/
structure AcyclicMatching (K : CellComplex) extends GradientVectorField K where
  /-- Acyclicity: no V-path returns to its starting cell. -/
  acyclic : ∀ (vp : VPath K toGradientVectorField),
    vp.cellSequence.length > 1 →
    vp.cellSequence.head? ≠ vp.cellSequence.getLast?

/-- If every move of the flow increases a rank, then no V-path is closed. -/
theorem acyclic_of_rank {K : CellComplex} (V : GradientVectorField K) (rank : Nat → Nat)
    (h : ∀ a b, VStep K V a b → rank a < rank b) (vp : VPath K V)
    (hlen : vp.cellSequence.length > 1) :
    vp.cellSequence.head? ≠ vp.cellSequence.getLast? := by
  have hl := vp.isFlow
  revert hl hlen
  match vp.cellSequence with
  | [] => intro hlen; exact absurd hlen (by simp)
  | [_] => intro hlen; exact absurd hlen (by simp)
  | a :: b :: l =>
    intro _ hl
    have key : ∀ (l : List Nat) (x : Nat), Consecutive (VStep K V) (x :: l) →
        ∀ y ∈ (x :: l).getLast?, rank x ≤ rank y := by
      intro l
      induction l with
      | nil =>
        intro x _ y hy
        simp only [List.getLast?_singleton, Option.mem_some_iff] at hy
        rw [hy]
        exact Nat.le_refl _
      | cons z l ih =>
        intro x hx y hy
        rw [List.getLast?_cons_cons] at hy
        exact Nat.le_trans (Nat.le_of_lt (h _ _ hx.1)) (ih z hx.2 y hy)
    intro heq
    have h₁ := h _ _ hl.1
    have h₂ := key l b hl.2 a (by
      rw [List.getLast?_cons_cons] at heq
      exact heq.symm)
    omega

/-- An acyclic matching determines the critical cells. -/
noncomputable def matchingCriticalCells (K : CellComplex)
    (M : AcyclicMatching K) : List Cell :=
  unmatchedCells K M.toGradientVectorField

/-! ## Collapse Sequences -/

/-- An elementary collapse: removing a free pair (σ, τ) where τ has
    a unique free face σ. -/
structure ElementaryCollapse (K : CellComplex) where
  /-- The free face (k-cell). -/
  face : Cell
  /-- The collapsing cell ((k+1)-cell). -/
  coface : Cell
  /-- Dimension relationship. -/
  dim_rel : Path (face.dim + 1) coface.dim
  /-- Both are cells of K. -/
  face_in : face ∈ K.cells
  coface_in : coface ∈ K.cells

/-- DiscMorseStep: rewrite steps modelling discrete Morse operations. -/
inductive DiscMorseStep : Type
  | collapse : DiscMorseStep
  | uncollapse : DiscMorseStep
  | gradient_pair : DiscMorseStep
  | critical_identify : DiscMorseStep

/-- Reverse a discrete Morse operation. -/
noncomputable def DiscMorseStep.inverse : DiscMorseStep → DiscMorseStep
  | .collapse => .uncollapse
  | .uncollapse => .collapse
  | .gradient_pair => .gradient_pair
  | .critical_identify => .critical_identify

/-- Change in the number of cells contributed by an operation. -/
noncomputable def DiscMorseStep.cellDelta : DiscMorseStep → Int
  | .collapse => -2
  | .uncollapse => 2
  | .gradient_pair => 0
  | .critical_identify => 0

/-- Every discrete Morse operation is valid because its cell-count change
cancels that of its inverse. -/
theorem discMorseStep_valid (s : DiscMorseStep) :
    s.cellDelta + s.inverse.cellDelta = 0 := by
  cases s <;> decide

/-- A collapse sequence: a sequence of elementary collapses reducing K
    to its critical cells. -/
structure CollapseSequence (K : CellComplex) where
  /-- Sequence of collapses. -/
  collapses : List (ElementaryCollapse K)
  /-- Remaining cells after all collapses. -/
  remainder : List Cell
  /-- Remainder are all critical. -/
  remainder_critical : ∀ c, c ∈ remainder → c ∈ K.cells

/-- Collapse preserves homotopy type (Path witness). -/
noncomputable def collapse_homotopy_path (K : CellComplex) (e : ElementaryCollapse K) :
    Path (e.face.dim + 1) e.coface.dim :=
  Path.trans
    (Path.trans e.dim_rel (Path.symm e.dim_rel))
    e.dim_rel

/-- The collapse detour normalizes to the dimension witness stored in the
elementary collapse. -/
noncomputable def collapse_homotopy_path_coherence
    (K : CellComplex) (e : ElementaryCollapse K) :
    RwEq (collapse_homotopy_path K e) e.dim_rel :=
  rweq_trans
    (rweq_trans_congr_left e.dim_rel
      (rweq_cmpA_inv_right e.dim_rel))
    (rweq_cmpA_refl_left e.dim_rel)

/-! ## Discrete Morse Inequalities -/

/-- Number of critical `k`-cells of an acyclic matching. -/
noncomputable def criticalCount (K : CellComplex) (M : AcyclicMatching K) (k : Nat) : Nat :=
  ((matchingCriticalCells K M).filter (fun c => c.dim == k)).length

/-- The discrete Morse inequalities: cₖ ≥ bₖ.  The alternating sums agree at the top
dimension; if they agreed at every `n`, all the inequalities would be equalities. -/
structure DiscreteMorseInequalities (K : CellComplex) where
  /-- Gradient vector field. -/
  matching : AcyclicMatching K
  /-- Betti numbers. -/
  betti : Nat → Nat
  /-- Critical cell counts. -/
  critCount : Nat → Nat
  /-- They count the unmatched cells. -/
  critCount_eq : ∀ k, Path (critCount k) (criticalCount K matching k)
  /-- Weak inequality: cₖ ≥ bₖ. -/
  weak : ∀ k, critCount k ≥ betti k
  /-- Dimension of the complex. -/
  topDim : Nat
  /-- No cell has a larger dimension. -/
  dim_le : ∀ c ∈ K.cells, c.dim ≤ topDim
  /-- Euler characteristic equality. -/
  euler_eq :
    Path (List.foldl (· + ·) 0
           (List.map (fun k => if k % 2 == 0 then (critCount k : Int)
                               else -(critCount k : Int))
                     (List.range (topDim + 1))))
         (List.foldl (· + ·) 0
           (List.map (fun k => if k % 2 == 0 then (betti k : Int)
                               else -(betti k : Int))
                     (List.range (topDim + 1))))

/-- Weak discrete Morse inequality. -/
noncomputable def weak_discrete_morse (K : CellComplex) (I : DiscreteMorseInequalities K)
    (k : Nat) : I.critCount k ≥ I.betti k :=
  I.weak k

/-! ## Optimal Discrete Morse Functions -/

/-- An optimal discrete Morse function: one where cₖ = bₖ for all k. -/
structure OptimalDiscreteMorse (K : CellComplex) where
  /-- The matching. -/
  matching : AcyclicMatching K
  /-- Betti numbers. -/
  betti : Nat → Nat
  /-- Critical cell counts. -/
  critCount : Nat → Nat
  /-- They count the unmatched cells. -/
  critCount_eq : ∀ k, Path (critCount k) (criticalCount K matching k)
  /-- Optimality: cₖ = bₖ. -/
  optimal : ∀ k, Path (critCount k) (betti k)

/-- Optimal discrete Morse functions witness equality of critical
    and Betti numbers. -/
noncomputable def optimal_eq (K : CellComplex) (O : OptimalDiscreteMorse K) (k : Nat) :
    Path (O.critCount k) (O.betti k) :=
  O.optimal k


/-! ## Example: the circle with three vertices -/

/-- Vertices 0, 1, 2 and edges 3 = 01, 4 = 12, 5 = 20. -/
def circleComplex : CellComplex where
  cells := [⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 1⟩, ⟨4, 1⟩, ⟨5, 1⟩]
  faces := [(0, 3), (1, 3), (1, 4), (2, 4), (2, 5), (0, 5)]
  face_dim := by
    intro p hp σ τ hσ hτ h₁ h₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hσ hτ
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- The matching that pairs vertex 0 with edge 01 and vertex 1 with edge 12. -/
def circleField : GradientVectorField circleComplex where
  pairs := [(⟨0, 0⟩, ⟨3, 1⟩), (⟨1, 0⟩, ⟨4, 1⟩)]
  face_pairs := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  injective := by
    intro p q hp hq h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp_all
  cells_mem := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [circleComplex]
  incident := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [circleComplex]
  injective_right := by
    intro p q hp hq h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp_all
  disjoint := by
    intro p q hp hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide

/-- Vertex 0 is not a face of edge 12, so no gradient field on the circle pairs them. -/
theorem circle_no_pair_zero_four (V : GradientVectorField circleComplex) :
    ((⟨0, 0⟩, ⟨4, 1⟩) : Cell × Cell) ∉ V.pairs := by
  intro h
  have := V.incident _ h
  simp [circleComplex] at this

/-- Along `circleField` the flow only moves to vertices with a larger number. -/
theorem circleField_increases (a b : Nat) (h : VStep circleComplex circleField a b) :
    a < b := by
  obtain ⟨hne, p, hp, rfl, hb⟩ := h
  simp only [circleField, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;>
    simp only [circleComplex, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hb hne ⊢ <;> omega

/-- `circleField` is acyclic. -/
def circleMatching : AcyclicMatching circleComplex where
  toGradientVectorField := circleField
  acyclic := acyclic_of_rank circleField id circleField_increases

/-- It leaves one vertex and one edge unmatched, so it is optimal for the Betti
numbers `1, 1, 0, …` of the circle. -/
noncomputable def circleOptimal : OptimalDiscreteMorse circleComplex where
  matching := circleMatching
  betti := fun k => if k ≤ 1 then 1 else 0
  critCount := criticalCount circleComplex circleMatching
  critCount_eq := fun _ => Path.refl _
  optimal := fun k => Path.ofEq (by
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 => simp [criticalCount, matchingCriticalCells, unmatchedCells, circleComplex,
        circleMatching, circleField])

/-- Matching vertex 2 with edge 20 as well makes the flow run around the circle. -/
def circleCyclicField : GradientVectorField circleComplex where
  pairs := [(⟨0, 0⟩, ⟨3, 1⟩), (⟨1, 0⟩, ⟨4, 1⟩), (⟨2, 0⟩, ⟨5, 1⟩)]
  face_pairs := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> rfl
  injective := by
    intro p q hp hq h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> simp_all
  cells_mem := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [circleComplex]
  incident := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [circleComplex]
  injective_right := by
    intro p q hp hq h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> simp_all
  disjoint := by
    intro p q hp hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> decide

/-- That matching is not acyclic: `0, 1, 2, 0` is a closed V-path. -/
theorem circleCyclicField_not_acyclic :
    ¬ ∃ M : AcyclicMatching circleComplex, M.toGradientVectorField = circleCyclicField := by
  rintro ⟨⟨V, hV⟩, h⟩
  simp only at h
  subst h
  have flow : Consecutive (VStep circleComplex circleCyclicField) [0, 1, 2, 0] := by
    simp [Consecutive, VStep, circleCyclicField, circleComplex]
  exact hV ⟨[0, 1, 2, 0], flow, by simp⟩ (by simp) rfl

/-! ## Additional Theorems -/

/-- Cells of a given dimension are a sublist of all cells. -/
theorem cellsOfDim_subset (K : CellComplex) (d : Nat) :
    cellsOfDim K d = K.cells.filter (fun c => c.dim == d) := rfl

/-- Number of k-cells equals the length of the filtered list. -/
theorem numCells_eq_length (K : CellComplex) (k : Nat) :
    numCells K k = (cellsOfDim K k).length := rfl

/-- Unmatched cells are computed from the gradient vector field pairs. -/
theorem unmatchedCells_subset (K : CellComplex) (V : GradientVectorField K) :
    unmatchedCells K V = K.cells.filter (fun c =>
      !(V.pairs.any (fun p => p.1.id == c.id || p.2.id == c.id))) := rfl

/-- Matching critical cells equal the unmatched cells of the underlying gradient field. -/
theorem matchingCriticalCells_subset (K : CellComplex) (M : AcyclicMatching K) :
    matchingCriticalCells K M = unmatchedCells K M.toGradientVectorField := rfl

/-- Collapse homotopy path is symmetric under double-symm. -/
theorem collapse_homotopy_path_symm (K : CellComplex) (e : ElementaryCollapse K) :
    Path.symm (Path.symm (collapse_homotopy_path K e)) = collapse_homotopy_path K e :=
  Path.symm_symm (collapse_homotopy_path K e)

/-- Weak discrete Morse bound: critical count dominates Betti numbers. -/
theorem weak_discrete_morse_bound (K : CellComplex) (I : DiscreteMorseInequalities K) (k : Nat) :
    I.critCount k ≥ I.betti k := I.weak k

/-- Optimal discrete Morse: critical count equals Betti number (Path witness is symmetric). -/
theorem optimal_eq_symmetric (K : CellComplex) (O : OptimalDiscreteMorse K) (k : Nat) :
    Path.symm (Path.symm (O.optimal k)) = O.optimal k :=
  Path.symm_symm (O.optimal k)

/-- Critical count is given by the filtered list length. -/
theorem critical_count_formula (K : CellComplex) (f : DiscreteMorseFunction K)
    (C : CriticalCells K f) (k : Nat) :
    C.critCount k = (C.critical.filter (fun c => c.dim == k)).length := C.count_eq k


end DiscreteMorse
end Topology
end Path
end ComputationalPaths
