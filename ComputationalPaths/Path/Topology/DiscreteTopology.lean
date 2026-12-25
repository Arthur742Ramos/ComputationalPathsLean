/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Discrete Morse Theory

This module formalizes the combinatorial part of Forman's discrete Morse theory
for complexes given by a list of cells and a face relation: discrete Morse
functions, gradient vector fields, V-paths, acyclic matchings, elementary
collapses and the Euler characteristic.  Homology and the discrete Morse
inequalities are not treated.

## Main results

- `acyclic_of_rank`: if every move of the flow increases a rank, no V-path is closed
- `circleMorse`, `circleMorse_isCritical`: a discrete Morse function on the circle
  whose critical cells are the unmatched cells of `circleMatching`
- `circleOptimal`: that matching has one critical vertex and one critical edge
- `circleCyclicField_not_acyclic`: a gradient field on the circle with a closed V-path
- `alternating_sum_criticalCount`: for a matching of a complex without repeated cell
  identifiers, the alternating sums of critical cells and of cells agree

## References

- Forman, "Morse Theory for Cell Complexes"
- Forman, "A User's Guide to Discrete Morse Theory"
- Kozlov, "Combinatorial Algebraic Topology"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace DiscreteMorse

/-! ## Cells and Cell Complexes -/

/-- A cell in a CW/simplicial complex. -/
structure Cell where
  /-- Cell identifier. -/
  id : Nat
  /-- Dimension of the cell. -/
  dim : Nat
  deriving DecidableEq

/-- A finite complex: a list of cells and a face relation on their identifiers.
Only the dimensions of faces are checked. -/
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

/-- A discrete Morse function: for each cell `c`, at most one coface has a value
not above that of `c`, and at most one face has a value not below it. -/
structure DiscreteMorseFunction (K : CellComplex) where
  /-- Function value on each cell (by id). -/
  value : Nat → Int
  /-- At most one exceptional coface. -/
  coface_unique : ∀ c ∈ K.cells, ∀ d ∈ K.cells, ∀ d' ∈ K.cells,
    (c.id, d.id) ∈ K.faces → (c.id, d'.id) ∈ K.faces →
    value d.id ≤ value c.id → value d'.id ≤ value c.id → d = d'
  /-- At most one exceptional face. -/
  face_unique : ∀ c ∈ K.cells, ∀ d ∈ K.cells, ∀ d' ∈ K.cells,
    (d.id, c.id) ∈ K.faces → (d'.id, c.id) ∈ K.faces →
    value c.id ≤ value d.id → value c.id ≤ value d'.id → d = d'

/-- A cell is critical when every incident coface has strictly larger Morse
value and every incident face has strictly smaller value. -/
noncomputable def isCritical (K : CellComplex)
    (f : DiscreteMorseFunction K) (c : Cell) : Prop :=
  c ∈ K.cells ∧
    (∀ d, d ∈ K.cells → (c.id, d.id) ∈ K.faces →
      f.value c.id < f.value d.id) ∧
    (∀ d, d ∈ K.cells → (d.id, c.id) ∈ K.faces →
      f.value d.id < f.value c.id)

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

/-- The cells that are in no pair. -/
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

/-- A V-path: a sequence of cells joined by moves of the gradient flow. -/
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

/-- The critical cells of an acyclic matching: the unmatched ones. -/
noncomputable def matchingCriticalCells (K : CellComplex)
    (M : AcyclicMatching K) : List Cell :=
  unmatchedCells K M.toGradientVectorField

/-! ## Elementary collapses -/

/-- An elementary collapse: a pair of a face and a cell such that the face has no
other coface and the cell is a face of nothing.  Every entry of `K.faces` counts,
including one whose other end is not among the cells, so on a face list with such
entries fewer pairs can be collapsed. -/
structure ElementaryCollapse (K : CellComplex) where
  /-- The free face (k-cell). -/
  face : Cell
  /-- The collapsing cell ((k+1)-cell). -/
  coface : Cell
  /-- Both are cells of K. -/
  face_in : face ∈ K.cells
  coface_in : coface ∈ K.cells
  /-- The first is a face of the second. -/
  incident : (face.id, coface.id) ∈ K.faces
  /-- It is a face of no other cell. -/
  free : ∀ x, (face.id, x) ∈ K.faces → x = coface.id
  /-- The second is a face of no cell. -/
  maximal : ∀ x, (coface.id, x) ∉ K.faces

/-- The dimensions in a collapse differ by one. -/
noncomputable def ElementaryCollapse.dim_eq {K : CellComplex} (e : ElementaryCollapse K) :
    Path (e.face.dim + 1) e.coface.dim :=
  Path.stepChain (K.face_dim _ e.incident _ _ e.face_in e.coface_in rfl rfl)

/-! ## Critical cells and the Euler characteristic -/

/-- Number of critical `k`-cells of an acyclic matching. -/
noncomputable def criticalCount (K : CellComplex) (M : AcyclicMatching K) (k : Nat) : Nat :=
  ((matchingCriticalCells K M).filter (fun c => c.dim == k)).length

/-- Counting cells dimension by dimension with alternating signs is the sum of the
signs of the cells. -/
private theorem alternating_sum_filter (l : List Cell) (n : Nat)
    (h : ∀ c ∈ l, c.dim < n) :
    (∑ k ∈ Finset.range n, (-1 : Int) ^ k * ((l.filter (fun c => c.dim == k)).length : Int))
      = (l.map (fun c => (-1 : Int) ^ c.dim)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha : a.dim ∈ Finset.range n := Finset.mem_range.mpr (h a List.mem_cons_self)
      have step : ∀ k, (-1 : Int) ^ k * (((a :: l).filter (fun c => c.dim == k)).length : Int)
          = (if a.dim = k then (-1 : Int) ^ k else 0)
            + (-1 : Int) ^ k * ((l.filter (fun c => c.dim == k)).length : Int) := by
        intro k
        by_cases hk : a.dim = k
        · simp [hk, mul_add, add_comm]
        · simp [hk]
      rw [Finset.sum_congr rfl (fun k _ => step k), Finset.sum_add_distrib,
        Finset.sum_ite_eq, if_pos ha, ih (fun c hc => h c (List.mem_cons_of_mem a hc)),
        List.map_cons, List.sum_cons]

/-- The signs of the unmatched cells have the same sum as the signs of all cells,
because the two cells of a pair cancel. -/
private theorem sum_sign_unmatched (K : CellComplex) (V : GradientVectorField K)
    (hK : (K.cells.map Cell.id).Nodup) :
    ((unmatchedCells K V).map (fun c => (-1 : Int) ^ c.dim)).sum
      = (K.cells.map (fun c => (-1 : Int) ^ c.dim)).sum := by
  have hnd : K.cells.Nodup := List.Nodup.of_map _ hK
  have hinj := List.inj_on_of_nodup_map hK
  unfold unmatchedCells
  rw [← List.sum_toFinset _ (hnd.filter _), ← List.sum_toFinset _ hnd, List.toFinset_filter,
    ← Finset.sum_filter_not_add_sum_filter K.cells.toFinset
      (fun c => V.pairs.any (fun p => p.1.id == c.id || p.2.id == c.id) = true)]
  have hfilter : K.cells.toFinset.filter
        (fun c => V.pairs.any (fun p => p.1.id == c.id || p.2.id == c.id) = true)
      = V.pairs.toFinset.image Prod.fst ∪ V.pairs.toFinset.image Prod.snd := by
    ext c
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_union, Finset.mem_image,
      List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hc, p, hp, h | h⟩
      · exact .inl ⟨p, hp, hinj (V.cells_mem p hp).1 hc h⟩
      · exact .inr ⟨p, hp, hinj (V.cells_mem p hp).2 hc h⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨(V.cells_mem p hp).1, p, hp, .inl rfl⟩
      · exact ⟨(V.cells_mem p hp).2, p, hp, .inr rfl⟩
  have hfst : Set.InjOn Prod.fst (V.pairs.toFinset : Set (Cell × Cell)) := by
    intro p hp q hq h
    exact V.injective p q (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq)
      (_root_.congrArg Cell.id h)
  have hsnd : Set.InjOn Prod.snd (V.pairs.toFinset : Set (Cell × Cell)) := by
    intro p hp q hq h
    exact V.injective_right p q (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq)
      (_root_.congrArg Cell.id h)
  have hdisj : Disjoint (V.pairs.toFinset.image Prod.fst)
      (V.pairs.toFinset.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨q, hq, h⟩ := Finset.mem_image.mp h2
    exact V.disjoint p q (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq)
      (_root_.congrArg Cell.id h).symm
  have hzero : (∑ c ∈ K.cells.toFinset.filter
      (fun c => V.pairs.any (fun p => p.1.id == c.id || p.2.id == c.id) = true),
      (-1 : Int) ^ c.dim) = 0 := by
    rw [hfilter, Finset.sum_union hdisj, Finset.sum_image hfst, Finset.sum_image hsnd,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun p hp => ?_)
    rw [← V.face_pairs p (List.mem_toFinset.mp hp), pow_succ]
    ring
  rw [hzero, add_zero]
  exact Finset.sum_congr (Finset.filter_congr (fun c _ => by simp)) (fun _ _ => rfl)

/-- The Euler characteristic of a complex without repeated identifiers can be computed
from the critical cells of any acyclic matching.  Here `n` is any bound above the
dimensions. -/
noncomputable def alternating_sum_criticalCount (K : CellComplex) (M : AcyclicMatching K)
    (hK : (K.cells.map Cell.id).Nodup) (n : Nat) (hn : ∀ c ∈ K.cells, c.dim < n) :
    Path (∑ k ∈ Finset.range n, (-1 : Int) ^ k * (criticalCount K M k : Int))
      (∑ k ∈ Finset.range n, (-1 : Int) ^ k * (numCells K k : Int)) :=
  Path.stepChain (by
    unfold criticalCount numCells cellsOfDim matchingCriticalCells
    rw [alternating_sum_filter (unmatchedCells K M.toGradientVectorField) n
        (fun c hc => hn c (List.mem_of_mem_filter hc)),
      alternating_sum_filter _ n hn, sum_sign_unmatched K _ hK])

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

/-- It leaves one vertex and one edge unmatched, as many as the Betti numbers
`1, 1, 0, …` of the circle. -/
noncomputable def circleOptimal (k : Nat) :
    Path (criticalCount circleComplex circleMatching k) (if k ≤ 1 then 1 else 0) :=
  Path.stepChain (by
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 => simp [criticalCount, matchingCriticalCells, unmatchedCells, circleComplex,
        circleMatching, circleField])

/-- A discrete Morse function on the circle with gradient field `circleField`: the
values on the vertices 0, 1, 2 are 4, 2, 0 and on the edges 01, 12, 20 are 3, 1, 5. -/
def circleMorse : DiscreteMorseFunction circleComplex where
  value := fun i => [4, 2, 0, 3, 1, 5].getD i 0
  coface_unique := by
    unfold circleComplex
    decide
  face_unique := by
    unfold circleComplex
    decide

/-- Its critical cells are the cells left unmatched: the vertex 2 and the edge 20. -/
theorem circleMorse_isCritical (c : Cell) :
    isCritical circleComplex circleMorse c ↔
      c ∈ matchingCriticalCells circleComplex circleMatching := by
  have hlist : matchingCriticalCells circleComplex circleMatching = [⟨2, 0⟩, ⟨5, 1⟩] := by
    simp [matchingCriticalCells, unmatchedCells, circleMatching, circleField, circleComplex]
  have hcells : ∀ c ∈ circleComplex.cells,
      isCritical circleComplex circleMorse c ↔ c ∈ ([⟨2, 0⟩, ⟨5, 1⟩] : List Cell) := by
    unfold isCritical circleComplex
    decide
  rw [hlist]
  constructor
  · exact fun h => (hcells c h.1).mp h
  · intro h
    refine (hcells c ?_).mpr h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [circleComplex]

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

end DiscreteMorse
end Topology
end Path
end ComputationalPaths
