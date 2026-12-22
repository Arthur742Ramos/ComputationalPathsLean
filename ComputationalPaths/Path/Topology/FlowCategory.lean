/-
# Flow Categories from Morse Theory via Computational Paths

This module formalizes the flow category associated to a Morse function,
using the computational paths framework. We define moduli spaces of gradient
trajectories, their composition via broken flow lines, the CW structure
derived from Morse data, and Floer-type continuation maps.

## Mathematical Background

Given a Morse-Smale function f on a closed manifold M:
- **Moduli space M(p,q)**: space of unparametrized gradient flow lines from
  p to q, with dim M(p,q) = index(p) - index(q) - 1
- **Compactification**: M̄(p,q) includes broken trajectories
- **Flow category**: objects = critical points, morphisms = M̄(p,q)
- **Composition**: gluing broken flow lines ∂M̄(p,q) = ∪_r M̄(p,r) × M̄(r,q)
- **CW decomposition**: the unstable manifolds give a CW structure
- **Continuation maps**: Morse functions f₀, f₁ connected by a homotopy
  induce chain maps between Morse complexes

## Main results

- `BrokenFlowLine.breakings_le`: a line breaks at most as often as the index allows
- `sphereComplex`: the complex of a function on the sphere with six critical points
- `unsigned_sphere_not_complex`: without signs the boundary doesn't square to zero
- `sphereContinuationInverse`: the complex is homotopy equivalent to the one of the
  height function
- `FloerComplex.boundary_action_le`: the action filters a Floer complex

## References

- Cohen-Jones-Segal, "Morse theory and classifying spaces"
- Schwarz, "Morse Homology"
- Salamon, "Lectures on Floer Homology"
-/

import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ComputationalPaths
namespace Path
namespace Topology
namespace FlowCategory

universe u v

/-! ## Morse-Smale Functions -/

/-- A Morse-Smale function on a closed manifold. -/
structure MorseSmaleFunction where
  /-- The underlying manifold type. -/
  manifold : Type u
  /-- The function value (as an integer height). -/
  value : manifold → Int
  /-- The list of critical points. -/
  critPts : List manifold
  /-- The Morse index of a point. -/
  morseIndex : manifold → Nat
  /-- The ambient dimension. -/
  dim : Nat
  /-- Morse index is bounded by the dimension. -/
  index_le : ∀ p, p ∈ critPts → morseIndex p ≤ dim

/-! ## Moduli Spaces of Trajectories -/

/-- The moduli space of gradient trajectories between two critical points. -/
structure ModuliSpace (f : MorseSmaleFunction.{u}) where
  /-- Source critical point. -/
  source : f.manifold
  /-- Target critical point. -/
  target : f.manifold
  /-- Source is critical. -/
  source_crit : source ∈ f.critPts
  /-- Target is critical. -/
  target_crit : target ∈ f.critPts
  /-- The type of unparametrized trajectories. -/
  carrier : Type v
  /-- The dimension of the moduli space. -/
  moduliDim : Nat
  /-- The dimension formula `dim = ind(source) - ind(target) - 1`. -/
  dim_eq : Path (f.morseIndex target + 1 + moduliDim) (f.morseIndex source)

/-- The index drops along a trajectory. -/
theorem ModuliSpace.index_lt {f : MorseSmaleFunction.{u}} (M : ModuliSpace.{u, v} f) :
    f.morseIndex M.target < f.morseIndex M.source := by
  have h := M.dim_eq.toEq
  omega

/-- The moduli space has dimension 0 exactly when the index drops by one. -/
theorem ModuliSpace.dim_zero_iff {f : MorseSmaleFunction.{u}} (M : ModuliSpace.{u, v} f) :
    M.moduliDim = 0 ↔ f.morseIndex M.source = f.morseIndex M.target + 1 := by
  have h := M.dim_eq.toEq
  omega

/-- A zero-dimensional moduli space, with its count. -/
structure ModuliZeroDim (f : MorseSmaleFunction.{u}) extends ModuliSpace.{u, v} f where
  /-- Index difference is one. -/
  index_diff_one : Path (f.morseIndex source) (f.morseIndex target + 1)
  /-- Signs of the trajectories. -/
  signs : List Bool

/-- The signed count of the trajectories. -/
def signedCount (l : List Bool) : Int :=
  (l.map (fun b => if b then 1 else -1)).sum

/-- The signed count has the parity of the number of trajectories. -/
theorem signedCount_parity (l : List Bool) : signedCount l % 2 = (l.length : Int) % 2 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      simp only [signedCount, List.map_cons, List.sum_cons, List.length_cons] at *
      push_cast
      cases b <;> simp <;> omega

/-! ## Broken Flow Lines and Compactification -/

/-- A broken flow line passes through intermediate critical points, and the index drops
at each of them. -/
structure BrokenFlowLine (f : MorseSmaleFunction.{u}) where
  /-- Source critical point. -/
  source : f.manifold
  /-- Target critical point. -/
  target : f.manifold
  /-- The intermediate critical points. -/
  intermediates : List f.manifold
  /-- They are critical. -/
  all_crit : ∀ q, q ∈ intermediates → q ∈ f.critPts
  /-- The index drops along the line. -/
  decreasing : ((source :: intermediates) ++ [target]).Pairwise
    (fun p q => f.morseIndex q < f.morseIndex p)

/-- A strictly decreasing list of numbers is no longer than its first entry allows. -/
theorem length_le_of_decreasing (l : List Nat) (a b : Nat)
    (h : ((a :: l) ++ [b]).Pairwise (fun x y => y < x)) : l.length + b + 1 ≤ a := by
  induction l generalizing a with
  | nil =>
      have h1 := (List.pairwise_cons.1 h).1 b (by simp)
      simp only [List.length_nil]
      omega
  | cons c l ih =>
      have h1 := List.pairwise_cons.1 h
      have h2 := h1.1 c (by simp)
      have h3 := ih c h1.2
      simp only [List.length_cons]
      omega

/-- The number of breakings is at most the dimension of the moduli space, which is the
index difference minus one. -/
theorem BrokenFlowLine.breakings_le {f : MorseSmaleFunction.{u}} (B : BrokenFlowLine f) :
    B.intermediates.length + f.morseIndex B.target + 1 ≤ f.morseIndex B.source := by
  have h := List.Pairwise.map (R := fun p q => f.morseIndex q < f.morseIndex p)
    (S := fun x y => y < x) f.morseIndex (fun _ _ h => h) B.decreasing
  rw [List.map_append, List.map_cons] at h
  have h1 := length_le_of_decreasing (B.intermediates.map f.morseIndex) _ _ h
  rwa [List.length_map] at h1

/-- The compactified moduli space: broken lines are added at the boundary. -/
structure CompactifiedModuli (f : MorseSmaleFunction.{u}) where
  /-- The open stratum. -/
  unbroken : ModuliSpace.{u, v} f
  /-- The broken flow lines. -/
  brokenStrata : List (BrokenFlowLine f)
  /-- They have the same source. -/
  source_eq : ∀ B, B ∈ brokenStrata → Path B.source unbroken.source
  /-- They have the same target. -/
  target_eq : ∀ B, B ∈ brokenStrata → Path B.target unbroken.target

/-- A line in the compactification breaks at most as often as the dimension allows. -/
theorem CompactifiedModuli.breakings_le_dim {f : MorseSmaleFunction.{u}}
    (C : CompactifiedModuli.{u, v} f) (B : BrokenFlowLine f) (hB : B ∈ C.brokenStrata) :
    B.intermediates.length ≤ C.unbroken.moduliDim := by
  have h := B.breakings_le
  rw [(C.source_eq B hB).toEq, (C.target_eq B hB).toEq] at h
  have h1 := C.unbroken.dim_eq.toEq
  omega

/-! ## Flow Category Structure -/

/-- The flow category: objects are critical points, morphisms are flow lines. -/
structure FlowCategoryData (f : MorseSmaleFunction.{u}) where
  /-- The objects. -/
  objects : List f.manifold
  /-- They are the critical points. -/
  obj_eq : Path objects f.critPts
  /-- The morphisms. -/
  morphisms : f.manifold → f.manifold → Type v
  /-- Constant flow lines. -/
  identity : ∀ p, morphisms p p

/-- Concatenation of flow lines. -/
structure FlowComposition (f : MorseSmaleFunction.{u}) (C : FlowCategoryData.{u, v} f) where
  /-- Composition. -/
  compose : ∀ p q r, C.morphisms p q → C.morphisms q r → C.morphisms p r
  /-- Associativity. -/
  assoc : ∀ p q r s (α : C.morphisms p q) (β : C.morphisms q r) (γ : C.morphisms r s),
    Path (compose p r s (compose p q r α β) γ) (compose p q s α (compose q r s β γ))
  /-- Left identity. -/
  left_id : ∀ p q (α : C.morphisms p q), Path (compose p p q (C.identity p) α) α
  /-- Right identity. -/
  right_id : ∀ p q (α : C.morphisms p q), Path (compose p q q α (C.identity q)) α

/-! ## The Morse complex -/

/-- A complex of free groups with a finite basis in each degree.  `boundary k i j` is the
coefficient of the `j`-th generator of degree `k` in the boundary of the `i`-th generator
of degree `k + 1`. -/
structure MorseComplex where
  /-- Number of generators in each degree. -/
  rank : Nat → Nat
  /-- Signed counts of flow lines. -/
  boundary : Nat → Nat → Nat → Int
  /-- The square of the boundary is zero. -/
  boundary_sq : ∀ k i j, i < rank (k + 2) → j < rank k →
    Path (∑ m ∈ Finset.range (rank (k + 1)), boundary (k + 1) i m * boundary k m j) 0

/-- The Morse complex of a function: there is a generator for each critical point. -/
structure MorseCWComplex (f : MorseSmaleFunction.{u}) extends MorseComplex where
  /-- The generators of degree `k` are the critical points of index `k`. -/
  count_eq : ∀ k, Path (rank k) (f.critPts.filter (fun p => f.morseIndex p == k)).length

/-- There are no generators above the dimension. -/
theorem MorseCWComplex.rank_above_dim {f : MorseSmaleFunction.{u}} (C : MorseCWComplex f)
    (k : Nat) (hk : f.dim < k) : C.rank k = 0 := by
  rw [(C.count_eq k).toEq, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro p hp h
  have h1 := f.index_le p hp
  have h2 : f.morseIndex p = k := by simpa using h
  omega

/-- A function on the sphere with two minima, two saddles and two maxima.  Its unstable
manifolds are the points, arcs and hemispheres of the usual cell structure. -/
def sphereFunction : MorseSmaleFunction.{0} where
  manifold := Nat
  value := fun p => (p : Int) / 2
  critPts := [0, 1, 2, 3, 4, 5]
  morseIndex := fun p => p / 2
  dim := 2
  index_le := by decide

/-- The signed counts on the sphere: opposite signs at the two ends of an arc, and at the
two arcs on the boundary of a hemisphere. -/
def sphereSign (k i j : Nat) : Int :=
  if k = 0 then (if j = 0 then -1 else 1)
  else if k = 1 then (if i = j then 1 else -1)
  else 0

/-- Number of cells of the sphere in each degree. -/
def sphereRank (k : Nat) : Nat :=
  if k < 3 then 2 else 0

/-- The Morse complex of the sphere. -/
noncomputable def sphereComplex : MorseCWComplex sphereFunction where
  rank := sphereRank
  boundary := sphereSign
  boundary_sq := fun k i j hi hj => Path.stepChain (by
    have hk : k = 0 := by
      by_contra h
      have h1 : sphereRank (k + 2) = 0 := if_neg (by omega)
      omega
    subst hk
    have hi' : i < 2 := hi
    have hj' : j < 2 := hj
    interval_cases i <;> interval_cases j <;> decide)
  count_eq := fun k => Path.stepChain (by
    by_cases h : k < 3
    · interval_cases k <;> decide
    · have h1 : sphereRank k = 0 := if_neg h
      rw [h1]
      symm
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp hpk
      have h2 := sphereFunction.index_le p hp
      have h3 : sphereFunction.morseIndex p = k := by simpa using hpk
      have h4 : sphereFunction.dim = 2 := rfl
      omega)

/-- Without the signs the counts don't give a complex: there are two broken lines from a
maximum to a minimum. -/
theorem unsigned_sphere_not_complex :
    ¬ ∃ C : MorseComplex, C.rank = sphereRank ∧
        ∀ k i j, C.boundary k i j = |sphereSign k i j| := by
  rintro ⟨C, hr, hb⟩
  have h := (C.boundary_sq 0 0 0 (by rw [hr]; decide) (by rw [hr]; decide)).toEq
  simp only [hb, hr] at h
  revert h
  decide

/-- The Euler characteristic up to degree `n`. -/
def eulerUpTo (C : MorseComplex) (n : Nat) : Int :=
  ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (C.rank k : Int)

/-- The sphere has Euler characteristic 2. -/
theorem sphere_euler : eulerUpTo sphereComplex.toMorseComplex 2 = 2 := by
  have h : ∀ k, sphereComplex.toMorseComplex.rank k = sphereRank k := fun _ => rfl
  simp only [eulerUpTo, h]
  decide

/-! ## Continuation Maps -/

/-- A continuation map between two Morse complexes: a chain map. -/
structure ContinuationData (C D : MorseComplex) where
  /-- The matrix in each degree. -/
  chainMap : Nat → Nat → Nat → Int
  /-- It commutes with the boundaries. -/
  comm : ∀ k i j, i < C.rank (k + 1) → j < D.rank k →
    Path (∑ m ∈ Finset.range (D.rank (k + 1)), chainMap (k + 1) i m * D.boundary k m j)
      (∑ m ∈ Finset.range (C.rank k), C.boundary k i m * chainMap k m j)

/-- The matrix product of two continuation maps. -/
def composeMatrix (n : Nat) (a b : Nat → Nat → Int) (i j : Nat) : Int :=
  ∑ m ∈ Finset.range n, a i m * b m j

/-- The matrix product is associative. -/
theorem composeMatrix_assoc (n p : Nat) (a b c : Nat → Nat → Int) (i j : Nat) :
    composeMatrix p (composeMatrix n a b) c i j =
      composeMatrix n a (composeMatrix p b c) i j := by
  simp only [composeMatrix, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _))

/-- The composite of two continuation maps is a continuation map. -/
noncomputable def ContinuationData.comp {C D E : MorseComplex}
    (Φ : ContinuationData C D) (Ψ : ContinuationData D E) : ContinuationData C E where
  chainMap := fun k => composeMatrix (D.rank k) (Φ.chainMap k) (Ψ.chainMap k)
  comm := fun k i j hi hj => Path.stepChain (by
    have h1 : ∀ m ∈ Finset.range (D.rank (k + 1)),
        Φ.chainMap (k + 1) i m * composeMatrix (E.rank (k + 1)) (Ψ.chainMap (k + 1))
            (E.boundary k) m j =
          Φ.chainMap (k + 1) i m * composeMatrix (D.rank k) (D.boundary k)
            (Ψ.chainMap k) m j := by
      intro m hm
      exact _root_.congrArg _ (Ψ.comm k m j (Finset.mem_range.1 hm) hj).toEq
    have h2 : ∀ m ∈ Finset.range (D.rank k),
        composeMatrix (D.rank (k + 1)) (Φ.chainMap (k + 1)) (D.boundary k) i m *
            Ψ.chainMap k m j =
          composeMatrix (C.rank k) (C.boundary k) (Φ.chainMap k) i m * Ψ.chainMap k m j := by
      intro m hm
      exact _root_.congrArg (· * _) (Φ.comm k i m hi (Finset.mem_range.1 hm)).toEq
    have e1 := composeMatrix_assoc (D.rank (k + 1)) (E.rank (k + 1)) (Φ.chainMap (k + 1))
      (Ψ.chainMap (k + 1)) (E.boundary k) i j
    have e2 := composeMatrix_assoc (D.rank (k + 1)) (D.rank k) (Φ.chainMap (k + 1))
      (D.boundary k) (Ψ.chainMap k) i j
    have e3 := composeMatrix_assoc (C.rank k) (D.rank k) (C.boundary k)
      (Φ.chainMap k) (Ψ.chainMap k) i j
    exact e1.trans ((Finset.sum_congr rfl h1).trans (e2.symm.trans
      ((Finset.sum_congr rfl h2).trans e3))))

/-- A homotopy inverse of a continuation map. -/
structure ContinuationInverse {C D : MorseComplex} (Φ : ContinuationData C D) where
  /-- The map in the other direction. -/
  reverse : ContinuationData D C
  /-- The homotopy: `h k` raises the degree `k` by one. -/
  homotopy : Nat → Nat → Nat → Int
  /-- On `D` the composite is the identity. -/
  right_inv : ∀ k i j, i < D.rank k → j < D.rank k →
    Path ((reverse.comp Φ).chainMap k i j) (if i = j then 1 else 0)
  /-- In degree 0 the other composite is homotopic to the identity. -/
  homotopy_zero : ∀ i j, i < C.rank 0 → j < C.rank 0 →
    Path ((Φ.comp reverse).chainMap 0 i j - (if i = j then 1 else 0))
      (composeMatrix (C.rank 1) (homotopy 0) (C.boundary 0) i j)
  /-- In higher degrees too. -/
  homotopy_succ : ∀ k i j, i < C.rank (k + 1) → j < C.rank (k + 1) →
    Path ((Φ.comp reverse).chainMap (k + 1) i j - (if i = j then 1 else 0))
      (composeMatrix (C.rank (k + 2)) (homotopy (k + 1)) (C.boundary (k + 1)) i j +
        composeMatrix (C.rank k) (C.boundary k) (homotopy k) i j)

/-- The complex of the height function on the sphere, with one minimum and one
maximum. -/
noncomputable def heightComplex : MorseComplex where
  rank := fun k => if k = 0 then 1 else if k = 2 then 1 else 0
  boundary := fun _ _ _ => 0
  boundary_sq := fun _ _ _ _ _ => Path.stepChain (by simp)

/-- The continuation map from the function with six critical points to the height
function. -/
noncomputable def sphereContinuation :
    ContinuationData sphereComplex.toMorseComplex heightComplex where
  chainMap := fun k i _ => if k = 0 then 1 else if k = 2 then (if i = 1 then 1 else 0) else 0
  comm := fun k i j hi hj => Path.stepChain (by
    have hr : sphereComplex.toMorseComplex.rank = sphereRank := rfl
    have hb : sphereComplex.toMorseComplex.boundary = sphereSign := rfl
    have hz : ∀ k i j, heightComplex.boundary k i j = 0 := fun _ _ _ => rfl
    rw [hr] at hi
    simp only [hr, hb, hz, mul_zero, Finset.sum_const_zero]
    by_cases h : k = 0
    · subst h
      have hi' : i < 2 := hi
      interval_cases i <;> decide
    · by_cases h2 : k = 2
      · subst h2
        exact absurd (show i < 0 from hi) (Nat.not_lt_zero i)
      · simp [h, h2])

/-- The two complexes of the sphere are homotopy equivalent. -/
noncomputable def sphereContinuationInverse : ContinuationInverse sphereContinuation where
  reverse :=
    { chainMap := fun k _ j => if k = 0 then (if j = 0 then 1 else 0)
        else if k = 2 then 1 else 0
      comm := fun k i j hi hj => Path.stepChain (by
        have hr : sphereComplex.toMorseComplex.rank = sphereRank := rfl
        have hb : sphereComplex.toMorseComplex.boundary = sphereSign := rfl
        have hz : ∀ k i j, heightComplex.boundary k i j = 0 := fun _ _ _ => rfl
        simp only [hr, hb, hz, zero_mul, Finset.sum_const_zero]
        by_cases h : k = 1
        · subst h
          have hj' : j < 2 := hj
          interval_cases j <;> decide
        · simp [h]) }
  homotopy := fun k i j => if k = 0 then (if i = 1 ∧ j = 0 then -1 else 0)
    else if k = 1 then (if i = 1 ∧ j = 0 then 1 else 0) else 0
  right_inv := fun k i j hi hj => Path.stepChain (by
    have hr : sphereComplex.toMorseComplex.rank = sphereRank := rfl
    have hk : k = 0 ∨ k = 2 := by
      by_contra h
      have h1 : heightComplex.rank k = 0 := by
        show (if k = 0 then 1 else if k = 2 then 1 else 0) = 0
        rw [if_neg (by omega), if_neg (by omega)]
      omega
    rcases hk with rfl | rfl
    · have hi' : i < 1 := hi
      have hj' : j < 1 := hj
      interval_cases i
      interval_cases j
      decide
    · have hi' : i < 1 := hi
      have hj' : j < 1 := hj
      interval_cases i
      interval_cases j
      decide)
  homotopy_zero := fun i j hi hj => Path.stepChain (by
    have hi' : i < 2 := hi
    have hj' : j < 2 := hj
    interval_cases i <;> interval_cases j <;> decide)
  homotopy_succ := fun k i j hi hj => Path.stepChain (by
    have hk : k < 2 := by
      by_contra h
      have h1 : sphereComplex.toMorseComplex.rank (k + 1) = 0 := if_neg (by omega)
      omega
    interval_cases k
    · have hi' : i < 2 := hi
      have hj' : j < 2 := hj
      interval_cases i <;> interval_cases j <;> decide
    · have hi' : i < 2 := hi
      have hj' : j < 2 := hj
      interval_cases i <;> interval_cases j <;> decide)

/-! ## Floer-Type Extension -/

/-- Floer data: the action functional on a loop space, with its flow lines. -/
structure FloerData where
  /-- The loop space. -/
  loopSpace : Type u
  /-- The action functional. -/
  action : loopSpace → Int
  /-- Critical points of the action. -/
  critPts : List loopSpace
  /-- Moduli spaces of flow lines. -/
  floerModuli : loopSpace → loopSpace → Type v
  /-- The action drops along a flow line. -/
  energy : ∀ p q : loopSpace, floerModuli p q → action q ≤ action p

/-- A flow line in both directions leaves the action unchanged. -/
theorem FloerData.action_eq (F : FloerData.{u, v}) {p q : F.loopSpace}
    (a : F.floerModuli p q) (b : F.floerModuli q p) : F.action p = F.action q :=
  le_antisymm (F.energy _ _ b) (F.energy _ _ a)

/-- A Floer complex: Floer data with a complex generated by the critical points. -/
structure FloerComplex extends FloerData.{u, v} where
  /-- The complex. -/
  complex : MorseComplex
  /-- The generator that belongs to an index of the basis. -/
  generator : Nat → Nat → loopSpace
  /-- A coefficient that is not zero comes from a flow line. -/
  flow_of_boundary : ∀ k i j, i < complex.rank (k + 1) → j < complex.rank k →
    complex.boundary k i j ≠ 0 →
      Nonempty (floerModuli (generator (k + 1) i) (generator k j))

/-- The boundary doesn't raise the action, so the action filters the complex. -/
theorem FloerComplex.boundary_action_le (F : FloerComplex.{u, v}) (k i j : Nat)
    (hi : i < F.complex.rank (k + 1)) (hj : j < F.complex.rank k)
    (h : F.action (F.generator (k + 1) i) < F.action (F.generator k j)) :
    F.complex.boundary k i j = 0 := by
  by_contra h0
  obtain ⟨m⟩ := F.flow_of_boundary k i j hi hj h0
  have h1 := F.energy _ _ m
  omega

end FlowCategory
end Topology
end Path
end ComputationalPaths
