/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Algebra.GroupStructures
import ComputationalPaths.Path.Algebra.CayleyGraphPaths

/-!
# Gromov Hyperbolic Groups

Gromov hyperbolic spaces and groups, for distances with values in the natural numbers.

## Main results

- `DeltaHyperbolic`: the four-point condition for the Gromov product
- `GeodesicSegment`, `SlimTriangle`; `DeltaHyperbolic.slim_bound`: in a δ-hyperbolic space
  every geodesic triangle is `(4δ + 1)`-slim
- `HyperbolicGroup`: a finitely generated group whose Cayley graph is hyperbolic for the word
  metric.  `WordHyperbolic` is the same condition with base point the identity, in terms of
  word lengths; `WordHyperbolic.toHyperbolicGroup` shows that it is enough
- `intWordHyperbolic`: the integers are hyperbolic.  `plane_not_hyperbolic`: the free abelian
  group of rank two is not, for any constant
- `BoundaryAtInfinity`: sequences whose Gromov products tend to infinity, up to equivalence.
  `seqEquiv_equivalence`: in a hyperbolic space the relation is an equivalence relation
- `MorseLemma`: a statement without a proof

The Gromov product is rounded down, so the constant δ can differ by one from the one for the
usual product.

## References

- Gromov, "Hyperbolic groups", in *Essays in Group Theory*
- Bridson–Haefliger, *Metric Spaces of Non-positive Curvature*
- de Queiroz et al., "Propositional equality, identity types, and direct
  computational paths", SAJL 2016
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace HyperbolicGroups

open Algebra CayleyGraphPaths

universe u

/-! ## Metric Data -/

/-- A pseudometric with values in the natural numbers.  Different points can have distance
zero; see `Separated` for the condition that they don't. -/
structure MetricData (X : Type u) where
  /-- Distance function. -/
  dist : X → X → Nat
  /-- The distance from a point to itself is zero. -/
  dist_self : ∀ x, Path (dist x x) 0
  /-- Symmetry. -/
  dist_comm : ∀ x y, Path (dist x y) (dist y x)
  /-- Triangle inequality. -/
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

namespace MetricData

variable {X : Type u} (M : MetricData X)

/-- Points at distance zero are equal, so that the pseudometric is a metric. -/
def Separated : Prop := ∀ x y, M.dist x y = 0 → x = y

/-- The Gromov product of x and y with basepoint e, rounded down. -/
noncomputable def gromovProduct (e x y : X) : Nat :=
  (M.dist e x + M.dist e y - M.dist x y) / 2

/-- Coerce the reflexive path of distances to an equality. -/
@[simp] theorem dist_self_eq (x : X) : M.dist x x = 0 :=
  Path.toEq (M.dist_self x)

/-- Coerce the symmetry path of distances to an equality. -/
theorem dist_comm_eq (x y : X) : M.dist x y = M.dist y x :=
  Path.toEq (M.dist_comm x y)

/-- The Gromov product is symmetric. -/
noncomputable def gromovProduct_comm (e x y : X) :
    Path (M.gromovProduct e x y) (M.gromovProduct e y x) := by
  apply Path.stepChain
  simp [gromovProduct, dist_comm_eq (M:=M) x y,
    Nat.add_comm (M.dist e x) (M.dist e y)]

/-- Symmetry of the Gromov product yields a loop by path composition. -/
noncomputable def gromovProduct_comm_loop (e x y : X) :
    Path (M.gromovProduct e x y) (M.gromovProduct e x y) :=
  Path.trans (gromovProduct_comm (M:=M) e x y)
    (Path.symm (gromovProduct_comm (M:=M) e x y))

/-- The commutativity loop contracts to reflexivity up to rewrite equivalence. -/
noncomputable def gromov_delta_path_lemma (e x y : X) :
    RwEq (Path.trans (gromovProduct_comm_loop (M := M) e x y)
      (Path.refl (M.gromovProduct e x y)))
      (Path.refl (M.gromovProduct e x y)) := by
  apply rweq_trans (rweq_cmpA_refl_right (gromovProduct_comm_loop (M := M) e x y))
  simpa [gromovProduct_comm_loop] using
    (rweq_cmpA_inv_right (gromovProduct_comm (M := M) e x y))

end MetricData

/-! ## Delta-hyperbolicity -/

/-- A metric space is δ-hyperbolic if the Gromov product satisfies the
    four-point condition with parameter δ. -/
structure DeltaHyperbolic (X : Type u) extends MetricData X where
  /-- Hyperbolicity constant. -/
  delta : Nat
  /-- Four-point condition: (x|z)_e ≥ min{(x|y)_e, (y|z)_e} - δ. -/
  four_point :
    ∀ e x y z,
      toMetricData.gromovProduct e x z + delta ≥
        min (toMetricData.gromovProduct e x y) (toMetricData.gromovProduct e y z)

/-! ## Slim Triangles -/

/-- A geodesic segment from x to y: points `0, …, len` such that the distance of two of them is
the difference of their indices. -/
structure GeodesicSegment {X : Type u} (M : MetricData X) (x y : X) where
  /-- Length of the segment. -/
  len : Nat
  /-- Points along the segment. -/
  point : Fin (len + 1) → X
  /-- Start is x. -/
  start_eq : Path (point ⟨0, Nat.zero_lt_succ _⟩) x
  /-- End is y. -/
  end_eq : Path (point ⟨len, Nat.lt_succ_of_le (Nat.le_refl _)⟩) y
  /-- Distance equals parameter distance. -/
  isGeodesic : ∀ i j : Fin (len + 1),
    Path (M.dist (point i) (point j)) (if i.val ≤ j.val then j.val - i.val else i.val - j.val)

namespace GeodesicSegment

variable {X : Type u} {M : MetricData X} {x y : X}

/-- Consecutive points are at distance at most 1. -/
theorem consecutive (s : GeodesicSegment M x y) (i : Fin s.len) :
    M.dist (s.point ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (s.point ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ≤ 1 := by
  rw [(s.isGeodesic _ _).toEq]
  dsimp only
  split <;> omega

theorem dist_start (s : GeodesicSegment M x y) (i : Fin (s.len + 1)) :
    M.dist x (s.point i) = i.val := by
  have h := (s.isGeodesic ⟨0, Nat.zero_lt_succ _⟩ i).toEq
  rw [s.start_eq.toEq] at h
  simpa using h

theorem dist_end (s : GeodesicSegment M x y) (i : Fin (s.len + 1)) :
    M.dist (s.point i) y = s.len - i.val := by
  have h := (s.isGeodesic i ⟨s.len, Nat.lt_succ_of_le (Nat.le_refl _)⟩).toEq
  rw [s.end_eq.toEq, if_pos (Nat.le_of_lt_succ i.isLt)] at h
  exact h

/-- The length of a segment is the distance of its ends.  So a detour is not a segment. -/
theorem len_eq_dist (s : GeodesicSegment M x y) : s.len = M.dist x y := by
  have h := s.dist_start ⟨s.len, Nat.lt_succ_of_le (Nat.le_refl _)⟩
  rw [s.end_eq.toEq] at h
  exact h.symm

end GeodesicSegment

/-- A geodesic triangle with vertices a, b, c. -/
structure GeodesicTriangle {X : Type u} (M : MetricData X) (a b c : X) where
  /-- Side from a to b. -/
  side_ab : GeodesicSegment M a b
  /-- Side from b to c. -/
  side_bc : GeodesicSegment M b c
  /-- Side from a to c. -/
  side_ac : GeodesicSegment M a c

/-- A geodesic triangle is δ-slim if every point on one side is within δ of
    the union of the other two sides. -/
structure SlimTriangle {X : Type u} (M : MetricData X) (a b c : X)
    (δ : Nat) extends GeodesicTriangle M a b c where
  /-- Each point on side_ab is within δ of side_bc ∪ side_ac. -/
  slim_ab : ∀ (i : Fin (toGeodesicTriangle.side_ab.len + 1)),
    (∃ j, M.dist (toGeodesicTriangle.side_ab.point i) (toGeodesicTriangle.side_bc.point j) ≤ δ) ∨
    (∃ j, M.dist (toGeodesicTriangle.side_ab.point i) (toGeodesicTriangle.side_ac.point j) ≤ δ)
  /-- Each point on side_bc is within δ of side_ab ∪ side_ac. -/
  slim_bc : ∀ (i : Fin (toGeodesicTriangle.side_bc.len + 1)),
    (∃ j, M.dist (toGeodesicTriangle.side_bc.point i) (toGeodesicTriangle.side_ab.point j) ≤ δ) ∨
    (∃ j, M.dist (toGeodesicTriangle.side_bc.point i) (toGeodesicTriangle.side_ac.point j) ≤ δ)
  /-- Each point on side_ac is within δ of side_ab ∪ side_bc. -/
  slim_ac : ∀ (i : Fin (toGeodesicTriangle.side_ac.len + 1)),
    (∃ j, M.dist (toGeodesicTriangle.side_ac.point i) (toGeodesicTriangle.side_ab.point j) ≤ δ) ∨
    (∃ j, M.dist (toGeodesicTriangle.side_ac.point i) (toGeodesicTriangle.side_bc.point j) ≤ δ)

/-- If the Gromov product `(x|y)` at `p` is at most δ, a segment from `x` to `y` comes within
`4δ + 1` of `p`. -/
theorem DeltaHyperbolic.near_segment {X : Type u} (H : DeltaHyperbolic X) {x y : X} (p : X)
    (s : GeodesicSegment H.toMetricData x y) (h : H.gromovProduct p x y ≤ H.delta) :
    ∃ j, H.dist p (s.point j) ≤ 4 * H.delta + 1 := by
  have hlen := s.len_eq_dist
  have hsymm := H.dist_comm_eq
  by_cases k : H.dist x p ≤ H.dist x y
  · refine ⟨⟨H.dist x p, by omega⟩, ?_⟩
    generalize hq : s.point ⟨H.dist x p, by omega⟩ = q
    have h₁ := s.dist_start ⟨H.dist x p, by omega⟩
    have h₂ := s.dist_end ⟨H.dist x p, by omega⟩
    rw [hq] at h₁ h₂
    dsimp only at h₁ h₂
    have h₃ := H.four_point p x q y
    have h₄ := H.dist_triangle x p y
    simp only [MetricData.gromovProduct] at h h₃
    rw [hsymm p x] at h h₃
    omega
  · refine ⟨⟨s.len, Nat.lt_succ_of_le (Nat.le_refl _)⟩, ?_⟩
    rw [s.end_eq.toEq]
    simp only [MetricData.gromovProduct] at h
    rw [hsymm p x] at h
    omega

/-- A point on a side of a geodesic triangle is within `4δ + 1` of one of the other sides. -/
theorem DeltaHyperbolic.near_sides {X : Type u} (H : DeltaHyperbolic X) {a b c p : X}
    (hp : H.dist a p + H.dist p b = H.dist a b) :
    H.gromovProduct p a c ≤ H.delta ∨ H.gromovProduct p c b ≤ H.delta := by
  have h := H.four_point p a c b
  have h₀ : H.gromovProduct p a b = 0 := by
    simp only [MetricData.gromovProduct]
    rw [H.dist_comm_eq p a]
    omega
  rw [h₀] at h
  omega

/-- Every geodesic triangle in a δ-hyperbolic space is `(4δ + 1)`-slim. -/
def DeltaHyperbolic.toSlimTriangle {X : Type u} (H : DeltaHyperbolic X) {a b c : X}
    (T : GeodesicTriangle H.toMetricData a b c) :
    SlimTriangle H.toMetricData a b c (4 * H.delta + 1) where
  toGeodesicTriangle := T
  slim_ab i := by
    have h : H.dist a (T.side_ab.point i) + H.dist (T.side_ab.point i) b = H.dist a b := by
      rw [T.side_ab.dist_start, T.side_ab.dist_end, ← T.side_ab.len_eq_dist]
      have := i.isLt
      omega
    rcases H.near_sides (c := c) h with k | k
    · exact .inr (H.near_segment _ T.side_ac k)
    · rw [(H.gromovProduct_comm _ c b).toEq] at k
      exact .inl (H.near_segment _ T.side_bc k)
  slim_bc i := by
    have h : H.dist b (T.side_bc.point i) + H.dist (T.side_bc.point i) c = H.dist b c := by
      rw [T.side_bc.dist_start, T.side_bc.dist_end, ← T.side_bc.len_eq_dist]
      have := i.isLt
      omega
    rcases H.near_sides (c := a) h with k | k
    · rw [(H.gromovProduct_comm _ b a).toEq] at k
      exact .inl (H.near_segment _ T.side_ab k)
    · exact .inr (H.near_segment _ T.side_ac k)
  slim_ac i := by
    have h : H.dist a (T.side_ac.point i) + H.dist (T.side_ac.point i) c = H.dist a c := by
      rw [T.side_ac.dist_start, T.side_ac.dist_end, ← T.side_ac.len_eq_dist]
      have := i.isLt
      omega
    rcases H.near_sides (c := b) h with k | k
    · exact .inl (H.near_segment _ T.side_ab k)
    · exact .inr (H.near_segment _ T.side_bc k)

/-- In a δ-hyperbolic space, a point on the side `ab` of a geodesic triangle is within
`4δ + 1` of one of the other two sides.  For the other sides see `toSlimTriangle`. -/
theorem DeltaHyperbolic.slim_bound {X : Type u} (H : DeltaHyperbolic X)
    {a b c : X} (T : GeodesicTriangle H.toMetricData a b c) :
    ∀ i, (∃ j, H.dist (T.side_ab.point i) (T.side_bc.point j) ≤ 4 * H.delta + 1) ∨
         (∃ j, H.dist (T.side_ab.point i) (T.side_ac.point j) ≤ 4 * H.delta + 1) :=
  (H.toSlimTriangle T).slim_ab

/-! ## Hyperbolic Groups -/

/-- The Cayley graph of a presentation with the word metric. -/
noncomputable def cayleyMetric (P : GroupPresentation.{u}) : MetricData (CayleyVertex P) where
  dist := wordDist P
  dist_self v := Path.stepChain (wordDist_self P v)
  dist_comm v w := Path.stepChain (wordDist_comm P v w)
  dist_triangle := wordDist_triangle P

theorem cayleyMetric_separated (P : GroupPresentation.{u}) : (cayleyMetric P).Separated :=
  fun _ _ => eq_of_wordDist_eq_zero P

/-- A hyperbolic group (Gromov): a group with finitely many generators whose Cayley graph is
δ-hyperbolic for the word metric.  The condition is about the given generators.  That it
doesn't depend on their choice is a theorem that is not proved here. -/
structure HyperbolicGroup.{u_1} extends GroupPresentation.{u_1} where
  /-- The generators. -/
  gens : List Gen
  /-- There are finitely many generators. -/
  gens_complete : ∀ g, g ∈ gens
  /-- Hyperbolicity constant. -/
  delta : Nat
  /-- The word metric satisfies the four-point condition. -/
  isHyperbolic :
    ∀ e x y z,
      (HyperbolicGroups.cayleyMetric toGroupPresentation).gromovProduct e x z + delta ≥
        min ((HyperbolicGroups.cayleyMetric toGroupPresentation).gromovProduct e x y)
          ((HyperbolicGroups.cayleyMetric toGroupPresentation).gromovProduct e y z)

/-- The word metric of a hyperbolic group. -/
noncomputable def HyperbolicGroup.cayleyMetric (G : HyperbolicGroup.{u}) :
    MetricData (CayleyVertex G.toGroupPresentation) :=
  HyperbolicGroups.cayleyMetric G.toGroupPresentation

/-- The Cayley graph of a hyperbolic group as a hyperbolic space. -/
noncomputable def HyperbolicGroup.toDeltaHyperbolic (G : HyperbolicGroup.{u}) :
    DeltaHyperbolic (CayleyVertex G.toGroupPresentation) where
  toMetricData := G.cayleyMetric
  delta := G.delta
  four_point := G.isHyperbolic

/-- The Gromov product of two words at the identity, `(|u| + |v| - |u⁻¹ v|) / 2`, where `|w|`
is the least length of a word equal to `w` in the group. -/
noncomputable def wordProduct (P : GroupPresentation.{u}) (u v : Word P.Gen) : Nat :=
  (vertexMetric P (wordToVertex P u) + vertexMetric P (wordToVertex P v) -
    vertexMetric P (wordToVertex P (Word.inv u ++ v))) / 2

theorem wordProduct_eq (P : GroupPresentation.{u}) (t u v : Word P.Gen) :
    (cayleyMetric P).gromovProduct (wordToVertex P t) (wordToVertex P (t ++ u))
      (wordToVertex P (t ++ v)) = wordProduct P u v := by
  have h : ∀ w, wordDist P (wordToVertex P t) (wordToVertex P (t ++ w)) =
      vertexMetric P (wordToVertex P w) := by
    intro w
    have := wordDist_left P t [] w
    rwa [List.append_nil] at this
  show (wordDist P _ _ + wordDist P _ _ - wordDist P _ _) / 2 = _
  rw [h, h, wordDist_left, wordDist_mk]
  rfl

/-- Word hyperbolicity: finitely many generators, and the four-point condition at the identity
for the word lengths `|u|`, `|v|` and `|u⁻¹ v|`. -/
structure WordHyperbolic.{u_1} extends GroupPresentation.{u_1} where
  /-- The generators. -/
  gens : List Gen
  /-- There are finitely many generators. -/
  gens_complete : ∀ g, g ∈ gens
  /-- Hyperbolicity constant. -/
  delta : Nat
  /-- The four-point condition at the identity. -/
  wordHyp :
    ∀ w1 w2 w3 : Word toGroupPresentation.Gen,
      min (wordProduct toGroupPresentation w1 w2) (wordProduct toGroupPresentation w2 w3) ≤
        wordProduct toGroupPresentation w1 w3 + delta

/-- The condition at the identity gives it at every base point, with the same constant,
because the word metric is invariant under left multiplication. -/
noncomputable def WordHyperbolic.toHyperbolicGroup (W : WordHyperbolic.{u}) :
    HyperbolicGroup.{u} where
  toGroupPresentation := W.toGroupPresentation
  gens := W.gens
  gens_complete := W.gens_complete
  delta := W.delta
  isHyperbolic e x y z := by
    induction e using Quot.ind with | _ t =>
    have shift : ∀ v : CayleyVertex W.toGroupPresentation,
        ∃ u, v = wordToVertex W.toGroupPresentation (t ++ u) := by
      intro v
      induction v using Quot.ind with | _ s =>
      exact ⟨Word.inv t ++ s, (wordToVertex_eq_iff _ _ _).2
        (W.rel_symm ((W.toGroupPresentation.rel_append_iff _ _ _).2 (W.rel_refl _)))⟩
    obtain ⟨u₁, rfl⟩ := shift x
    obtain ⟨u₂, rfl⟩ := shift y
    obtain ⟨u₃, rfl⟩ := shift z
    show min ((HyperbolicGroups.cayleyMetric _).gromovProduct (wordToVertex _ t) _ _)
      ((HyperbolicGroups.cayleyMetric _).gromovProduct (wordToVertex _ t) _ _) ≤ _
    rw [wordProduct_eq, wordProduct_eq]
    exact Nat.le_trans (W.wordHyp u₁ u₂ u₃)
      (Nat.le_of_eq (_root_.congrArg (· + W.delta)
        (wordProduct_eq W.toGroupPresentation t u₁ u₃).symm))

/-- A hyperbolic group satisfies the condition at the identity. -/
noncomputable def HyperbolicGroup.toWordHyperbolic (G : HyperbolicGroup.{u}) :
    WordHyperbolic.{u} where
  toGroupPresentation := G.toGroupPresentation
  gens := G.gens
  gens_complete := G.gens_complete
  delta := G.delta
  wordHyp u v w := by
    have h := G.isHyperbolic (wordToVertex _ []) (wordToVertex _ u) (wordToVertex _ v)
      (wordToVertex _ w)
    have e := wordProduct_eq G.toGroupPresentation []
    simp only [List.nil_append] at e
    rwa [e, e, e] at h

/-! ### The integers and the plane -/

/-- The integers, with one generator, are a hyperbolic group with δ = 0. -/
noncomputable def intHyperbolicGroup : HyperbolicGroup.{0} where
  toGroupPresentation := freeAbelian Unit
  gens := [()]
  gens_complete _ := List.mem_singleton.2 rfl
  delta := 0
  isHyperbolic e x y z := by
    induction e using Quot.ind with | _ e =>
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y =>
    induction z using Quot.ind with | _ z =>
    have h : ∀ u v : Word Unit, (cayleyMetric (freeAbelian Unit)).dist (Quot.mk _ u) (Quot.mk _ v) =
        (exponent () u - exponent () v).natAbs := freeAbelian_unit_dist
    simp only [MetricData.gromovProduct, h]
    omega

/-- The integers as a word-hyperbolic group. -/
noncomputable def intWordHyperbolic : WordHyperbolic.{0} := intHyperbolicGroup.toWordHyperbolic

/-- **The free abelian group of rank two is not hyperbolic**, for any δ, with its two standard
generators.  The points `(n, 0)`, `(n, n)` and `(0, n)` violate the four-point condition for
`n > δ`. -/
theorem plane_not_hyperbolic (G : HyperbolicGroup.{0}) :
    G.toGroupPresentation ≠ freeAbelian Bool := by
  obtain ⟨P, gens, hgens, δ, h⟩ := G
  rintro rfl
  have d : ∀ u v : Word Bool, (cayleyMetric (freeAbelian Bool)).dist (wordToVertex _ u)
      (wordToVertex _ v) = (exponent true u - exponent true v).natAbs +
        (exponent false u - exponent false v).natAbs := freeAbelian_bool_dist
  have key := h (wordToVertex (freeAbelian Bool) [])
    (wordToVertex (freeAbelian Bool) (powWord true (δ + 1)))
    (wordToVertex (freeAbelian Bool) (powWord true (δ + 1) ++ powWord false (δ + 1)))
    (wordToVertex (freeAbelian Bool) (powWord false (δ + 1)))
  simp only [MetricData.gromovProduct, d, exponent_append, exponent_powWord, exponent,
    reduceCtorEq, ↓reduceIte] at key
  omega

/-! ## Quasi-geodesics -/

/-- A (λ, ε)-quasi-geodesic in a metric space. -/
structure QuasiGeodesic {X : Type u} (M : MetricData X) (lam eps : Nat) where
  /-- Number of steps. -/
  len : Nat
  /-- Points along the quasi-geodesic. -/
  point : Fin (len + 1) → X
  /-- Quasi-geodesic condition: distance is controlled by parameter distance. -/
  quasi_geod : ∀ (i j : Fin (len + 1)),
    M.dist (point i) (point j) ≤ lam * (if i.val ≤
      j.val then j.val - i.val else i.val - j.val) + eps
  /-- Lower bound: parameter distance is controlled by actual distance. -/
  quasi_lower : ∀ (i j : Fin (len + 1)),
    (if i.val ≤ j.val then j.val - i.val else i.val - j.val) ≤
      lam * M.dist (point i) (point j) + eps

/-! ## Morse Lemma (Statement) -/

/-- The Morse Lemma as a statement: in a δ-hyperbolic space, every quasi-geodesic stays
within a bounded distance of any geodesic segment with the same endpoints, with one bound for
all of them.  This is one half of the theorem of Bridson and Haefliger, III.H.1.7, which bounds
the Hausdorff distance of the two.  It is not proved here. -/
noncomputable def MorseLemma {X : Type u} (H : DeltaHyperbolic X) (lam eps : Nat) : Prop :=
  ∃ R : Nat,
    ∀ (qg : QuasiGeodesic H.toMetricData lam eps)
      (seg : GeodesicSegment H.toMetricData (qg.point ⟨0, Nat.zero_lt_succ _⟩)
                                             (qg.point ⟨qg.len,
                                               Nat.lt_succ_of_le (Nat.le_refl _)⟩)),
      ∀ (i : Fin (qg.len + 1)),
        ∃ (j : Fin (seg.len + 1)),
          H.toMetricData.dist (qg.point i) (seg.point j) ≤ R

/-! ## Boundary at Infinity (Type) -/

/-- A sequence that converges at infinity: the Gromov products `(xᵢ|xⱼ)` tend to infinity
with `i` and `j`.  It is not enough that the distances from the base point are unbounded: see
`SeqAtInfinity.not_two_ends`. -/
structure SeqAtInfinity {X : Type u} (M : MetricData X) (basepoint : X) where
  /-- The sequence. -/
  seq : Nat → X
  /-- The Gromov products tend to infinity. -/
  diverges : ∀ N : Nat, ∃ n₀ : Nat, ∀ i j, n₀ ≤ i → n₀ ≤ j →
    N ≤ M.gromovProduct basepoint (seq i) (seq j)

/-- The Gromov product is at most the distance from the base point. -/
theorem MetricData.gromovProduct_le_dist {X : Type u} (M : MetricData X) (e x y : X) :
    M.gromovProduct e x y ≤ M.dist e x := by
  have h := M.dist_triangle e x y
  simp only [MetricData.gromovProduct]
  omega

/-- The distances from the base point tend to infinity. -/
theorem SeqAtInfinity.tendsto {X : Type u} {M : MetricData X} {basepoint : X}
    (s : SeqAtInfinity M basepoint) (N : Nat) :
    ∃ n₀ : Nat, ∀ n, n₀ ≤ n → N ≤ M.dist basepoint (s.seq n) := by
  obtain ⟨n₀, h⟩ := s.diverges N
  exact ⟨n₀, fun n hn => Nat.le_trans (h n n hn hn) (M.gromovProduct_le_dist _ _ _)⟩

/-- A sequence that jumps between the points `n` and `-n` of the line is unbounded, but it does
not converge at infinity. -/
theorem SeqAtInfinity.not_two_ends (M : MetricData Int)
    (hM : ∀ m n, M.dist m n = (m - n).natAbs) (s : SeqAtInfinity M 0) :
    s.seq ≠ fun n : Nat => if n % 2 = 0 then (n : Int) else -(n : Int) := by
  intro h
  obtain ⟨n₀, k⟩ := s.diverges 1
  have := k (2 * n₀) (2 * n₀ + 1) (by omega) (by omega)
  simp only [h, MetricData.gromovProduct, hM] at this
  rw [if_pos (by omega), if_neg (by omega)] at this
  omega

/-- Two sequences are equivalent if the Gromov products of their terms tend to infinity. -/
noncomputable def seqEquiv {X : Type u} (M : MetricData X) (basepoint : X)
    (s₁ s₂ : SeqAtInfinity M basepoint) : Prop :=
  ∀ N : Nat, ∃ n₀ : Nat, ∀ n, n ≥ n₀ → M.gromovProduct basepoint (s₁.seq n) (s₂.seq n) ≥ N

theorem seqEquiv_refl {X : Type u} {M : MetricData X} {basepoint : X}
    (s : SeqAtInfinity M basepoint) : seqEquiv M basepoint s s := fun N =>
  let ⟨n₀, h⟩ := s.diverges N
  ⟨n₀, fun n hn => h n n hn hn⟩

theorem seqEquiv_symm {X : Type u} {M : MetricData X} {basepoint : X}
    {s t : SeqAtInfinity M basepoint} (h : seqEquiv M basepoint s t) :
    seqEquiv M basepoint t s := fun N =>
  let ⟨n₀, k⟩ := h N
  ⟨n₀, fun n hn => (M.gromovProduct_comm basepoint (t.seq n) (s.seq n)).toEq ▸ k n hn⟩

/-- In a hyperbolic space, equivalence of sequences is an equivalence relation. -/
theorem seqEquiv_equivalence {X : Type u} (H : DeltaHyperbolic X) (basepoint : X) :
    Equivalence (seqEquiv H.toMetricData basepoint) where
  refl := seqEquiv_refl
  symm := seqEquiv_symm
  trans {s t r} h k N := by
    obtain ⟨n₁, h⟩ := h (N + H.delta)
    obtain ⟨n₂, k⟩ := k (N + H.delta)
    refine ⟨max n₁ n₂, fun n hn => ?_⟩
    have h₁ := h n (by omega)
    have h₂ := k n (by omega)
    have h₃ := H.four_point basepoint (s.seq n) (t.seq n) (r.seq n)
    omega

/-- The boundary at infinity: sequences that converge at infinity, up to equivalence.  For a
hyperbolic space the relation is an equivalence relation (`seqEquiv_equivalence`); in general
the quotient is by the equivalence relation that it generates. -/
noncomputable def BoundaryAtInfinity {X : Type u} (M : MetricData X) (basepoint : X) : Type u :=
  Quot (seqEquiv M basepoint)

/-- Project a sequence at infinity to its boundary class. -/
noncomputable def toBoundary {X : Type u} {M : MetricData X} {basepoint : X}
    (s : SeqAtInfinity M basepoint) : BoundaryAtInfinity M basepoint :=
  Quot.mk _ s

/-! ## Properties of metric data and hyperbolicity -/

/-- Distance is non-negative (trivially true for Nat). -/
theorem MetricData.dist_nonneg {X : Type u} (M : MetricData X) (x y : X) :
    0 ≤ M.dist x y :=
  Nat.zero_le _

/-- Triangle inequality: dist(x,z) ≤ dist(x,y) + dist(y,z). -/
theorem MetricData.triangle_path {X : Type u} (M : MetricData X) (x y z : X) :
    M.dist x z ≤ M.dist x y + M.dist y z :=
  M.dist_triangle x y z

/-- Gromov product non-negativity. -/
theorem MetricData.gromovProduct_nonneg {X : Type u} (M : MetricData X) (e x y : X) :
    0 ≤ M.gromovProduct e x y :=
  Nat.zero_le _

/-- The distance of two points of a quasi-geodesic doesn't depend on their order. -/
theorem QuasiGeodesic.dist_comm_bound {X : Type u} {M : MetricData X} {lam eps : Nat}
    (qg : QuasiGeodesic M lam eps) (i j : Fin (qg.len + 1)) :
    M.dist (qg.point i) (qg.point j) = M.dist (qg.point j) (qg.point i) :=
  (M.dist_comm (qg.point i) (qg.point j)).toEq

end HyperbolicGroups
end Topology
end Path
end ComputationalPaths
