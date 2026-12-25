/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Topology.HyperbolicGroups
import ComputationalPaths.Path.Rewrite.RwEq
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.Order.Lattice.Nat

/-!
# Quasi-Isometries

Quasi-isometric maps, quasi-isometries, coarse equivalences, Lipschitz maps and nets, for metrics
with values in the natural numbers. The discrete metric, balls, isometries and completeness are
here too.

## Main results

- `discreteMetric`: the metric with distance one between different points
- `PathIsometry.toLipschitzMap`: an isometry is a Lipschitz map with constant one
- `metricComplete`: every metric with values in the natural numbers is complete
- `QuasiIsometry.toCoarse`: a quasi-isometry is a coarse equivalence
- `doubling`: doubling the natural numbers is quasi-isometric
- `no_quasiIsometricMap_to_point`: the natural numbers have no such map to a point
- `bounded_invariant`: boundedness is invariant under quasi-isometry
- `not_hyperbolicity_qi_invariant`: hyperbolicity, in the form of the four-point condition, is not
  invariant for all metric spaces. The usual theorem is about geodesic spaces, and it is stated in
  `hyperbolicity_qi_invariant_geodesic` without a proof
- `milnorSvarc`: a group that acts by isometries on a geodesic space, such that the orbit of a
  point comes near every point, is quasi-isometric to the space for a word metric.
  `fg_of_proper`: it is finitely generated if the action is proper
- `near_own_translates_not_enough`: the condition that every point is near a translate of itself
  holds for the trivial group, and doesn't give the conclusion
- `QuasiGeodesicStability`: a statement without a proof

## References

- Bridson–Haefliger, *Metric Spaces of Non-positive Curvature*, Chapter I.8
- de la Harpe, *Topics in Geometric Group Theory*
- de Queiroz et al., "Propositional equality, identity types, and direct
  computational paths", SAJL 2016
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace QuasiIsometry

open HyperbolicGroups

universe u v w

/-! ## Quasi-Isometric Maps -/

/-- A (λ, ε)-quasi-isometric map between metric spaces. -/
structure QuasiIsometricMap {X : Type u} {Y : Type v}
    (MX : MetricData X) (MY : MetricData Y) (lam eps : Nat) where
  /-- Underlying function. -/
  toFun : X → Y
  /-- Upper bound: distances expand by at most λ·d + ε. -/
  upper_bound : ∀ x₁ x₂, MY.dist (toFun x₁) (toFun x₂) ≤ lam * MX.dist x₁ x₂ + eps
  /-- Lower bound: distances shrink by at most (d - ε) / λ. -/
  lower_bound : ∀ x₁ x₂, MX.dist x₁ x₂ ≤ lam * MY.dist (toFun x₁) (toFun x₂) + eps

namespace QuasiIsometricMap

variable {X : Type u} {Y : Type v}
variable {MX : MetricData X} {MY : MetricData Y}

/-- Identity is a (1, 0)-quasi-isometric map. -/
noncomputable def id (M : MetricData X) : QuasiIsometricMap M M 1 0 where
  toFun := fun x => x
  upper_bound := by
    intro x₁ x₂
    simp
  lower_bound := by
    intro x₁ x₂
    simp

/-- The identity map yields a computational path on points. -/
noncomputable def id_path (M : MetricData X) (x : X) :
    Path ((id M).toFun x) x :=
  Path.stepChain rfl

/-- Composing the identity path with its inverse gives a loop. -/
noncomputable def id_path_loop (M : MetricData X) (x : X) : Path x x :=
  Path.trans (Path.symm (id_path (M:=M) x)) (id_path (M:=M) x)

end QuasiIsometricMap

/-! ## Quasi-Isometry (with quasi-inverse) -/

/-- A quasi-isometry between metric spaces: a quasi-isometric map with a
    quasi-inverse, where the compositions are within bounded distance of
    the identity. -/
structure _root_.ComputationalPaths.Path.Topology.QuasiIsometry {X : Type u} {Y : Type v}
    (MX : MetricData X) (MY : MetricData Y) (lam eps : Nat) where
  /-- Forward map. -/
  forward : QuasiIsometricMap MX MY lam eps
  /-- Quasi-inverse. -/
  backward : QuasiIsometricMap MY MX lam eps
  /-- Bound on how close forward ∘ backward is to the identity. -/
  coarseBound : Nat
  /-- Forward then backward is coarsely the identity. -/
  forward_backward : ∀ y, MY.dist (forward.toFun (backward.toFun y)) y ≤ coarseBound
  /-- Backward then forward is coarsely the identity. -/
  backward_forward : ∀ x, MX.dist (backward.toFun (forward.toFun x)) x ≤ coarseBound

/-- Symmetry of distance yields a loop along a quasi-isometry round-trip. -/
noncomputable def forward_backward_dist_loop {X : Type u} {Y : Type v}
    {MX : MetricData X} {MY : MetricData Y} {lam eps : Nat}
    (qi : QuasiIsometry MX MY lam eps) (y : Y) :
    Path (MY.dist (qi.forward.toFun (qi.backward.toFun y)) y)
      (MY.dist (qi.forward.toFun (qi.backward.toFun y)) y) :=
  Path.trans
    (MY.dist_comm (qi.forward.toFun (qi.backward.toFun y)) y)
    (Path.symm (MY.dist_comm (qi.forward.toFun (qi.backward.toFun y)) y))

/-! ## Quasi-Isometry Invariants -/

/-- A property of metric spaces is a quasi-isometry invariant if it is
    preserved by quasi-isometries. -/
noncomputable def QuasiIsometryInvariant (P : {X : Type u} → MetricData X → Prop) : Prop :=
  ∀ {X Y : Type u} (MX : MetricData X) (MY : MetricData Y)
    (lam eps : Nat),
    Nonempty (QuasiIsometry MX MY lam eps) →
    P MX → P MY

/-- Boundedness is invariant. -/
theorem bounded_invariant :
    QuasiIsometryInvariant.{u} fun {X} M => ∃ D, ∀ x y : X, M.dist x y ≤ D := by
  rintro X Y MX MY lam eps ⟨qi⟩ ⟨D, hD⟩
  refine ⟨lam * D + eps, fun y₁ y₂ => (qi.backward.lower_bound y₁ y₂).trans ?_⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hD _ _)) _

/-- δ-hyperbolicity is a quasi-isometry invariant (statement only). -/
noncomputable def hyperbolicity_qi_invariant : Prop :=
  ∀ {X Y : Type u} (HX : DeltaHyperbolic X) (MY : MetricData Y)
    (lam eps : Nat),
    Nonempty (QuasiIsometry HX.toMetricData MY lam eps) →
    ∃ δ' : Nat, ∀ e x y z : Y,
      MY.gromovProduct e x z + δ' ≥
        min (MY.gromovProduct e x y) (MY.gromovProduct e y z)

/-- Any two points are joined by a chain of steps of length at most one, as many as their
distance. -/
def IsGeodesic {X : Type u} (M : MetricData X) : Prop :=
  ∀ x y, ∃ p : Nat → X, p 0 = x ∧ p (M.dist x y) = y ∧
    ∀ i, i < M.dist x y → M.dist (p i) (p (i + 1)) ≤ 1

/-- Invariance of hyperbolicity for geodesic spaces. This is the usual theorem, by the stability of
quasi-geodesics. It is stated here and not proved. -/
def hyperbolicity_qi_invariant_geodesic : Prop :=
  ∀ {X Y : Type u} (HX : DeltaHyperbolic X) (MY : MetricData Y)
    (lam eps : Nat), IsGeodesic HX.toMetricData → IsGeodesic MY →
    Nonempty (QuasiIsometry HX.toMetricData MY lam eps) →
    ∃ δ' : Nat, ∀ e x y z : Y,
      MY.gromovProduct e x z + δ' ≥
        min (MY.gromovProduct e x y) (MY.gromovProduct e y z)

/-- The integers with their usual distance. -/
noncomputable def intMetric : MetricData Int where
  dist m n := (m - n).natAbs
  dist_self m := Path.stepChain (by omega)
  dist_comm m n := Path.stepChain (by omega)
  dist_triangle m n k := by omega

/-- The integers as a line are hyperbolic. -/
noncomputable def intHyperbolic : DeltaHyperbolic Int where
  toMetricData := intMetric
  delta := 0
  four_point e x y z := by
    show min (((e - x).natAbs + (e - y).natAbs - (x - y).natAbs) / 2)
        (((e - y).natAbs + (e - z).natAbs - (y - z).natAbs) / 2) ≤
      ((e - x).natAbs + (e - z).natAbs - (x - z).natAbs) / 2 + 0
    omega

/-- The integers as the points `(n, |n|)` of the plane, with the sum of the distances of the two
coordinates. -/
noncomputable def foldedMetric : MetricData Int where
  dist m n := (m - n).natAbs + ((m.natAbs : Int) - n.natAbs).natAbs
  dist_self m := Path.stepChain (by omega)
  dist_comm m n := Path.stepChain (by omega)
  dist_triangle m n k := by omega

/-- The two metrics differ by a factor of at most two. -/
noncomputable def foldedQuasiIsometry : QuasiIsometry intMetric foldedMetric 2 0 where
  forward :=
    { toFun := fun n => n
      upper_bound := fun m n => by
        show (m - n).natAbs + ((m.natAbs : Int) - n.natAbs).natAbs ≤ 2 * (m - n).natAbs + 0
        omega
      lower_bound := fun m n => by
        show (m - n).natAbs ≤ 2 * ((m - n).natAbs + ((m.natAbs : Int) - n.natAbs).natAbs) + 0
        omega }
  backward :=
    { toFun := fun n => n
      upper_bound := fun m n => by
        show (m - n).natAbs ≤ 2 * ((m - n).natAbs + ((m.natAbs : Int) - n.natAbs).natAbs) + 0
        omega
      lower_bound := fun m n => by
        show (m - n).natAbs + ((m.natAbs : Int) - n.natAbs).natAbs ≤ 2 * (m - n).natAbs + 0
        omega }
  coarseBound := 0
  forward_backward n := (foldedMetric.dist_self n).toEq.le
  backward_forward n := (intMetric.dist_self n).toEq.le

/-- Hyperbolicity is not invariant for metric spaces that need not be geodesic. The folded line is
quasi-isometric to the line. At the base point `0`, the products of `2n` with `n` and with `-2n`
are `2n`, but the product of `n` with `-2n` is `n`. -/
theorem not_hyperbolicity_qi_invariant : ¬ hyperbolicity_qi_invariant.{0} := by
  intro h
  obtain ⟨δ, hδ⟩ := h intHyperbolic foldedMetric 2 0 ⟨foldedQuasiIsometry⟩
  have h₁ := hδ 0 ((δ : Int) + 1) (2 * (δ + 1)) (-(2 * (δ + 1)))
  simp only [MetricData.gromovProduct, foldedMetric] at h₁
  omega

/-! ## Maps of the natural numbers -/

/-- The natural numbers with their usual distance. -/
noncomputable def natMetric : MetricData Nat where
  dist m n := (m - n) + (n - m)
  dist_self m := Path.stepChain (by omega)
  dist_comm m n := Path.stepChain (by omega)
  dist_triangle m n k := by omega

/-- Doubling is quasi-isometric with factor two. -/
noncomputable def doubling : QuasiIsometricMap natMetric natMetric 2 0 where
  toFun n := 2 * n
  upper_bound m n := by
    show (2 * m - 2 * n) + (2 * n - 2 * m) ≤ 2 * ((m - n) + (n - m)) + 0
    omega
  lower_bound m n := by
    show (m - n) + (n - m) ≤ 2 * ((2 * m - 2 * n) + (2 * n - 2 * m)) + 0
    omega

/-- A point with its metric. -/
noncomputable def pointMetric : MetricData Unit where
  dist _ _ := 0
  dist_self _ := Path.refl 0
  dist_comm _ _ := Path.refl 0
  dist_triangle _ _ _ := Nat.le_refl 0

/-- The natural numbers have no quasi-isometric map to a point. -/
theorem no_quasiIsometricMap_to_point (lam eps : Nat) :
    IsEmpty (QuasiIsometricMap natMetric pointMetric lam eps) := by
  refine ⟨fun f => ?_⟩
  have h : (0 - (eps + 1)) + (eps + 1 - 0) ≤ lam * 0 + eps := f.lower_bound 0 (eps + 1)
  rw [Nat.mul_zero] at h
  omega

/-! ## Coarse Equivalence -/

/-- A coarse equivalence: maps in both directions that are inverse up to a bounded distance, where
the distance of two images is bounded by some function of the distance of the points.  This is
more general than a quasi-isometry, for which the function is `λ r + ε`: see
`QuasiIsometry.toCoarse`. -/
structure CoarseEquivalence {X : Type u} {Y : Type v}
    (MX : MetricData X) (MY : MetricData Y) where
  /-- Forward function. -/
  forward : X → Y
  /-- Backward function. -/
  backward : Y → X
  /-- The forward map takes points at a bounded distance to points at a bounded distance. -/
  forward_control : ∀ r, ∃ s, ∀ x₁ x₂, MX.dist x₁ x₂ ≤ r →
    MY.dist (forward x₁) (forward x₂) ≤ s
  /-- So does the backward map. -/
  backward_control : ∀ r, ∃ s, ∀ y₁ y₂, MY.dist y₁ y₂ ≤ r →
    MX.dist (backward y₁) (backward y₂) ≤ s
  /-- Uniform bound constant. -/
  bound : Nat
  /-- Forward is coarsely surjective. -/
  coarse_surj : ∀ y, MY.dist (forward (backward y)) y ≤ bound
  /-- Backward is coarsely surjective. -/
  coarse_surj' : ∀ x, MX.dist (backward (forward x)) x ≤ bound

/-- A quasi-isometry is a coarse equivalence. -/
noncomputable def toCoarse {X : Type u} {Y : Type v} {MX : MetricData X}
    {MY : MetricData Y} {lam eps : Nat} (qi : QuasiIsometry MX MY lam eps) :
    CoarseEquivalence MX MY where
  forward := qi.forward.toFun
  backward := qi.backward.toFun
  forward_control r := ⟨lam * r + eps, fun x₁ x₂ h =>
    (qi.forward.upper_bound x₁ x₂).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)⟩
  backward_control r := ⟨lam * r + eps, fun y₁ y₂ h =>
    (qi.backward.upper_bound y₁ y₂).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)⟩
  bound := qi.coarseBound
  coarse_surj := qi.forward_backward
  coarse_surj' := qi.backward_forward

/-! ## Lipschitz Maps -/

/-- A Lipschitz map with constant L. -/
structure LipschitzMap {X : Type u} {Y : Type v}
    (MX : MetricData X) (MY : MetricData Y) (L : Nat) where
  /-- Underlying function. -/
  toFun : X → Y
  /-- Lipschitz condition. -/
  lipschitz : ∀ x₁ x₂, MY.dist (toFun x₁) (toFun x₂) ≤ L * MX.dist x₁ x₂

namespace LipschitzMap

variable {X : Type u} {Y : Type v}
variable {MX : MetricData X} {MY : MetricData Y}

/-- Identity is a 1-Lipschitz map. -/
noncomputable def id (M : MetricData X) : LipschitzMap M M 1 where
  toFun := fun x => x
  lipschitz := by
    intro x₁ x₂
    simp

/-- The composite of Lipschitz maps; the constants multiply. -/
noncomputable def comp {Z : Type w} {MZ : MetricData Z} {L L' : Nat}
    (g : LipschitzMap MY MZ L') (f : LipschitzMap MX MY L) : LipschitzMap MX MZ (L' * L) where
  toFun := fun x => g.toFun (f.toFun x)
  lipschitz x₁ x₂ := by
    rw [Nat.mul_assoc]
    exact (g.lipschitz _ _).trans (Nat.mul_le_mul_left _ (f.lipschitz x₁ x₂))

end LipschitzMap

/-! ## The discrete metric -/

/-- Different points have distance one. -/
noncomputable def discreteMetric (A : Type u) [DecidableEq A] : MetricData A where
  dist a b := if a = b then 0 else 1
  dist_self a := Path.stepChain (if_pos rfl)
  dist_comm a b := Path.stepChain (by simp [eq_comm])
  dist_triangle a b c := by
    by_cases hab : a = b
    · simp [hab]
    · simp only [if_neg hab]; split <;> omega

theorem discrete_neq {A : Type u} [DecidableEq A] {a b : A} (h : a ≠ b) :
    (discreteMetric A).dist a b = 1 :=
  if_neg h

theorem discreteMetric_separated (A : Type u) [DecidableEq A] :
    (discreteMetric A).Separated := by
  intro a b h
  by_cases hab : a = b
  · exact hab
  · rw [discrete_neq hab] at h; exact absurd h Nat.one_ne_zero

/-! ## Balls -/

/-- The open ball of radius `r`. -/
def MetricBall {X : Type u} (M : MetricData X) (center : X) (r : Nat) : X → Prop :=
  fun x => M.dist center x < r

theorem center_in_ball {X : Type u} (M : MetricData X) (a : X) {r : Nat} (hr : 0 < r) :
    MetricBall M a r a := by
  simpa [MetricBall] using hr

theorem ball_subset {X : Type u} (M : MetricData X) (a : X) {r s : Nat} (hrs : r ≤ s)
    (x : X) (hx : MetricBall M a r x) : MetricBall M a s x :=
  Nat.lt_of_lt_of_le hx hrs

/-- If all distances are at most `B`, the ball of radius `B + 1` is the whole space. -/
theorem bounded_ball_contains {X : Type u} (M : MetricData X) {B : Nat}
    (hB : ∀ x y, M.dist x y ≤ B) (a x : X) : MetricBall M a (B + 1) x :=
  Nat.lt_succ_of_le (hB a x)

/-! ## Isometries -/

/-- A map that keeps all distances. -/
structure PathIsometry {X : Type u} {Y : Type v}
    (MX : MetricData X) (MY : MetricData Y) (f : X → Y) : Prop where
  iso : ∀ x₁ x₂, MY.dist (f x₁) (f x₂) = MX.dist x₁ x₂

theorem isometry_comp {X : Type u} {Y : Type v} {Z : Type w}
    {MX : MetricData X} {MY : MetricData Y} {MZ : MetricData Z} {f : X → Y} {g : Y → Z}
    (hf : PathIsometry MX MY f) (hg : PathIsometry MY MZ g) :
    PathIsometry MX MZ (g ∘ f) :=
  ⟨fun x₁ x₂ => (hg.iso _ _).trans (hf.iso x₁ x₂)⟩

/-- An isometry as a Lipschitz map with constant one. -/
noncomputable def PathIsometry.toLipschitzMap {X : Type u} {Y : Type v}
    {MX : MetricData X} {MY : MetricData Y} {f : X → Y} (h : PathIsometry MX MY f) :
    LipschitzMap MX MY 1 where
  toFun := f
  lipschitz x₁ x₂ := by rw [h.iso, Nat.one_mul]

/-! ## Completeness -/

/-- A Cauchy sequence. -/
structure MetricCauchy {X : Type u} (M : MetricData X) where
  seq : Nat → X
  cauchy : ∀ eps : Nat, 0 < eps → ∃ N, ∀ n m, N ≤ n → N ≤ m → M.dist (seq n) (seq m) < eps

/-- The sequence `s` converges to `lim`. -/
def MetricConverges {X : Type u} (M : MetricData X) (s : Nat → X) (lim : X) : Prop :=
  ∀ eps : Nat, 0 < eps → ∃ N, ∀ n, N ≤ n → M.dist (s n) lim < eps

/-- Every Cauchy sequence has a limit. -/
def MetricComplete {X : Type u} (M : MetricData X) : Prop :=
  ∀ c : MetricCauchy M, ∃ lim, MetricConverges M c.seq lim

/-- Every such metric is complete: from some index on, the terms of a Cauchy sequence are at
distance less than one, so at distance zero, and any of them is a limit. -/
theorem metricComplete {X : Type u} (M : MetricData X) : MetricComplete M := by
  intro c
  obtain ⟨N, hN⟩ := c.cauchy 1 Nat.one_pos
  refine ⟨c.seq N, fun eps heps => ⟨N, fun n hn => ?_⟩⟩
  exact Nat.lt_of_lt_of_le (hN n N hn (Nat.le_refl N)) heps

/-! ## Nets in Metric Spaces -/

/-- An R-net in a metric space: a subset where every point is within R of
    some net point. -/
structure Net {X : Type u} (M : MetricData X) (R : Nat) where
  /-- Predicate determining net points. -/
  isNetPoint : X → Prop
  /-- Covering property: every point is within R of a net point. -/
  covering : ∀ x, ∃ p, isNetPoint p ∧ M.dist x p ≤ R

/-- An R-separated net: net points are pairwise at least R apart. -/
structure SeparatedNet {X : Type u} (M : MetricData X) (R : Nat)
    extends Net M R where
  /-- Separation property: distinct net points are at least R apart. -/
  separated : ∀ p q, isNetPoint p → isNetPoint q → M.dist p q < R → Path p q

/-! ## The Milnor-Švarc lemma -/

section MilnorSvarc

variable {X : Type u} (MX : MetricData X) {G : Type v} [Group G] [MulAction G X]

/-- The group acts by isometries. -/
def ActsByIsometries (G : Type v) [Group G] [MulAction G X] : Prop :=
  ∀ (g : G) (x y : X), Nonempty (Path (MX.dist (g • x) (g • y)) (MX.dist x y))

/-- The elements that move `x₀` by at most `r`. -/
def shortElements (G : Type v) [Group G] [MulAction G X] (x₀ : X) (r : Nat) : Set G :=
  { g | MX.dist x₀ (g • x₀) ≤ r }

variable {MX} {x₀ : X} {R : Nat}

theorem dist_smul (hi : ActsByIsometries MX G) (g h : G) (x : X) :
    MX.dist (g • x) (h • x) = MX.dist x ((g⁻¹ * h) • x) := by
  obtain ⟨p⟩ := hi g⁻¹ (g • x) (h • x)
  rw [← p.toEq, smul_smul, smul_smul, inv_mul_cancel, one_smul]

theorem inv_mem_short (hi : ActsByIsometries MX G) {r : Nat} {g : G}
    (hg : g ∈ shortElements MX G x₀ r) : g⁻¹ ∈ shortElements MX G x₀ r := by
  have h := dist_smul hi g 1 x₀
  rw [one_smul, mul_one, MX.dist_comm_eq] at h
  show MX.dist x₀ (g⁻¹ • x₀) ≤ r
  rw [← h]
  exact hg

/-- A product of `n` elements that move `x₀` by at most `r` moves it by at most `r * n`. -/
theorem dist_prod_le (hi : ActsByIsometries MX G) {r : Nat} (l : List G)
    (hl : ∀ s ∈ l, s ∈ shortElements MX G x₀ r) :
    MX.dist x₀ (l.prod • x₀) ≤ r * l.length := by
  induction l with
  | nil => rw [List.prod_nil, one_smul, MX.dist_self_eq]; exact Nat.zero_le _
  | cons s l ih =>
      have h₁ := ih fun t ht => hl t (List.mem_cons_of_mem _ ht)
      have h₂ : MX.dist x₀ (s • x₀) ≤ r := hl s List.mem_cons_self
      have h₃ := MX.dist_triangle x₀ (s • x₀) ((s * l.prod) • x₀)
      rw [dist_smul hi, inv_mul_cancel_left] at h₃
      rw [List.prod_cons, List.length_cons, Nat.mul_succ]
      omega

/-- If the orbit of `x₀` comes within `R` of every point of a geodesic space, then `g` is a product
of `d(x₀, g x₀) + 1` elements that move `x₀` by at most `2R + 1`. -/
theorem exists_word (hg : IsGeodesic MX) (hi : ActsByIsometries MX G)
    (hR : ∀ x, ∃ g : G, MX.dist x (g • x₀) ≤ R) (g : G) :
    ∃ l : List G, l.length = MX.dist x₀ (g • x₀) + 1 ∧
      (∀ s ∈ l, s ∈ shortElements MX G x₀ (2 * R + 1)) ∧ l.prod = g := by
  obtain ⟨p, hp₀, hp₁, hp⟩ := hg x₀ (g • x₀)
  have key : ∀ i, i ≤ MX.dist x₀ (g • x₀) → ∀ h : G, MX.dist (p i) (h • x₀) ≤ R →
      ∃ l : List G, l.length = i + 1 ∧
        (∀ s ∈ l, s ∈ shortElements MX G x₀ (2 * R + 1)) ∧ l.prod = h := by
    intro i
    induction i with
    | zero =>
        intro _ h hh
        rw [hp₀] at hh
        refine ⟨[h], rfl, fun s hs => ?_, List.prod_singleton⟩
        rw [List.mem_singleton.1 hs]
        show MX.dist x₀ (h • x₀) ≤ 2 * R + 1
        omega
    | succ i ih =>
        intro hi' h hh
        obtain ⟨k, hk⟩ := hR (p i)
        obtain ⟨l, hl, hs, hprod⟩ := ih (by omega) k hk
        refine ⟨l ++ [k⁻¹ * h], by rw [List.length_append, hl]; rfl, fun s hs' => ?_, by
          rw [List.prod_append, hprod, List.prod_singleton, mul_inv_cancel_left]⟩
        rcases List.mem_append.1 hs' with hs' | hs'
        · exact hs s hs'
        · rw [List.mem_singleton.1 hs']
          show MX.dist x₀ ((k⁻¹ * h) • x₀) ≤ 2 * R + 1
          rw [← dist_smul hi]
          have h₁ := MX.dist_triangle (k • x₀) (p i) (h • x₀)
          have h₂ := MX.dist_triangle (p i) (p (i + 1)) (h • x₀)
          have h₃ := hp i (by omega)
          rw [MX.dist_comm_eq (k • x₀) (p i)] at h₁
          omega
  refine key _ (Nat.le_refl _) g ?_
  rw [hp₁, MX.dist_self_eq]
  exact Nat.zero_le _

/-- The lengths of the words in `S` for `g`. -/
def wordLengths (S : Set G) (g : G) : Set Nat :=
  { n | ∃ l : List G, l.length = n ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = g }

/-- The length of a shortest word in `S` for `g`. -/
noncomputable def wordLength (S : Set G) (g : G) : Nat := sInf (wordLengths S g)

theorem wordLength_inv_le {S : Set G} (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hw : ∀ g, (wordLengths S g).Nonempty)
    (g : G) : wordLength S g⁻¹ ≤ wordLength S g := by
  obtain ⟨l, hl, hs, hp⟩ := Nat.sInf_mem (hw g)
  refine Nat.sInf_le ⟨(l.map (·⁻¹)).reverse, ?_, ?_, ?_⟩
  · rw [List.length_reverse, List.length_map, hl]
    rfl
  · intro s hs'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hs')
    exact hS t (hs t ht)
  · rw [← List.prod_inv_reverse, hp]

/-- The word metric of a symmetric set of generators. -/
noncomputable def wordMetric (S : Set G) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hw : ∀ g, (wordLengths S g).Nonempty) : MetricData G where
  dist g h := wordLength S (g⁻¹ * h)
  dist_self g := Path.stepChain (by
    rw [inv_mul_cancel]
    exact Nat.le_zero.1 (Nat.sInf_le ⟨[], rfl, fun _ h => absurd h List.not_mem_nil,
      List.prod_nil⟩))
  dist_comm g h := Path.stepChain (by
    have e : (g⁻¹ * h)⁻¹ = h⁻¹ * g := by rw [mul_inv_rev, inv_inv]
    refine Nat.le_antisymm ?_ ?_
    · have := wordLength_inv_le hS hw (h⁻¹ * g)
      rwa [← e, inv_inv, e] at this
    · rw [← e]
      exact wordLength_inv_le hS hw _)
  dist_triangle g h k := by
    obtain ⟨l₁, hl₁, hs₁, hp₁⟩ := Nat.sInf_mem (hw (g⁻¹ * h))
    obtain ⟨l₂, hl₂, hs₂, hp₂⟩ := Nat.sInf_mem (hw (h⁻¹ * k))
    refine Nat.sInf_le ⟨l₁ ++ l₂, ?_, ?_, ?_⟩
    · rw [List.length_append, hl₁, hl₂]
      rfl
    · intro s hs
      exact (List.mem_append.1 hs).elim (hs₁ s) (hs₂ s)
    · rw [List.prod_append, hp₁, hp₂, mul_assoc, mul_inv_cancel_left]

/-- The Milnor-Švarc lemma. If `G` acts by isometries on a geodesic space and the orbit of `x₀`
comes within `R` of every point, then the orbit map is a quasi-isometry for the word metric of the
elements that move `x₀` by at most `2R + 1`. -/
theorem milnorSvarc (hg : IsGeodesic MX) (hi : ActsByIsometries MX G)
    (hR : ∀ x, ∃ g : G, MX.dist x (g • x₀) ≤ R) :
    ∃ (hS : ∀ s ∈ shortElements MX G x₀ (2 * R + 1), s⁻¹ ∈ shortElements MX G x₀ (2 * R + 1))
      (hw : ∀ g, (wordLengths (shortElements MX G x₀ (2 * R + 1)) g).Nonempty)
      (qi : QuasiIsometry (wordMetric _ hS hw) MX (2 * R + 1) (2 * R + 1)),
      ∀ g, qi.forward.toFun g = g • x₀ := by
  have hS : ∀ s ∈ shortElements MX G x₀ (2 * R + 1), s⁻¹ ∈ shortElements MX G x₀ (2 * R + 1) :=
    fun s hs => inv_mem_short hi hs
  have hw : ∀ g, (wordLengths (shortElements MX G x₀ (2 * R + 1)) g).Nonempty := fun g =>
    let ⟨l, h⟩ := exists_word hg hi hR g
    ⟨_, l, h⟩
  have upper : ∀ g h : G, MX.dist (g • x₀) (h • x₀) ≤
      (2 * R + 1) * wordLength (shortElements MX G x₀ (2 * R + 1)) (g⁻¹ * h) := by
    intro g h
    obtain ⟨l, hl, hs, hp⟩ := Nat.sInf_mem (hw (g⁻¹ * h))
    have := dist_prod_le hi l hs
    rw [hp, hl, ← dist_smul hi] at this
    exact this
  have lower : ∀ g h : G, wordLength (shortElements MX G x₀ (2 * R + 1)) (g⁻¹ * h) ≤
      MX.dist (g • x₀) (h • x₀) + 1 := by
    intro g h
    rw [dist_smul hi]
    exact Nat.sInf_le (exists_word hg hi hR _)
  have mul_ge : ∀ n : Nat, n ≤ (2 * R + 1) * n := fun n => Nat.le_mul_of_pos_left n (by omega)
  choose c hc using hR
  refine ⟨hS, hw,
    { forward :=
        { toFun := fun g => g • x₀
          upper_bound := fun g h => (upper g h).trans (Nat.le_add_right _ _)
          lower_bound := fun g h => ?_ }
      backward :=
        { toFun := c
          upper_bound := fun x y => ?_
          lower_bound := fun x y => ?_ }
      coarseBound := R + 1
      forward_backward := fun x => ?_
      backward_forward := fun g => ?_ }, fun _ => rfl⟩
  · have h₁ := lower g h
    have h₂ := mul_ge (MX.dist (g • x₀) (h • x₀))
    show wordLength _ (g⁻¹ * h) ≤ _
    omega
  · have h₁ := lower (c x) (c y)
    have h₂ := mul_ge (MX.dist x y)
    have h₃ := MX.dist_triangle (c x • x₀) x (c y • x₀)
    have h₄ := MX.dist_triangle x y (c y • x₀)
    have h₅ := hc x
    have h₆ := hc y
    rw [MX.dist_comm_eq (c x • x₀) x] at h₃
    show wordLength _ ((c x)⁻¹ * c y) ≤ _
    omega
  · have h₁ := upper (c x) (c y)
    have h₃ := MX.dist_triangle x (c x • x₀) y
    have h₄ := MX.dist_triangle (c x • x₀) (c y • x₀) y
    have h₅ := hc x
    have h₆ := hc y
    rw [MX.dist_comm_eq (c y • x₀) y] at h₄
    show MX.dist x y ≤ (2 * R + 1) * wordLength _ ((c x)⁻¹ * c y) + (2 * R + 1)
    omega
  · have h₁ := hc x
    rw [MX.dist_comm_eq] at h₁
    show MX.dist (c x • x₀) x ≤ R + 1
    omega
  · have h₁ := lower (c (g • x₀)) g
    have h₂ := hc (g • x₀)
    rw [MX.dist_comm_eq] at h₂
    show wordLength _ ((c (g • x₀))⁻¹ * g) ≤ R + 1
    omega

/-- If moreover only finitely many elements move `x₀` by a bounded distance, the group is finitely
generated. -/
theorem fg_of_proper (hg : IsGeodesic MX) (hi : ActsByIsometries MX G)
    (hR : ∀ x, ∃ g : G, MX.dist x (g • x₀) ≤ R)
    (hp : (shortElements MX G x₀ (2 * R + 1)).Finite) : Group.FG G := by
  rw [Group.fg_iff]
  refine ⟨_, ?_, hp⟩
  rw [eq_top_iff]
  intro g _
  obtain ⟨l, -, hs, rfl⟩ := exists_word hg hi hR g
  exact list_prod_mem fun s h => Subgroup.subset_closure (hs s h)

end MilnorSvarc

/-- The trivial group acts on the natural numbers by isometries, and every point is a translate of
itself. No metric on the group is quasi-isometric to the natural numbers. So the condition that
every point is near a translate of itself can't replace the one on the orbit of `x₀`. -/
theorem near_own_translates_not_enough (M : MetricData Unit) (lam eps : Nat) :
    IsEmpty (QuasiIsometry M natMetric lam eps) := by
  refine ⟨fun qi => ?_⟩
  have h := qi.backward.lower_bound 0 (eps + 1)
  rw [Subsingleton.elim (qi.backward.toFun 0) (qi.backward.toFun (eps + 1)), M.dist_self_eq,
    Nat.mul_zero] at h
  have h' : (0 - (eps + 1)) + (eps + 1 - 0) ≤ 0 + eps := h
  omega

/-! ## Quasi-Geodesic Stability -/

/-- Quasi-geodesic stability: in a δ-hyperbolic space, quasi-geodesics with
    the same endpoints fellow-travel. -/
noncomputable def QuasiGeodesicStability {X : Type u} (H : DeltaHyperbolic X)
    (lam eps : Nat) : Prop :=
  ∃ R : Nat,
    ∀ (qg₁ qg₂ : QuasiGeodesic H.toMetricData lam eps),
      Path (qg₁.point ⟨0, Nat.zero_lt_succ _⟩) (qg₂.point ⟨0, Nat.zero_lt_succ _⟩) →
      Path (qg₁.point ⟨qg₁.len, Nat.lt_succ_of_le (Nat.le_refl _)⟩)
        (qg₂.point ⟨qg₂.len, Nat.lt_succ_of_le (Nat.le_refl _)⟩) →
      ∀ (i : Fin (qg₁.len + 1)),
        ∃ (j : Fin (qg₂.len + 1)),
          H.toMetricData.dist (qg₁.point i) (qg₂.point j) ≤ R

end QuasiIsometry
end Topology
end Path
end ComputationalPaths
