/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Topology.HyperbolicGroups
import ComputationalPaths.Path.Topology.QuasiIsometry

/-!
# The Gromov boundary by geodesic rays

Geodesic rays from a base point of a metric space with distances in `ℕ`, the relation that
their Gromov products tend to infinity, and the quotient by it.

## Main results

- `ray_product`, `ray_diverges`, `rayToSeq`: a geodesic ray converges at infinity.
- `rayEquiv_equivalence`: in a δ-hyperbolic space `RayEquiv` is an equivalence relation.
- `toBoundaryAtInfinity`, `toBoundaryAtInfinity_injective`: the map to the boundary defined by
  sequences, and its injectivity for hyperbolic spaces.
- `BoundaryOpen` with `boundaryOpen_univ`, `boundaryOpen_sUnion`, `boundaryOpen_inter`: the
  open sets of the boundary.
- `intBoundary_ne`, `intBoundary_two`: the boundary of the integers has exactly two points.
- `FreeGroupBoundaryPoint`: infinite reduced words, with agreement up to depth `n`.

## References

- Bridson–Haefliger, *Metric Spaces of Non-positive Curvature*, Chapter III.H.3
- Kapovich–Benakli, "Boundaries of hyperbolic groups"
- de Queiroz et al., "Propositional equality, identity types, and direct
  computational paths", SAJL 2016
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace GromovBoundary

open HyperbolicGroups
open QuasiIsometry (intMetric intHyperbolic)

universe u

/-! ## Geodesic Rays -/

/-- A geodesic ray starting at a basepoint. -/
structure GeodesicRay {X : Type u} (M : MetricData X) (basepoint : X) where
  /-- Points along the ray. -/
  point : Nat → X
  /-- The ray starts at the basepoint. -/
  start_eq : Path (point 0) basepoint
  /-- The ray is a geodesic: distance equals parameter distance. -/
  isGeodesic : ∀ m n,
    Path (M.dist (point m) (point n)) (if m ≤ n then n - m else m - n)

/-- A geodesic ray diverges to infinity. -/
theorem ray_diverges {X : Type u} {M : MetricData X} {basepoint : X}
    (r : GeodesicRay M basepoint) :
    ∀ N : Nat, ∃ n : Nat, M.dist basepoint (r.point n) ≥ N := by
  intro N
  refine ⟨N, ?_⟩
  have h := Path.toEq (r.isGeodesic 0 N)
  rw [Path.toEq r.start_eq] at h
  simp at h
  omega

/-- The Gromov product of two points of a ray is the smaller of their parameters. -/
theorem ray_product {X : Type u} {M : MetricData X} {basepoint : X}
    (r : GeodesicRay M basepoint) (i j : Nat) :
    M.gromovProduct basepoint (r.point i) (r.point j) = min i j := by
  have h₀ : ∀ n, M.dist basepoint (r.point n) = n := by
    intro n
    have h := Path.toEq (r.isGeodesic 0 n)
    rw [Path.toEq r.start_eq] at h
    simpa using h
  have h := Path.toEq (r.isGeodesic i j)
  simp only [MetricData.gromovProduct, h₀, h]
  split <;> omega

/-- Convert a geodesic ray to a sequence that converges at infinity. -/
noncomputable def rayToSeq {X : Type u} {M : MetricData X} {basepoint : X}
    (r : GeodesicRay M basepoint) : SeqAtInfinity M basepoint where
  seq := r.point
  diverges N := ⟨N, fun i j hi hj => by rw [ray_product]; omega⟩

/-! ## Equivalence of Geodesic Rays -/

/-- Two geodesic rays are equivalent if their Gromov product diverges
    (i.e. they fellow-travel). -/
noncomputable def RayEquiv {X : Type u} (M : MetricData X) (basepoint : X)
    (r₁ r₂ : GeodesicRay M basepoint) : Prop :=
  ∀ N : Nat, ∃ n₀ : Nat, ∀ n, n ≥ n₀ →
    M.gromovProduct basepoint (r₁.point n) (r₂.point n) ≥ N

/-- Ray equivalence is reflexive. -/
theorem rayEquiv_refl {X : Type u} {M : MetricData X} {basepoint : X}
    (r : GeodesicRay M basepoint) : RayEquiv M basepoint r r := by
  intro N
  refine ⟨N, fun n hn => ?_⟩
  simp [MetricData.gromovProduct]
  have h := Path.toEq (r.isGeodesic 0 n)
  rw [Path.toEq r.start_eq] at h
  simp at h
  omega

/-- Ray equivalence is symmetric. -/
theorem rayEquiv_symm {X : Type u} {M : MetricData X} {basepoint : X}
    {r₁ r₂ : GeodesicRay M basepoint} :
    RayEquiv M basepoint r₁ r₂ → RayEquiv M basepoint r₂ r₁ := by
  intro h N
  obtain ⟨n₀, hn₀⟩ := h N
  exact ⟨n₀, fun n hn => by
    rw [Path.toEq (M.gromovProduct_comm basepoint (r₂.point n) (r₁.point n))]
    exact hn₀ n hn⟩

/-- In a hyperbolic space, ray equivalence is an equivalence relation. -/
theorem rayEquiv_equivalence {X : Type u} (H : DeltaHyperbolic X) (basepoint : X) :
    Equivalence (RayEquiv H.toMetricData basepoint) :=
  have h := seqEquiv_equivalence H basepoint
  { refl := rayEquiv_refl
    symm := rayEquiv_symm
    trans := fun {r₁ r₂ r₃} h₁₂ h₂₃ =>
      h.trans (x := rayToSeq r₁) (y := rayToSeq r₂) (z := rayToSeq r₃) h₁₂ h₂₃ }

/-! ## Gromov Boundary as a Type -/

/-- The Gromov boundary of a metric space as a quotient of geodesic rays
    by the fellow-travelling equivalence. -/
noncomputable def _root_.ComputationalPaths.Path.Topology.GromovBoundary {X : Type u}
    (M : MetricData X) (basepoint : X) : Type u :=
  Quot (RayEquiv M basepoint)

/-- Project a geodesic ray to its boundary class. -/
noncomputable def toBoundaryClass {X : Type u} {M : MetricData X} {basepoint : X}
    (r : GeodesicRay M basepoint) : GromovBoundary M basepoint :=
  Quot.mk _ r

/-- Convert boundary equivalence into a computational path. -/
noncomputable def equiv_boundary_path {X : Type u} {M : MetricData X} {basepoint : X}
    {r₁ r₂ : GeodesicRay M basepoint} (h : RayEquiv M basepoint r₁ r₂) :
    Path (toBoundaryClass r₁) (toBoundaryClass r₂) :=
  Path.stepChain (Quot.sound h)

/-- The map to the boundary defined by sequences that converge at infinity. -/
noncomputable def toBoundaryAtInfinity {X : Type u} {M : MetricData X} {basepoint : X} :
    GromovBoundary M basepoint → BoundaryAtInfinity M basepoint :=
  Quot.lift (fun r => toBoundary (rayToSeq r)) fun _ _ h => Quot.sound h

/-- For a hyperbolic space the map to the boundary at infinity is injective. -/
theorem toBoundaryAtInfinity_injective {X : Type u} (H : DeltaHyperbolic X) (basepoint : X) :
    Function.Injective
      (toBoundaryAtInfinity : GromovBoundary H.toMetricData basepoint → _) := by
  intro x y
  induction x using Quot.ind with
  | _ r =>
    induction y using Quot.ind with
    | _ r' =>
      intro h
      have hgen := Quot.eqvGen_exact (r := seqEquiv H.toMetricData basepoint) h
      rw [(seqEquiv_equivalence H basepoint).eqvGen_iff] at hgen
      exact Quot.sound hgen

/-! ## Topology on the Boundary -/

/-- A basic neighbourhood: a center ray and a bound on the Gromov product. -/
structure BoundaryOpenBall {X : Type u} (M : MetricData X) (basepoint : X) where
  /-- Center ray. -/
  center : GeodesicRay M basepoint
  /-- Radius parameter (minimum Gromov product). -/
  radius : Nat

/-- Membership in a boundary open ball: a ray belongs if its Gromov product
    with the center ray eventually exceeds the radius. -/
noncomputable def BoundaryOpenBall.mem {X : Type u} {M : MetricData X} {basepoint : X}
    (B : BoundaryOpenBall M basepoint) (r : GeodesicRay M basepoint) : Prop :=
  ∃ n₀ : Nat, ∀ n, n ≥ n₀ →
    M.gromovProduct basepoint (B.center.point n) (r.point n) ≥ B.radius

/-- A ball with a smaller radius is larger. -/
theorem BoundaryOpenBall.mem_mono {X : Type u} {M : MetricData X} {basepoint : X}
    {c r : GeodesicRay M basepoint} {m n : Nat} (h : m ≤ n)
    (hr : (BoundaryOpenBall.mk c n).mem r) : (BoundaryOpenBall.mk c m).mem r := by
  obtain ⟨n₀, k⟩ := hr
  exact ⟨n₀, fun i hi => Nat.le_trans h (k i hi)⟩

/-- A subset of the boundary is open if, for each ray `r` in it, some ball around `r` itself
lies in it.  Balls with other centers need not be open for this definition. -/
noncomputable def BoundaryOpen {X : Type u} (M : MetricData X) (basepoint : X)
    (U : GromovBoundary M basepoint → Prop) : Prop :=
  ∀ r : GeodesicRay M basepoint, U (toBoundaryClass r) →
    ∃ N : Nat, ∀ r', (BoundaryOpenBall.mk r N).mem r' → U (toBoundaryClass r')

/-- The whole boundary is open. -/
theorem boundaryOpen_univ {X : Type u} (M : MetricData X) (basepoint : X) :
    BoundaryOpen M basepoint (fun _ => True) :=
  fun _ _ => ⟨0, fun _ _ => trivial⟩

/-- A union of open sets is open. -/
theorem boundaryOpen_sUnion {X : Type u} {M : MetricData X} {basepoint : X} {ι : Sort*}
    {U : ι → GromovBoundary M basepoint → Prop} (h : ∀ i, BoundaryOpen M basepoint (U i)) :
    BoundaryOpen M basepoint (fun x => ∃ i, U i x) := by
  rintro r ⟨i, hi⟩
  obtain ⟨N, k⟩ := h i r hi
  exact ⟨N, fun r' hr' => ⟨i, k r' hr'⟩⟩

/-- The intersection of two open sets is open. -/
theorem boundaryOpen_inter {X : Type u} {M : MetricData X} {basepoint : X}
    {U V : GromovBoundary M basepoint → Prop}
    (hU : BoundaryOpen M basepoint U) (hV : BoundaryOpen M basepoint V) :
    BoundaryOpen M basepoint (fun x => U x ∧ V x) := by
  rintro r ⟨hu, hv⟩
  obtain ⟨m, km⟩ := hU r hu
  obtain ⟨n, kn⟩ := hV r hv
  exact ⟨max m n, fun r' hr' =>
    ⟨km r' (BoundaryOpenBall.mem_mono (Nat.le_max_left m n) hr'),
      kn r' (BoundaryOpenBall.mem_mono (Nat.le_max_right m n) hr')⟩⟩

/-! ## The boundary of the integers -/

/-- The ray `0, 1, 2, ...` in the integers. -/
noncomputable def intRayPos : GeodesicRay intMetric 0 where
  point n := n
  start_eq := Path.stepChain rfl
  isGeodesic m n := Path.stepChain (by
    show ((m : Int) - n).natAbs = _
    split <;> omega)

/-- The ray `0, -1, -2, ...` in the integers. -/
noncomputable def intRayNeg : GeodesicRay intMetric 0 where
  point n := -(n : Int)
  start_eq := Path.stepChain (by simp)
  isGeodesic m n := Path.stepChain (by
    show (-(m : Int) - -(n : Int)).natAbs = _
    split <;> omega)

/-- The Gromov products of the two rays vanish. -/
theorem intRay_product (n : Nat) :
    intMetric.gromovProduct 0 (intRayPos.point n) (intRayNeg.point n) = 0 := by
  show ((0 - (n : Int)).natAbs + (0 - -(n : Int)).natAbs - ((n : Int) - -(n : Int)).natAbs) / 2
    = 0
  omega

/-- The two rays give different boundary points. -/
theorem intBoundary_ne : toBoundaryClass intRayPos ≠ toBoundaryClass intRayNeg := by
  intro h
  have hgen := Quot.eqvGen_exact (r := RayEquiv intMetric 0) h
  have heq : Equivalence (RayEquiv intMetric 0) := rayEquiv_equivalence intHyperbolic 0
  rw [heq.eqvGen_iff] at hgen
  obtain ⟨n₀, k⟩ := hgen 1
  have h₁ := k n₀ (Nat.le_refl _)
  rw [intRay_product] at h₁
  omega

/-- A ray from `0` in the integers runs to one side only. -/
theorem intRay_points (r : GeodesicRay intMetric 0) :
    (∀ n, r.point n = intRayPos.point n) ∨ (∀ n, r.point n = intRayNeg.point n) := by
  have h₀ : ∀ n, (r.point n).natAbs = n := by
    intro n
    have h := Path.toEq (r.isGeodesic 0 n)
    rw [Path.toEq r.start_eq] at h
    change (0 - r.point n).natAbs = _ at h
    simp at h
    omega
  have h₁ : ∀ n, (r.point n - r.point (n + 1)).natAbs = 1 := by
    intro n
    have h := Path.toEq (r.isGeodesic n (n + 1))
    change (r.point n - r.point (n + 1)).natAbs = _ at h
    rw [if_pos (Nat.le_succ n)] at h
    omega
  rcases (show r.point 1 = 1 ∨ r.point 1 = -1 by have := h₀ 1; omega) with h | h
  · left
    have key : ∀ n, r.point (n + 1) = ((n + 1 : Nat) : Int) := by
      intro n
      induction n with
      | zero => exact h
      | succ n ih =>
        have := h₀ (n + 1 + 1)
        have := h₁ (n + 1)
        omega
    intro n
    cases n with
    | zero => exact Path.toEq r.start_eq
    | succ n => exact key n
  · right
    have key : ∀ n, r.point (n + 1) = -((n + 1 : Nat) : Int) := by
      intro n
      induction n with
      | zero => exact h
      | succ n ih =>
        have := h₀ (n + 1 + 1)
        have := h₁ (n + 1)
        omega
    intro n
    cases n with
    | zero => exact (Path.toEq r.start_eq).trans (by simp [intRayNeg])
    | succ n => exact key n

/-- The boundary of the integers has no points besides these two. -/
theorem intBoundary_two (x : GromovBoundary intMetric 0) :
    x = toBoundaryClass intRayPos ∨ x = toBoundaryClass intRayNeg := by
  induction x using Quot.ind with
  | _ r =>
    have key : ∀ s : GeodesicRay intMetric 0, (∀ n, r.point n = s.point n) →
        RayEquiv intMetric 0 r s := by
      intro s hs N
      obtain ⟨n₀, k⟩ := rayEquiv_refl r N
      exact ⟨n₀, fun n hn => hs n ▸ k n hn⟩
    rcases intRay_points r with h | h
    · exact Or.inl (Quot.sound (key _ h))
    · exact Or.inr (Quot.sound (key _ h))

/-! ## Boundary of Free Groups -/
/-- The boundary of a free group on a set of generators is modeled by
    infinite reduced words (sequences of signed generators with no
    adjacent cancellation). -/
structure FreeGroupBoundaryPoint (Gen : Type u) where
  /-- Infinite reduced word. -/
  word : Nat → Algebra.CayleyGraphPaths.SignedGen Gen
  /-- No adjacent cancellation: consecutive generators are not inverses. -/
  reduced : ∀ n, word (n + 1) ≠ Algebra.CayleyGraphPaths.SignedGen.inv (word n)

/-- The boundary of a free group on generators Gen. -/
noncomputable def FreeGroupBoundary (Gen : Type u) : Type u :=
  FreeGroupBoundaryPoint Gen

/-- Two free group boundary points agree up to depth n. -/
noncomputable def freeGroupAgreeUpTo {Gen : Type u}
    (p q : FreeGroupBoundary Gen) (n : Nat) : Prop :=
  ∀ k, k < n → p.word k = q.word k

/-- Agreement up to depth `n` is an equivalence relation. -/
theorem freeGroupAgreeUpTo_equivalence (Gen : Type u) (n : Nat) :
    Equivalence (fun p q : FreeGroupBoundary Gen => freeGroupAgreeUpTo p q n) where
  refl _ _ _ := rfl
  symm h k hk := (h k hk).symm
  trans h h' k hk := (h k hk).trans (h' k hk)

/-- Two words that agree to every depth are equal. -/
theorem freeGroupBoundary_eq_of_agree {Gen : Type u} {p q : FreeGroupBoundary Gen}
    (h : ∀ n, freeGroupAgreeUpTo p q n) : p = q := by
  obtain ⟨w, hw⟩ := p
  obtain ⟨w', hw'⟩ := q
  have e : w = w' := funext fun k => h (k + 1) k (Nat.lt_succ_self k)
  subst e
  rfl

/-- The word `g g g ...`. -/
noncomputable def constantWord {Gen : Type u} (g : Algebra.CayleyGraphPaths.SignedGen Gen) :
    FreeGroupBoundary Gen :=
  ⟨fun _ => g, fun _ => by cases g <;> simp [Algebra.CayleyGraphPaths.SignedGen.inv]⟩

/-- With at least one generator the boundary has two different points, which already differ at
depth one. -/
theorem constantWord_pos_neg {Gen : Type u} (g : Gen) :
    ¬ freeGroupAgreeUpTo (constantWord (.pos g)) (constantWord (.neg g)) 1 := by
  intro h
  have h₀ := h 0 Nat.one_pos
  simp [constantWord] at h₀

end GromovBoundary
end Topology
end Path
end ComputationalPaths
