/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 3-Manifold Topology

This module formalizes 3-manifold topology using the computational paths
framework. We define Heegaard decompositions of genus one, connected sums,
torus bundles, Seifert manifolds with three exceptional fibres, and integral
surgery on links with two components, and compute their first homology.

## Mathematical Background

The study of 3-manifolds is organized around decomposition theorems:
- **Heegaard decomposition**: every closed orientable 3-manifold is a
  union of two handlebodies glued along their boundary
- **Prime decomposition** (Kneser-Milnor): unique factorization into
  prime 3-manifolds via connected sum
- **Geometries** (Thurston): a torus bundle and a Seifert manifold carry one of
  the eight geometries, which can be read off from numerical invariants
- **Dehn surgery**: constructing 3-manifolds by removing a solid torus
  neighborhood of a knot and regluing with a twist

## Main results

- `HeegaardGluing.relation_iff`: the first homology of a lens space is cyclic, and
  `trivial_iff` says when it is zero
- `lens_five_distinct`: the lens spaces `L(5,1)` and `L(5,2)` have the same homology, and
  their gluings are not equivalent
- `h1Order_connectedSum`: the order of the homology is multiplicative, and
  `projective_sum_ne_lens` tells `L(2,1) # L(2,1)` from `L(4,1)`
- `TorusBundle.fixed_iff`: the monodromy fixes a class exactly if its trace is 2
- `sphericalTriple_iff`: the triples of multiplicities with positive orbifold characteristic
- `KirbyStep.orderPath`: handle slides keep the order of the homology

## References

- Hempel, "3-Manifolds"
- Jaco, "Lectures on Three-Manifold Topology"
- Thurston, "Three-Dimensional Geometry and Topology"
- Scott, "The geometries of 3-manifolds"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace ThreeManifolds

/-! ## Heegaard decompositions of genus one -/

/-- Two solid tori glued along their boundary.  The meridian of the second one is glued to
the curve `a μ + c λ`, where `μ` and `λ` are the meridian and the longitude of the first
one. -/
@[ext] structure HeegaardGluing where
  /-- The coefficient of the meridian. -/
  a : Int
  /-- The meridian part of the image of the longitude. -/
  b : Int
  /-- The coefficient of the longitude. -/
  c : Int
  /-- The longitude part of the image of the longitude. -/
  d : Int
  /-- The gluing map keeps the orientation.  This is a proposition, so that two gluings with
  the same matrix are equal. -/
  det : a * d - b * c = 1

namespace HeegaardGluing

/-- A curve on the torus is zero in the homology of the manifold: it is a combination of the
two meridians. -/
def Relation (g : HeegaardGluing) (v : Int × Int) : Prop :=
  ∃ m n : Int, v = (m + n * g.a, n * g.c)

/-- The homology is cyclic: only the coefficient of the longitude counts, modulo `c`. -/
theorem relation_iff (g : HeegaardGluing) (v : Int × Int) : g.Relation v ↔ g.c ∣ v.2 := by
  constructor
  · rintro ⟨m, n, rfl⟩
    exact Dvd.intro_left n rfl
  · rintro ⟨n, hn⟩
    exact ⟨v.1 - n * g.a, n, Prod.ext (by ring) (by rw [hn]; ring)⟩

/-- The order of the first homology, with 0 for an infinite group. -/
def h1Order (g : HeegaardGluing) : Nat :=
  g.c.natAbs

/-- The homology is zero exactly if the order is 1. -/
theorem trivial_iff (g : HeegaardGluing) : (∀ v, g.Relation v) ↔ g.h1Order = 1 := by
  constructor
  · intro h
    exact Int.natAbs_eq_iff.2 (Int.isUnit_iff.1 (isUnit_of_dvd_one ((g.relation_iff (0,
      1)).1 (h _))))
  · intro h v
    rw [relation_iff]
    exact (Int.natAbs_dvd.1 (by rw [show g.c.natAbs = 1 from h]; exact one_dvd _))

/-- The change of a gluing by a map of one of the solid tori, or by exchanging them. -/
inductive HeegaardStep : HeegaardGluing → HeegaardGluing → Type
  /-- A twist of the first solid torus along its meridian disc. -/
  | twistFirst (g : HeegaardGluing) (k : Int) (h : (g.a + k * g.c) * g.d -
      (g.b + k * g.d) * g.c = 1) :
      HeegaardStep g ⟨g.a + k * g.c, g.b + k * g.d, g.c, g.d, h⟩
  /-- A twist of the second solid torus. -/
  | twistSecond (g : HeegaardGluing) (k : Int) (h : g.a * (g.d + k * g.c) -
      (g.b + k * g.a) * g.c = 1) :
      HeegaardStep g ⟨g.a, g.b + k * g.a, g.c, g.d + k * g.c, h⟩
  /-- The solid tori are exchanged. -/
  | exchange (g : HeegaardGluing) (h : g.d * g.a - -g.b * -g.c = 1) :
      HeegaardStep g ⟨g.d, -g.b, -g.c, g.a, h⟩

/-- The order of the homology doesn't change. -/
noncomputable def HeegaardStep.orderPath {g h : HeegaardGluing} (s : HeegaardStep g h) :
    Path g.h1Order h.h1Order :=
  Path.stepChain (by
    cases s with
    | twistFirst => rfl
    | twistSecond => rfl
    | exchange => exact (Int.natAbs_neg g.c).symm)

/-- The coefficient of the meridian is a square modulo that of the longitude.  This is a
property of the linking form of the lens space. -/
def LinkingSquare (g : HeegaardGluing) : Prop :=
  ∃ x y : Int, g.a = x * x + y * g.c

/-- It doesn't change either. -/
theorem HeegaardStep.linking_iff {g h : HeegaardGluing} (s : HeegaardStep g h) :
    g.LinkingSquare ↔ h.LinkingSquare := by
  cases s with
  | twistFirst k h =>
      constructor
      · rintro ⟨x, y, e⟩
        exact ⟨x, y + k, by
          show g.a + k * g.c = x * x + (y + k) * g.c
          linear_combination e⟩
      · rintro ⟨x, y, e⟩
        have e' : g.a + k * g.c = x * x + y * g.c := e
        exact ⟨x, y - k, by linear_combination e'⟩
  | twistSecond k h => exact Iff.rfl
  | exchange h =>
      have hd := g.det
      constructor
      · rintro ⟨x, y, e⟩
        refine ⟨g.d * x, g.d * g.b - g.d * g.d * y, ?_⟩
        show g.d = g.d * x * (g.d * x) + (g.d * g.b - g.d * g.d * y) * -g.c
        linear_combination (-g.d) * hd + g.d * g.d * e
      · rintro ⟨x, y, e⟩
        have e' : g.d = x * x + y * -g.c := e
        refine ⟨g.a * x, -(g.a * g.b) - g.a * g.a * y, ?_⟩
        linear_combination (-g.a) * hd + g.a * g.a * e'

/-- Gluings that are connected by steps. -/
inductive HeegaardEquiv : HeegaardGluing → HeegaardGluing → Prop
  /-- Every gluing is equivalent to itself. -/
  | refl (g : HeegaardGluing) : HeegaardEquiv g g
  /-- A step forwards. -/
  | step {g h k : HeegaardGluing} : HeegaardStep g h → HeegaardEquiv h k → HeegaardEquiv g k
  /-- A step backwards. -/
  | back {g h k : HeegaardGluing} : HeegaardStep h g → HeegaardEquiv h k → HeegaardEquiv g k

/-- Equivalent gluings have the same homology and the same linking property. -/
theorem HeegaardEquiv.invariants {g h : HeegaardGluing} (e : HeegaardEquiv g h) :
    g.h1Order = h.h1Order ∧ (g.LinkingSquare ↔ h.LinkingSquare) := by
  induction e with
  | refl g => exact ⟨rfl, Iff.rfl⟩
  | step s _ ih => exact ⟨s.orderPath.toEq.trans ih.1, s.linking_iff.trans ih.2⟩
  | back s _ ih => exact ⟨s.orderPath.toEq.symm.trans ih.1, s.linking_iff.symm.trans ih.2⟩

/-- The sphere. -/
def sphere : HeegaardGluing :=
  ⟨0, -1, 1, 0, by decide⟩

/-- The product of a sphere and a circle: both meridians are glued. -/
def sphereCircle : HeegaardGluing :=
  ⟨1, 0, 0, 1, by decide⟩

/-- The lens space `L(p,1)`. -/
def lens (p : Nat) : HeegaardGluing :=
  ⟨1, 0, p, 1, by ring⟩

/-- The lens space `L(5,2)`. -/
def lensFiveTwo : HeegaardGluing :=
  ⟨2, 1, 5, 3, by decide⟩

/-- The homology of `L(p,1)` has order `p`. -/
noncomputable def lens_order (p : Nat) : Path (lens p).h1Order p :=
  Path.stepChain (Int.natAbs_natCast p)

/-- Lens spaces with different orders have no equivalent gluings.  `L(1,1)` is the sphere. -/
theorem lens_injective {p q : Nat} (e : HeegaardEquiv (lens p) (lens q)) : p = q :=
  (lens_order p).toEq.symm.trans (e.invariants.1.trans (lens_order q).toEq)

/-- `L(1,1)` is the sphere. -/
theorem lens_one : HeegaardEquiv (lens 1) sphere := by
  have h : (1 + -1 * 1) * 1 - (0 + -1 * 1) * (1 : Int) = 1 := by decide
  have h' : (1 + -1 * 1) * (1 + -1 * 1) - (0 + -1 * 1 + -1 * (1 + -1 * 1)) * (1 : Int) = 1 := by
    decide
  exact HeegaardEquiv.step (HeegaardStep.twistFirst (lens 1) (-1) h)
    (HeegaardEquiv.step
      (HeegaardStep.twistSecond ⟨1 + -1 * 1, 0 + -1 * 1, 1, 1, h⟩ (-1) h')
      (HeegaardEquiv.refl sphere))

/-- The sphere and the product of a sphere and a circle are different. -/
theorem sphere_ne_sphereCircle : ¬ HeegaardEquiv sphere sphereCircle := by
  intro e
  exact absurd e.invariants.1 (by decide)

/-- `L(5,1)` and `L(5,2)` have the same homology, and their gluings are not equivalent: 2 is
not a square modulo 5. -/
theorem lens_five_distinct :
    (lens 5).h1Order = lensFiveTwo.h1Order ∧ ¬ HeegaardEquiv (lens 5) lensFiveTwo := by
  refine ⟨rfl, fun e => ?_⟩
  obtain ⟨x, y, h⟩ := e.invariants.2.1 ⟨1, 0, rfl⟩
  have h1 : (2 : Int) = x * x + y * 5 := h
  have h2 : x * x % 5 = 2 := by omega
  rw [Int.mul_emod] at h2
  have h3 : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases h3 with h3 | h3 | h3 | h3 | h3 <;> rw [h3] at h2 <;> exact absurd h2 (by decide)

end HeegaardGluing

/-! ## Connected sums -/

/-- A connected sum of lens spaces, as the list of its summands. -/
abbrev LensSum : Type := List HeegaardGluing

/-- The order of its first homology. -/
def sumOrder (M : LensSum) : Nat :=
  (M.map HeegaardGluing.h1Order).prod

/-- It is multiplicative. -/
noncomputable def h1Order_connectedSum (M N : LensSum) :
    Path (sumOrder (M ++ N)) (sumOrder M * sumOrder N) :=
  Path.stepChain (by
    unfold sumOrder
    rw [List.map_append, List.prod_append])

/-- The sphere is a neutral summand. -/
noncomputable def sum_sphere (M : LensSum) :
    Path (sumOrder (M ++ [HeegaardGluing.sphere])) (sumOrder M) :=
  Path.trans (h1Order_connectedSum M _) (Path.stepChain (by
    rw [show sumOrder [HeegaardGluing.sphere] = 1 from rfl, Nat.mul_one]))

/-- A connected sum has zero homology only if all summands have. -/
theorem summand_order_one (M : LensSum) (h : sumOrder M = 1) :
    ∀ g ∈ M, g.h1Order = 1 := by
  induction M with
  | nil => exact fun g hg => absurd hg (List.not_mem_nil)
  | cons g M ih =>
      have h1 : g.h1Order * sumOrder M = 1 := h
      intro k hk
      rcases List.mem_cons.1 hk with rfl | hk
      · exact Nat.eq_one_of_mul_eq_one_right h1
      · exact ih (Nat.eq_one_of_mul_eq_one_left h1) k hk

/-- The homology of `L(2,1) # L(2,1)` and that of `L(4,1)` have order 4.  In the first one
twice every class is zero, and in the second one it isn't. -/
theorem projective_sum_ne_lens :
    sumOrder [HeegaardGluing.lens 2, HeegaardGluing.lens 2] = sumOrder [HeegaardGluing.lens 4] ∧
      (∀ v : Int × Int, (HeegaardGluing.lens 2).Relation (2 * v.1, 2 * v.2)) ∧
      ¬ ∀ v : Int × Int, (HeegaardGluing.lens 4).Relation (2 * v.1, 2 * v.2) := by
  refine ⟨rfl, fun v => (HeegaardGluing.relation_iff _ _).2 ⟨v.2, rfl⟩, fun h => ?_⟩
  have h1 : (4 : Int) ∣ 2 * 1 := (HeegaardGluing.relation_iff _ _).1 (h (0, 1))
  exact absurd h1 (by decide)

/-! ## Torus bundles -/

/-- A torus bundle over the circle, by its monodromy. -/
structure TorusBundle where
  /-- First row, first column. -/
  a : Int
  /-- First row, second column. -/
  b : Int
  /-- Second row, first column. -/
  c : Int
  /-- Second row, second column. -/
  d : Int
  /-- The monodromy keeps the orientation. -/
  det : Path (a * d - b * c) 1

namespace TorusBundle

/-- The trace of the monodromy. -/
def trace (M : TorusBundle) : Int := M.a + M.d

/-- The determinant of `A - 1`: up to the sign the order of the homology of the fibre in the
bundle. -/
noncomputable def det_sub_one (M : TorusBundle) :
    Path ((M.a - 1) * (M.d - 1) - M.b * M.c) (2 - M.trace) :=
  Path.stepChain (by
    unfold trace
    linear_combination M.det.toEq)

/-- The monodromy fixes a class that isn't zero exactly if the trace is 2.  Then the first
Betti number of the bundle is at least 2. -/
theorem fixed_iff (M : TorusBundle) :
    (∃ x y : Int, (x ≠ 0 ∨ y ≠ 0) ∧ M.a * x + M.b * y = x ∧ M.c * x + M.d * y = y) ↔
      M.trace = 2 := by
  have hd := M.det_sub_one.toEq
  constructor
  · rintro ⟨x, y, h, h1, h2⟩
    have e1 : (2 - M.trace) * x = 0 := by
      rw [← hd]
      linear_combination (M.d - 1) * h1 - M.b * h2
    have e2 : (2 - M.trace) * y = 0 := by
      rw [← hd]
      linear_combination (M.a - 1) * h2 - M.c * h1
    rcases h with h | h
    · have := (mul_eq_zero.1 e1).resolve_right h
      omega
    · have := (mul_eq_zero.1 e2).resolve_right h
      omega
  · intro h
    rw [h, sub_self] at hd
    by_cases hb : M.b = 0 ∧ M.a = 1
    · refine ⟨0, 1, Or.inr (by decide), by rw [hb.1]; ring, ?_⟩
      have h1 : M.a + M.d = 2 := h
      rw [hb.2] at h1
      linear_combination h1
    · refine ⟨M.b, 1 - M.a, ?_, by ring, by linear_combination -hd⟩
      by_cases h1 : M.b = 0
      · exact Or.inr (fun h2 => hb ⟨h1, by omega⟩)
      · exact Or.inl h1

/-- The geometries of torus bundles. -/
inductive BundleGeometry
  /-- Flat manifolds. -/
  | euclidean
  /-- Nilpotent geometry. -/
  | nil
  /-- Solvable geometry. -/
  | sol
  deriving DecidableEq

/-- The geometry of the bundle: it is solvable if the absolute value of the trace is greater
than 2, and nilpotent if it is 2 and the monodromy is not diagonal. -/
def geometry (M : TorusBundle) : BundleGeometry :=
  if 2 < M.trace.natAbs then .sol
  else if M.trace.natAbs = 2 ∧ ¬ (M.b = 0 ∧ M.c = 0) then .nil else .euclidean

/-- The trace of `P A P⁻¹` is that of `A`, so it doesn't depend on the choice of the fibre
coordinates. -/
noncomputable def trace_conj (M P : TorusBundle) :
    Path ((P.a * M.a + P.b * M.c) * P.d - (P.a * M.b + P.b * M.d) * P.c +
      (-(P.c * M.a + P.d * M.c) * P.b + (P.c * M.b + P.d * M.d) * P.a)) M.trace :=
  Path.stepChain (by
    unfold trace
    linear_combination (M.a + M.d) * P.det.toEq)

/-- The three-dimensional torus. -/
noncomputable def threeTorus : TorusBundle :=
  ⟨1, 0, 0, 1, Path.stepChain (by decide)⟩

/-- The Heisenberg manifold. -/
noncomputable def heisenberg : TorusBundle :=
  ⟨1, 1, 0, 1, Path.stepChain (by decide)⟩

/-- The bundle of the cat map. -/
noncomputable def catMap : TorusBundle :=
  ⟨2, 1, 1, 1, Path.stepChain (by decide)⟩

/-- They have three different geometries. -/
theorem geometries : threeTorus.geometry = .euclidean ∧ heisenberg.geometry = .nil ∧
    catMap.geometry = .sol := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- A solvable bundle has no fixed class. -/
theorem sol_no_fixed (M : TorusBundle) (h : M.geometry = .sol) (x y : Int)
    (h1 : M.a * x + M.b * y = x) (h2 : M.c * x + M.d * y = y) : x = 0 ∧ y = 0 := by
  by_contra hxy
  have ht := M.fixed_iff.1 ⟨x, y, by
    by_cases hx : x = 0
    · exact Or.inr (fun hy => hxy ⟨hx, hy⟩)
    · exact Or.inl hx, h1, h2⟩
  have : M.geometry ≠ .sol := by
    unfold geometry
    rw [ht]
    simp only [show ¬ 2 < (2 : Int).natAbs by decide, if_false]
    split <;> decide
  exact this h

end TorusBundle

/-! ## Seifert manifolds -/

/-- The orbifold Euler characteristic of a sphere with three cone points, multiplied by the
three multiplicities. -/
def orbifoldEuler (a b c : Int) : Int :=
  b * c + a * c + a * b - a * b * c

/-- It is positive exactly for the triples `(2,2,n)`, `(2,3,3)`, `(2,3,4)` and `(2,3,5)`.  The
Seifert manifolds over these spheres have finite fundamental groups or are covered by the
product of a sphere and a line. -/
theorem sphericalTriple_iff (a b c : Int) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    0 < orbifoldEuler a b c ↔ a = 2 ∧ (b = 2 ∨ b = 3 ∧ c ≤ 5) := by
  unfold orbifoldEuler
  constructor
  · intro h
    have h2 : a = 2 := by
      by_contra hne
      have h3 : 3 ≤ a := by omega
      have e1 : 0 ≤ (a - 3) * (b * c) :=
        mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
      have e2 : 0 ≤ (b - a) * c := mul_nonneg (by omega) (by omega)
      have e3 : 0 ≤ (c - a) * b := mul_nonneg (by omega) (by omega)
      linarith
    subst h2
    refine ⟨rfl, ?_⟩
    by_cases hb : b = 2
    · exact Or.inl hb
    · right
      by_cases hb3 : b = 3
      · subst hb3
        exact ⟨rfl, by omega⟩
      · exfalso
        have hc : 4 ≤ c := by omega
        have e1 : 0 ≤ (b - 4) * (c - 2) := mul_nonneg (by omega) (by omega)
        linarith
  · rintro ⟨rfl, rfl | ⟨rfl, hc⟩⟩ <;> omega

/-- A Seifert manifold over the sphere with three exceptional fibres.  An exceptional fibre
has a multiplicity of at least 2, and its fibre invariant is coprime to that.  These conditions
are propositions, so that two manifolds with the same invariants are equal. -/
structure SeifertThree where
  /-- The first multiplicity. -/
  a₁ : Int
  /-- The second multiplicity. -/
  a₂ : Int
  /-- The third multiplicity. -/
  a₃ : Int
  /-- The first fibre invariant. -/
  b₁ : Int
  /-- The second fibre invariant. -/
  b₂ : Int
  /-- The third fibre invariant. -/
  b₃ : Int
  /-- The first fibre is exceptional. -/
  two_le₁ : 2 ≤ a₁
  /-- The second fibre is exceptional. -/
  two_le₂ : 2 ≤ a₂
  /-- The third fibre is exceptional. -/
  two_le₃ : 2 ≤ a₃
  /-- The first fibre invariant is coprime to the multiplicity. -/
  coprime₁ : Int.gcd a₁ b₁ = 1
  /-- The second fibre invariant is coprime to the multiplicity. -/
  coprime₂ : Int.gcd a₂ b₂ = 1
  /-- The third fibre invariant is coprime to the multiplicity. -/
  coprime₃ : Int.gcd a₃ b₃ = 1

/-- The Euler number of the fibration, multiplied by the three multiplicities.  Its absolute
value is the order of the first homology. -/
def SeifertThree.eulerNumber (M : SeifertThree) : Int :=
  M.b₁ * M.a₂ * M.a₃ + M.a₁ * M.b₂ * M.a₃ + M.a₁ * M.a₂ * M.b₃

/-- The fibre invariants can be changed by multiples of the multiplicities, if the sum of the
changes is 0. -/
def SeifertThree.shift (M : SeifertThree) (k l : Int) : SeifertThree :=
  { M with
    b₁ := M.b₁ + k * M.a₁
    b₂ := M.b₂ + l * M.a₂
    b₃ := M.b₃ - (k + l) * M.a₃
    coprime₁ := (Int.gcd_add_mul_right_right _ _ _).trans M.coprime₁
    coprime₂ := (Int.gcd_add_mul_right_right _ _ _).trans M.coprime₂
    coprime₃ := (Int.gcd_sub_mul_right_right _ _ _).trans M.coprime₃ }

/-- This keeps the Euler number. -/
noncomputable def SeifertThree.eulerNumber_shift (M : SeifertThree) (k l : Int) :
    Path (M.shift k l).eulerNumber M.eulerNumber :=
  Path.stepChain (by
    show (M.b₁ + k * M.a₁) * M.a₂ * M.a₃ + M.a₁ * (M.b₂ + l * M.a₂) * M.a₃ +
      M.a₁ * M.a₂ * (M.b₃ - (k + l) * M.a₃) =
        M.b₁ * M.a₂ * M.a₃ + M.a₁ * M.b₂ * M.a₃ + M.a₁ * M.a₂ * M.b₃
    ring)

/-- The six geometries of closed Seifert manifolds. -/
inductive SeifertGeometry
  /-- Spherical geometry. -/
  | spherical
  /-- The product of a sphere and a line. -/
  | sphereLine
  /-- Flat geometry. -/
  | euclidean
  /-- Nilpotent geometry. -/
  | nil
  /-- The product of the hyperbolic plane and a line. -/
  | hyperbolicLine
  /-- The universal cover of `SL(2,ℝ)`. -/
  | sl2
  deriving DecidableEq

/-- The geometry, by the signs of the orbifold characteristic and of the Euler number. -/
def SeifertThree.geometry (M : SeifertThree) : SeifertGeometry :=
  let χ := orbifoldEuler M.a₁ M.a₂ M.a₃
  if 0 < χ then (if M.eulerNumber = 0 then .sphereLine else .spherical)
  else if χ = 0 then (if M.eulerNumber = 0 then .euclidean else .nil)
  else (if M.eulerNumber = 0 then .hyperbolicLine else .sl2)

/-- The Poincaré sphere. -/
def poincareSphere : SeifertThree :=
  ⟨2, 3, 5, 1, 1, -4, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The Brieskorn sphere with multiplicities 2, 3 and 7. -/
def brieskornSphere : SeifertThree :=
  ⟨2, 3, 7, 1, 1, -6, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Both have zero first homology, and their geometries are different. -/
theorem homology_spheres :
    poincareSphere.eulerNumber.natAbs = 1 ∧ brieskornSphere.eulerNumber.natAbs = 1 ∧
      poincareSphere.geometry = .spherical ∧ brieskornSphere.geometry = .sl2 := by
  decide

/-! ## Integral surgery -/

/-- Integral surgery on a link with two components: the framings and the linking number. -/
structure IntegerSurgery where
  /-- The first framing. -/
  framing₁ : Int
  /-- The second framing. -/
  framing₂ : Int
  /-- The linking number. -/
  linking : Int

/-- The determinant of the linking matrix.  Its absolute value is the order of the first
homology. -/
def IntegerSurgery.determinant (L : IntegerSurgery) : Int :=
  L.framing₁ * L.framing₂ - L.linking * L.linking

/-- The Kirby moves that keep the number of components. -/
inductive KirbyStep : IntegerSurgery → IntegerSurgery → Type
  /-- The first handle slides over the second one. -/
  | slide (L : IntegerSurgery) :
      KirbyStep L ⟨L.framing₁ + L.framing₂ + 2 * L.linking, L.framing₂,
        L.linking + L.framing₂⟩
  /-- The components are exchanged. -/
  | exchange (L : IntegerSurgery) : KirbyStep L ⟨L.framing₂, L.framing₁, L.linking⟩
  /-- The orientation of a component is reversed. -/
  | reverse (L : IntegerSurgery) : KirbyStep L ⟨L.framing₁, L.framing₂, -L.linking⟩

/-- They keep the determinant. -/
noncomputable def KirbyStep.orderPath {L M : IntegerSurgery} (s : KirbyStep L M) :
    Path L.determinant M.determinant :=
  Path.stepChain (by
    cases s <;> simp only [IntegerSurgery.determinant] <;> ring)

/-- Surgery on the Hopf link with the framings `p` and `q` gives a lens space with homology
of order `p q - 1`. -/
noncomputable def hopfSurgery (p q : Int) :
    Path (IntegerSurgery.determinant ⟨p, q, 1⟩) (p * q - 1) :=
  Path.stepChain (by
    unfold IntegerSurgery.determinant
    ring)

/-- With the framings 0 it gives a manifold with zero homology, and surgery on the unlink
with these framings doesn't. -/
theorem hopf_ne_unlink :
    (IntegerSurgery.determinant ⟨0, 0, 1⟩).natAbs = 1 ∧
      (IntegerSurgery.determinant ⟨0, 0, 0⟩).natAbs = 0 := by
  decide

end ThreeManifolds
end Topology
end Path
end ComputationalPaths
