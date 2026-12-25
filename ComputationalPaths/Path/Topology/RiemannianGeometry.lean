/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Riemannian Geometry

This module formalizes Riemannian geometry using the computational paths
framework, for its algebraic part and for surfaces made of triangles. We define
metrics, the Levi-Civita connection from the derivatives of the metric,
curvature tensors, sectional curvature, geodesics in flat space, and prove the
Gauss-Bonnet theorem for angle defects.

## Mathematical Background

A Riemannian manifold (M, g) is a smooth manifold equipped with a smoothly
varying positive-definite inner product on each tangent space:
- **Levi-Civita connection**: the unique torsion-free metric-compatible connection
- **Curvature tensor**: R(X,Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X,Y]} Z
- **Ricci tensor**: Ric(X,Y) = trace(Z ↦ R(Z,X)Y)
- **Scalar curvature**: S = trace(Ric) = gⁱʲ Ricᵢⱼ
- **Geodesics**: curves of zero acceleration, locally length-minimizing
- **Bianchi identities**: algebraic and differential symmetries of curvature

## Main results

- `LeviCivitaConnection.unique`: a torsion-free metric connection is determined by the
  derivatives of the metric, and `leviCivita` constructs it; `torsion_needed` shows that
  metric connections with torsion are not unique
- `sectional_determines`: the sectional curvature determines the curvature tensor
- `constant_curvature_unique`: a tensor has at most one constant curvature
- `Geodesic.unique`: a geodesic is determined by its start and its velocity
- `gauss_bonnet`, `positive_curvature`: for triangles glued at their corners with
  `2 E = 3 F`, as in a closed surface, the total angle defect is `360` times the Euler
  characteristic, so positive curvature makes that positive

## References

- do Carmo, "Riemannian Geometry"
- Lee, "Riemannian Manifolds: An Introduction to Curvature"
- Petersen, "Riemannian Geometry"
-/

namespace ComputationalPaths
namespace Path
namespace Topology
namespace RiemannianGeometry

universe u

/-! ## Metrics -/

/-- A metric on the tangent vectors at a point. -/
structure RiemannianMetric (V : Type u) [AddCommGroup V] where
  /-- The scalar product. -/
  inner : V →+ V →+ Int
  /-- It is symmetric. -/
  symmetric : ∀ v w, Path (inner v w) (inner w v)
  /-- It is positive definite. -/
  positiveDef : ∀ v, v ≠ 0 → 0 < inner v v

/-- The determinant of the scalar products of two vectors: the square of the area. -/
def RiemannianMetric.gram {V : Type u} [AddCommGroup V] (g : RiemannianMetric V) (v w : V) :
    Int :=
  g.inner v v * g.inner w w - g.inner v w * g.inner v w

/-- Orthogonal vectors that are not 0 span an area. -/
theorem RiemannianMetric.gram_pos {V : Type u} [AddCommGroup V] (g : RiemannianMetric V)
    (v w : V) (hv : v ≠ 0) (hw : w ≠ 0) (h : g.inner v w = 0) : 0 < g.gram v w := by
  unfold RiemannianMetric.gram
  rw [h, mul_zero, sub_zero]
  exact mul_pos (g.positiveDef v hv) (g.positiveDef w hw)

/-- The scalar product of the plane. -/
noncomputable def planeMetric : RiemannianMetric (Int × Int) where
  inner := AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (fun w => v.1 * w.1 + v.2 * w.2) (by
      intro a b
      show v.1 * (a.1 + b.1) + v.2 * (a.2 + b.2) = _
      ring)) (by
    intro a b
    refine AddMonoidHom.ext (fun w => ?_)
    show (a.1 + b.1) * w.1 + (a.2 + b.2) * w.2 =
      (a.1 * w.1 + a.2 * w.2) + (b.1 * w.1 + b.2 * w.2)
    ring)
  symmetric := fun v w => Path.stepChain (by
    show v.1 * w.1 + v.2 * w.2 = w.1 * v.1 + w.2 * v.2
    ring)
  positiveDef := fun v hv => by
    show 0 < v.1 * v.1 + v.2 * v.2
    by_cases h : v.1 = 0
    · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h h2)
      have h3 := mul_self_pos.2 h2
      have h4 := mul_self_nonneg v.1
      linarith
    · have h3 := mul_self_pos.2 h
      have h4 := mul_self_nonneg v.2
      linarith

/-! ## Levi-Civita Connection -/

/-- The Christoffel symbols of a connection in coordinates.  `dg k i j` is the derivative of
`g i j` in the direction `k`, and `gamma i j k` is twice the scalar product of
`∇ᵢ ∂ⱼ` with `∂ₖ`. -/
structure LeviCivitaConnection {ι : Type u} (dg : ι → ι → ι → Int) where
  /-- The symbols. -/
  gamma : ι → ι → ι → Int
  /-- There is no torsion. -/
  torsion_zero : ∀ i j k, Path (gamma i j k) (gamma j i k)
  /-- The connection is compatible with the metric. -/
  metric_compat : ∀ k i j, Path (2 * dg k i j) (gamma k i j + gamma k j i)

/-- Koszul's formula gives the connection. -/
noncomputable def leviCivita {ι : Type u} (dg : ι → ι → ι → Int)
    (h : ∀ k i j, Path (dg k i j) (dg k j i)) : LeviCivitaConnection dg where
  gamma := fun i j k => dg i j k + dg j i k - dg k i j
  torsion_zero := fun i j k => Path.stepChain (by
    rw [(h k i j).toEq]
    ring)
  metric_compat := fun k i j => Path.stepChain (by
    rw [(h j k i).toEq, (h i k j).toEq, (h k j i).toEq]
    ring)

/-- It is the only one. -/
theorem LeviCivitaConnection.unique {ι : Type u} {dg : ι → ι → ι → Int}
    (Γ Γ' : LeviCivitaConnection dg) (i j k : ι) : Γ.gamma i j k = Γ'.gamma i j k := by
  have e : ∀ Δ : LeviCivitaConnection dg,
      2 * Δ.gamma i j k = 2 * dg i j k + 2 * dg j i k - 2 * dg k i j := by
    intro Δ
    rw [(Δ.metric_compat i j k).toEq, (Δ.metric_compat j i k).toEq,
      (Δ.metric_compat k i j).toEq, (Δ.torsion_zero j i k).toEq, (Δ.torsion_zero k i j).toEq,
      (Δ.torsion_zero k j i).toEq]
    ring
  have h1 := e Γ
  have h2 := e Γ'
  linarith

/-- Without the condition on the torsion the connection is not unique: for every metric on a
plane there are two different families of symbols that are compatible with it.  They differ by a
form that is antisymmetric in the last two places. -/
theorem torsion_needed (dg : Fin 2 → Fin 2 → Fin 2 → Int)
    (h : ∀ k i j, Path (dg k i j) (dg k j i)) :
    ∃ Γ Γ' : Fin 2 → Fin 2 → Fin 2 → Int,
      (∀ k i j, 2 * dg k i j = Γ k i j + Γ k j i) ∧
      (∀ k i j, 2 * dg k i j = Γ' k i j + Γ' k j i) ∧ Γ ≠ Γ' := by
  refine ⟨(leviCivita dg h).gamma,
    fun k i j => (leviCivita dg h).gamma k i j + ((i.val : Int) - j.val),
    fun k i j => ((leviCivita dg h).metric_compat k i j).toEq, fun k i j => ?_, fun e => ?_⟩
  · rw [((leviCivita dg h).metric_compat k i j).toEq]
    ring
  · have h1 : (leviCivita dg h).gamma 0 0 1 = (leviCivita dg h).gamma 0 0 1 + (0 - 1) :=
      congrFun (congrFun (congrFun e 0) 0) 1
    omega

/-! ## Curvature Tensor -/

/-- An algebraic curvature tensor. -/
structure RiemannCurvature (V : Type u) [AddCommGroup V] where
  /-- The tensor. -/
  curvature : V → V → V → V → Int
  /-- It is additive in the first argument. -/
  add_first : ∀ x x' y z w, Path (curvature (x + x') y z w)
    (curvature x y z w + curvature x' y z w)
  /-- It is antisymmetric in the first two arguments. -/
  skew_12 : ∀ x y z w, Path (curvature x y z w) (-(curvature y x z w))
  /-- The two pairs can be exchanged. -/
  pair_symmetry : ∀ x y z w, Path (curvature x y z w) (curvature z w x y)
  /-- The first Bianchi identity. -/
  first_bianchi : ∀ x y z w,
    Path (curvature x y z w + curvature y z x w + curvature z x y w) 0

namespace RiemannCurvature

variable {V : Type u} [AddCommGroup V]

/-- The difference of two curvature tensors. -/
noncomputable def sub (R S : RiemannCurvature V) : RiemannCurvature V where
  curvature := fun x y z w => R.curvature x y z w - S.curvature x y z w
  add_first := fun x x' y z w => Path.stepChain (by
    rw [(R.add_first x x' y z w).toEq, (S.add_first x x' y z w).toEq]
    ring)
  skew_12 := fun x y z w => Path.stepChain (by
    rw [(R.skew_12 x y z w).toEq, (S.skew_12 x y z w).toEq]
    ring)
  pair_symmetry := fun x y z w => Path.stepChain (by
    rw [(R.pair_symmetry x y z w).toEq, (S.pair_symmetry x y z w).toEq])
  first_bianchi := fun x y z w => Path.stepChain (by
    have h1 := (R.first_bianchi x y z w).toEq
    have h2 := (S.first_bianchi x y z w).toEq
    linarith)

/-- It is antisymmetric in the last two arguments. -/
theorem skew_34 (R : RiemannCurvature V) (x y z w : V) :
    R.curvature x y z w = - R.curvature x y w z := by
  rw [(R.pair_symmetry x y z w).toEq, (R.skew_12 z w x y).toEq, (R.pair_symmetry w z x y).toEq]

/-- A curvature tensor vanishes if its sectional curvatures do. -/
theorem eq_zero_of_sectional (R : RiemannCurvature V) (h : ∀ x y, R.curvature x y x y = 0)
    (x y z w : V) : R.curvature x y z w = 0 := by
  have h1 : ∀ x y z, R.curvature x y z y = 0 := by
    intro x y z
    have a := h (x + z) y
    have b : ∀ p q r, R.curvature p y (q + r) y = R.curvature p y q y + R.curvature p y r y := by
      intro p q r
      rw [(R.pair_symmetry p y (q + r) y).toEq, (R.add_first q r y p y).toEq,
        (R.pair_symmetry q y p y).toEq, (R.pair_symmetry r y p y).toEq]
    rw [(R.add_first x z y (x + z) y).toEq, b, b, h, h,
      (R.pair_symmetry z y x y).toEq] at a
    linarith
  have h2 : ∀ x y z w, R.curvature x y z w = - R.curvature x w z y := by
    intro x y z w
    have a := h1 x (y + w) z
    have b : ∀ p q r, R.curvature x p z (q + r) = R.curvature x p z q + R.curvature x p z r := by
      intro p q r
      rw [R.skew_34 x p z (q + r), (R.pair_symmetry x p (q + r) z).toEq,
        (R.add_first q r z x p).toEq, (R.pair_symmetry q z x p).toEq,
        (R.pair_symmetry r z x p).toEq, R.skew_34 x p q z, R.skew_34 x p r z]
      ring
    have c : ∀ q, R.curvature x (y + w) z q = R.curvature x y z q + R.curvature x w z q := by
      intro q
      rw [(R.skew_12 x (y + w) z q).toEq, (R.add_first y w x z q).toEq,
        (R.skew_12 y x z q).toEq, (R.skew_12 w x z q).toEq]
      ring
    rw [c, b, b, h1, h1] at a
    linarith
  have b := (R.first_bianchi x y z w).toEq
  have c1 : R.curvature y z x w = R.curvature x y z w := by
    rw [(R.pair_symmetry y z x w).toEq, h2 x w y z, R.skew_34 x z y w,
      (R.skew_12 x z w y).toEq, h2 z x w y, (R.pair_symmetry z y w x).toEq,
      (R.skew_12 w x z y).toEq, h2 x w z y]
    ring
  have c2 : R.curvature z x y w = R.curvature x y z w := by
    rw [(R.skew_12 z x y w).toEq, h2 x z y w, R.skew_34 x w y z, h2 x w z y]
    ring
  rw [c1, c2] at b
  linarith

end RiemannCurvature

/-- Two curvature tensors with the same sectional curvatures are equal. -/
theorem sectional_determines {V : Type u} [AddCommGroup V] (R S : RiemannCurvature V)
    (h : ∀ x y, R.curvature x y x y = S.curvature x y x y) (x y z w : V) :
    R.curvature x y z w = S.curvature x y z w := by
  have h1 := (R.sub S).eq_zero_of_sectional (fun x y => by
    show R.curvature x y x y - S.curvature x y x y = 0
    rw [h, sub_self]) x y z w
  have h2 : R.curvature x y z w - S.curvature x y z w = 0 := h1
  linarith

/-! ## Sectional Curvature -/

/-- The tensor of constant curvature `k`. -/
noncomputable def spaceForm {V : Type u} [AddCommGroup V] (g : RiemannianMetric V) (k : Int) :
    RiemannCurvature V where
  curvature := fun x y z w => k * (g.inner x z * g.inner y w - g.inner x w * g.inner y z)
  add_first := fun x x' y z w => Path.stepChain (by
    simp only [map_add, AddMonoidHom.add_apply]
    ring)
  skew_12 := fun x y z w => Path.stepChain (by ring)
  pair_symmetry := fun x y z w => Path.stepChain (by
    rw [(g.symmetric z x).toEq, (g.symmetric w y).toEq, (g.symmetric z y).toEq,
      (g.symmetric w x).toEq]
    ring)
  first_bianchi := fun x y z w => Path.stepChain (by
    rw [(g.symmetric y x).toEq, (g.symmetric z x).toEq, (g.symmetric z y).toEq]
    ring)

/-- Constant sectional curvature `k`. -/
def ConstantCurvature {V : Type u} [AddCommGroup V] (g : RiemannianMetric V)
    (R : RiemannCurvature V) (k : Int) : Prop :=
  ∀ v w, R.curvature v w v w = k * g.gram v w

/-- The space form has constant curvature. -/
theorem spaceForm_constant {V : Type u} [AddCommGroup V] (g : RiemannianMetric V) (k : Int) :
    ConstantCurvature g (spaceForm g k) k := by
  intro v w
  show k * (g.inner v v * g.inner w w - g.inner v w * g.inner w v) = _
  rw [(g.symmetric w v).toEq]
  rfl

/-- And every tensor of constant curvature is that of the space form. -/
theorem eq_spaceForm {V : Type u} [AddCommGroup V] (g : RiemannianMetric V)
    (R : RiemannCurvature V) (k : Int) (h : ConstantCurvature g R k) (x y z w : V) :
    R.curvature x y z w = (spaceForm g k).curvature x y z w :=
  sectional_determines R _ (fun v w => (h v w).trans (spaceForm_constant g k v w).symm) x y z w

/-- The constant is determined by one pair of orthogonal vectors. -/
theorem constant_curvature_unique {V : Type u} [AddCommGroup V] (g : RiemannianMetric V)
    (R : RiemannCurvature V) (k l : Int) (hk : ConstantCurvature g R k)
    (hl : ConstantCurvature g R l) (v w : V) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : g.inner v w = 0) : k = l := by
  have h1 := (hk v w).symm.trans (hl v w)
  exact mul_right_cancel₀ (ne_of_gt (g.gram_pos v w hv hw h)) h1

/-! ## Geodesics -/

/-- A geodesic of flat space in steps of time one: its acceleration is 0. -/
structure Geodesic (V : Type u) [AddCommGroup V] where
  /-- The points. -/
  point : Nat → V
  /-- The geodesic equation. -/
  geodesic_eq : ∀ t, Path (point (t + 2)) (point (t + 1) + (point (t + 1) - point t))

/-- The velocity at the start. -/
def Geodesic.velocity {V : Type u} [AddCommGroup V] (γ : Geodesic V) : V :=
  γ.point 1 - γ.point 0

/-- The exponential map: the point that a geodesic with velocity `v` from `p` reaches at time
`t`. -/
def expMap {V : Type u} [AddCommGroup V] (p v : V) (t : Nat) : V :=
  p + t • v

/-- It gives a geodesic. -/
noncomputable def straightLine {V : Type u} [AddCommGroup V] (p v : V) : Geodesic V where
  point := expMap p v
  geodesic_eq := fun t => Path.stepChain (by
    unfold expMap
    rw [add_nsmul, add_nsmul, two_nsmul, one_nsmul]
    abel)

/-- Every geodesic is of this form, so it is determined by its start and its velocity. -/
theorem Geodesic.unique {V : Type u} [AddCommGroup V] (γ : Geodesic V) (t : Nat) :
    γ.point t = expMap (γ.point 0) γ.velocity t := by
  have h : γ.point t = expMap (γ.point 0) γ.velocity t ∧
      γ.point (t + 1) = expMap (γ.point 0) γ.velocity (t + 1) := by
    induction t with
    | zero =>
        unfold expMap Geodesic.velocity
        constructor
        · rw [zero_nsmul, add_zero]
        · rw [zero_add, one_nsmul]
          abel
    | succ t ih =>
        refine ⟨ih.2, ?_⟩
        rw [show t + 1 + 1 = t + 2 from rfl, (γ.geodesic_eq t).toEq, ih.1, ih.2]
        exact ((straightLine (γ.point 0) γ.velocity).geodesic_eq t).toEq.symm
  exact h.1

/-! ## Gauss-Bonnet Theorem -/

/-- Flat triangles with glued corners and as many edges as in a closed surface.  This is weaker
than a triangulated surface: only the number of edges is given, not which triangles share them,
and the triangles around a vertex need not form a disc.  The theorem below holds without these
conditions. -/
structure TriangulatedSurface where
  /-- The vertices. -/
  vertices : Type
  /-- The triangles. -/
  faces : Type
  /-- There are finitely many vertices. -/
  fintypeV : Fintype vertices
  /-- There are finitely many triangles. -/
  fintypeF : Fintype faces
  /-- Equality of vertices is decidable. -/
  decEq : DecidableEq vertices
  /-- The corners of a triangle. -/
  corner : faces → Fin 3 → vertices
  /-- The angles in degrees. -/
  angle : faces → Fin 3 → Int
  /-- The angles of a triangle add up to 180 degrees. -/
  angle_sum : ∀ f, Path (∑ i, angle f i) 180
  /-- Number of edges. -/
  edges : Nat
  /-- The number of edges if every edge lies in two triangles. -/
  edge_count : Path (2 * edges) (3 * Fintype.card faces)

namespace TriangulatedSurface

variable (T : TriangulatedSurface)

instance : Fintype T.vertices := T.fintypeV

instance : Fintype T.faces := T.fintypeF

instance : DecidableEq T.vertices := T.decEq

/-- The curvature at a vertex: what the angles lack to 360 degrees. -/
def defect (v : T.vertices) : Int :=
  360 - ∑ c : T.faces × Fin 3, if T.corner c.1 c.2 = v then T.angle c.1 c.2 else 0

/-- The Euler characteristic. -/
def euler : Int :=
  (Fintype.card T.vertices : Int) - T.edges + Fintype.card T.faces

/-- The Gauss-Bonnet theorem: the total curvature is 360 degrees times the Euler
characteristic. -/
noncomputable def gauss_bonnet : Path (∑ v, T.defect v) (360 * T.euler) :=
  Path.stepChain (by
    have h1 : ∑ v, ∑ c : T.faces × Fin 3,
        (if T.corner c.1 c.2 = v then T.angle c.1 c.2 else 0) =
        180 * (Fintype.card T.faces : Int) := by
      rw [Finset.sum_comm, Finset.sum_congr rfl (fun c _ => by
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]), Fintype.sum_prod_type,
        Finset.sum_congr rfl (fun f _ => (T.angle_sum f).toEq), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring
    have h2 := T.edge_count.toEq
    have h3 : 2 * (T.edges : Int) = 3 * Fintype.card T.faces := by exact_mod_cast h2
    unfold defect euler
    rw [Finset.sum_sub_distrib, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith)

/-- A surface with positive curvature at every vertex has positive Euler characteristic. -/
theorem positive_curvature (v₀ : T.vertices) (h : ∀ v, 0 < T.defect v) : 0 < T.euler := by
  have h1 := T.gauss_bonnet.toEq
  have h2 : 0 < ∑ v, T.defect v := Finset.sum_pos (fun v _ => h v) ⟨v₀, Finset.mem_univ _⟩
  linarith

/-- A flat surface has Euler characteristic 0. -/
theorem flat_euler (h : ∀ v, T.defect v = 0) : T.euler = 0 := by
  have h1 := T.gauss_bonnet.toEq
  rw [Finset.sum_congr rfl (fun v _ => h v), Finset.sum_const_zero] at h1
  linarith

end TriangulatedSurface

/-- The regular tetrahedron: the face `f` contains the vertices other than `f`. -/
noncomputable def tetrahedron : TriangulatedSurface where
  vertices := Fin 4
  faces := Fin 4
  fintypeV := inferInstance
  fintypeF := inferInstance
  decEq := inferInstance
  corner := fun f i => f.succAbove i
  angle := fun _ _ => 60
  angle_sum := fun _ => Path.stepChain (by decide)
  edges := 6
  edge_count := Path.stepChain (by decide)

/-- The curvature is 180 degrees at each vertex, and the Euler characteristic is 2. -/
theorem tetrahedron_curvature : (∀ v, tetrahedron.defect v = 180) ∧ tetrahedron.euler = 2 := by
  constructor
  · intro v
    have h : ∀ v : Fin 4, (360 : Int) - ∑ c : Fin 4 × Fin 3,
        (if c.1.succAbove c.2 = v then 60 else 0) = 180 := by decide
    exact h v
  · show ((Fintype.card (Fin 4) : Nat) : Int) - ((6 : Nat) : Int) +
      ((Fintype.card (Fin 4) : Nat) : Int) = 2
    decide

end RiemannianGeometry
end Topology
end Path
end ComputationalPaths
