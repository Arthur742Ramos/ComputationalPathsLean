/-
# Geometric Flows via Computational Paths

This module formalizes discrete models of geometric evolution equations:
metrics and curvature tensors at a point with integer values, the Ricci flow in
steps of time one, a maximum principle for the discrete heat equation,
nondecreasing sequences, Einstein metrics, surgery volumes, and the mean
curvature flow of round spheres.

## Mathematical Background

Geometric flows deform Riemannian metrics or submanifolds by curvature:
- **Ricci flow**: ∂g/∂t = −2 Ric(g), Hamilton 1982
- **Mean curvature flow**: ∂F/∂t = H·ν (move by mean curvature normal)
- **Maximum principle**: the scalar version for the heat equation

Perelman's entropies are not defined here.  `MonotoneQuantity` is any
nondecreasing sequence of integers, and no link to the Ricci flow is proved.

## Main results

- `constCurvature`: the tensor of constant curvature is additive and has the symmetries
  of a curvature tensor, and `half_curvature_not_bianchi` shows that half of it does not
- `euclidean_ricci`: its Ricci curvature is `(n - 1) g`
- `RicciFlow.unique`: the Ricci flow is determined by its initial metric
- `sphereFlow`, `sphereFlow_extinct`: the round sphere shrinks and disappears
- `heat_max_principle`, `heat_strong_max_principle`: maximum principles for the
  discrete heat equation; `inverse_heat_no_max_principle` for the reversed one
- `surgery_count_le`: if each surgery removes a fixed positive volume, their number is
  bounded
- `mcf_avoidance_principle`: concentric spheres stay disjoint under the mean curvature
  flow

## References

- Hamilton, "Three-manifolds with positive Ricci curvature"
- Perelman, "The entropy formula for the Ricci flow"
- Huisken, "Flow by mean curvature of convex surfaces into spheres"
-/

import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ComputationalPaths
namespace Path
namespace Topology
namespace GeometricFlows

universe u v

/-! ## 1. Metrics at a point -/

/-- A metric at a point, with integer values. -/
structure MetricAtPoint where
  /-- The tangent vectors. -/
  tangent : Type u
  /-- They form an abelian group. -/
  [addCommGroup : AddCommGroup tangent]
  /-- The dimension. -/
  dim : Nat
  /-- The metric. -/
  metric : tangent → tangent → Int
  /-- It is symmetric. -/
  symmetric : ∀ v w, metric v w = metric w v
  /-- It is additive in the first argument, hence in both. -/
  metric_add : ∀ u v w, Path (metric (u + v) w) (metric u w + metric v w)
  /-- It is positive on nonzero vectors. -/
  pos_def : ∀ v, v ≠ 0 → 0 < metric v v

attribute [instance] MetricAtPoint.addCommGroup

/-- The former name of `MetricAtPoint`. -/
@[deprecated MetricAtPoint (since := "2026-12-24")]
abbrev RiemannianManifold := MetricAtPoint.{u}

/-- The metric is additive in the second argument. -/
noncomputable def MetricAtPoint.metric_add_right (M : MetricAtPoint.{u})
    (u v w : M.tangent) : Path (M.metric u (v + w)) (M.metric u v + M.metric u w) :=
  Path.stepChain (by
    rw [M.symmetric u (v + w), (M.metric_add v w u).toEq, M.symmetric v u, M.symmetric w u])

/-- A curvature tensor. -/
structure RiemannTensor (M : MetricAtPoint.{u}) where
  /-- The tensor. -/
  eval : M.tangent → M.tangent → M.tangent → M.tangent → Int
  /-- It changes sign when the first two vectors change places. -/
  skew : ∀ X Y Z W, Path (eval X Y Z W) (-(eval Y X Z W))
  /-- The two pairs can be exchanged. -/
  symmetries : ∀ X Y Z W, Path (eval X Y Z W) (eval Z W X Y)
  /-- It is additive in the first argument; by the symmetries, in every argument. -/
  add_left : ∀ X X' Y Z W, Path (eval (X + X') Y Z W) (eval X Y Z W + eval X' Y Z W)
  /-- The first Bianchi identity. -/
  bianchi : ∀ X Y Z W, Path (eval X Y Z W + eval Y Z X W + eval Z X Y W) 0

/-- Constant curvature `k`. -/
noncomputable def constCurvature (M : MetricAtPoint.{u}) (k : Int) :
    RiemannTensor M where
  eval := fun X Y Z W => k * (M.metric X Z * M.metric Y W - M.metric X W * M.metric Y Z)
  skew := fun X Y Z W => Path.stepChain (by ring)
  symmetries := fun X Y Z W => Path.stepChain (by
    rw [M.symmetric Z X, M.symmetric W Y, M.symmetric Z Y, M.symmetric W X]
    ring)
  add_left := fun X X' Y Z W => Path.stepChain (by
    rw [(M.metric_add X X' Z).toEq, (M.metric_add X X' W).toEq]
    ring)
  bianchi := fun X Y Z W => Path.stepChain (by
    rw [M.symmetric Y X, M.symmetric Z X, M.symmetric Z Y]
    ring)

/-- A curvature tensor vanishes if its first two vectors agree. -/
theorem RiemannTensor.eval_self {M : MetricAtPoint.{u}} (R : RiemannTensor M)
    (X Z W : M.tangent) : R.eval X X Z W = 0 := by
  have h := (R.skew X X Z W).toEq
  omega

/-- The integer line with the metric `x y`. -/
noncomputable def lineMetric : MetricAtPoint.{0} where
  tangent := Int
  addCommGroup := inferInstanceAs (AddCommGroup Int)
  dim := 1
  metric := fun x y => x * y
  symmetric := fun x y => mul_comm x y
  metric_add := fun x y z => Path.stepChain (show (x + y : Int) * z = x * z + y * z by ring)
  pos_def := fun x hx => mul_self_pos.mpr (show (x : Int) ≠ 0 from hx)

/-- The first half of the tensor of constant curvature is not a curvature tensor. -/
theorem half_curvature_not_bianchi :
    ¬ ∃ R : RiemannTensor lineMetric, ∀ X Y Z W : Int, R.eval X Y Z W = X * Z * (Y * W) := by
  rintro ⟨R, h⟩
  have h1 : R.eval (1 : Int) (1 : Int) (1 : Int) (1 : Int) = 1 * 1 * (1 * 1) := h 1 1 1 1
  have h2 : (0 : Int) = 1 * 1 * (1 * 1) := (R.eval_self (1 : Int) (1 : Int) (1 : Int)).symm.trans h1
  exact absurd h2 (by decide)

/-- On a line every curvature tensor of constant curvature is zero. -/
theorem line_flat (k : Int) (X Y Z W : Int) :
    (constCurvature lineMetric k).eval X Y Z W = 0 := by
  show k * (X * Z * (Y * W) - X * W * (Y * Z)) = 0
  ring

/-! ## The Ricci tensor -/

/-- The Ricci tensor, for a finite orthonormal frame: a trace of the curvature. -/
def ricci {M : MetricAtPoint.{u}} (R : RiemannTensor M) {ι : Type v} [Fintype ι]
    (e : ι → M.tangent) (X Y : M.tangent) : Int :=
  ∑ i, R.eval X (e i) Y (e i)

/-- The Ricci tensor is symmetric. -/
noncomputable def ricci_symm {M : MetricAtPoint.{u}} (R : RiemannTensor M)
    {ι : Type v} [Fintype ι] (e : ι → M.tangent) (X Y : M.tangent) :
    Path (ricci R e X Y) (ricci R e Y X) :=
  Path.stepChain (Finset.sum_congr rfl (fun i _ => (R.symmetries X (e i) Y (e i)).toEq))

/-- The scalar curvature: the trace of the Ricci tensor. -/
def scalarCurvature {M : MetricAtPoint.{u}} (R : RiemannTensor M) {ι : Type v}
    [Fintype ι] (e : ι → M.tangent) : Int :=
  ∑ i, ricci R e (e i) (e i)

/-- The Euclidean metric in dimension `n`. -/
noncomputable def euclidean (n : Nat) : MetricAtPoint.{0} where
  tangent := Fin n → Int
  addCommGroup := inferInstanceAs (AddCommGroup (Fin n → Int))
  dim := n
  metric := fun x y => ∑ i, x i * y i
  symmetric := fun x y => Finset.sum_congr rfl (fun i _ => mul_comm (x i) (y i))
  metric_add := fun x y z => Path.stepChain (by
    show (∑ i, (x i + y i) * z i) = (∑ i, x i * z i) + ∑ i, y i * z i
    simp only [add_mul, Finset.sum_add_distrib])
  pos_def := fun x hx => by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (show (x : Fin n → Int) ≠ 0 from hx)
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- The standard frame. -/
def frame (n : Nat) (i : Fin n) : (euclidean n).tangent :=
  fun j => if i = j then 1 else 0

/-- A vector paired with a frame vector gives its coordinate. -/
theorem metric_frame (n : Nat) (x : (euclidean n).tangent) (i : Fin n) :
    (euclidean n).metric x (frame n i) = (x : Fin n → Int) i := by
  have h : ∀ y : Fin n → Int, (∑ j, y j * (if i = j then 1 else 0)) = y i := by
    intro y
    simp
  exact h x

/-- For constant curvature `k` the Ricci tensor is `k (n - 1) g`. -/
noncomputable def euclidean_ricci (n : Nat) (k : Int) (X Y : (euclidean n).tangent) :
    Path (ricci (constCurvature (euclidean n) k) (frame n) X Y)
      (k * ((n : Int) - 1) * (euclidean n).metric X Y) :=
  Path.stepChain (by
    have h : ∀ i, (constCurvature (euclidean n) k).eval X (frame n i) Y (frame n i) =
        k * (euclidean n).metric X Y - k * (X i * Y i) := by
      intro i
      show k * ((euclidean n).metric X Y * (euclidean n).metric (frame n i) (frame n i) -
        (euclidean n).metric X (frame n i) * (euclidean n).metric (frame n i) Y) = _
      rw [(euclidean n).symmetric (frame n i) Y, metric_frame, metric_frame, metric_frame]
      have h1 : frame n i i = 1 := if_pos rfl
      rw [h1]
      ring
    unfold ricci
    rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
    show n • (k * (euclidean n).metric X Y) - k * (euclidean n).metric X Y = _
    rw [nsmul_eq_mul]
    ring)

/-- The scalar curvature is `k n (n - 1)`. -/
noncomputable def euclidean_scalar (n : Nat) (k : Int) :
    Path (scalarCurvature (constCurvature (euclidean n) k) (frame n))
      (k * (n : Int) * ((n : Int) - 1)) :=
  Path.stepChain (by
    have h : ∀ i, ricci (constCurvature (euclidean n) k) (frame n) (frame n i) (frame n i) =
        k * ((n : Int) - 1) := by
      intro i
      rw [(euclidean_ricci n k _ _).toEq, metric_frame]
      have h1 : frame n i i = 1 := if_pos rfl
      rw [h1, mul_one]
    unfold scalarCurvature
    rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring)

/-! ## 2. The Ricci Flow -/

/-- A bilinear form on tangent vectors. -/
abbrev Form (T : Type u) : Type u :=
  T → T → Int

/-- A solution of the Ricci flow in steps of time one: `g(t + 1) = g(t) - 2 Ric(g(t))`.
The map `ric` takes a metric to its Ricci tensor. -/
structure RicciFlow {T : Type u} (ric : Form T → Form T) (g₀ : Form T) where
  /-- The metrics. -/
  metricFamily : Nat → Form T
  /-- The initial metric. -/
  initial : Path (metricFamily 0) g₀
  /-- The flow equation. -/
  evolution_eq : ∀ t v w,
    Path (metricFamily (t + 1) v w) (metricFamily t v w - 2 * ric (metricFamily t) v w)

/-- The flow is determined by the initial metric. -/
theorem RicciFlow.unique {T : Type u} {ric : Form T → Form T} {g₀ : Form T}
    (F G : RicciFlow ric g₀) (t : Nat) : F.metricFamily t = G.metricFamily t := by
  induction t with
  | zero => rw [F.initial.toEq, G.initial.toEq]
  | succ t ih =>
      funext v w
      rw [(F.evolution_eq t v w).toEq, (G.evolution_eq t v w).toEq, ih]

/-- The flow exists for all steps of time.  The metrics may stop being positive. -/
noncomputable def ricciFlowSolution {T : Type u} (ric : Form T → Form T) (g₀ : Form T) :
    RicciFlow ric g₀ where
  metricFamily := fun t => t.rec g₀ (fun _ g v w => g v w - 2 * ric g v w)
  initial := Path.refl _
  evolution_eq := fun _ _ _ => Path.refl _

/-- The round sphere of dimension `n`: its Ricci tensor is `(n - 1) g` for the unit metric
`g`, and it doesn't change when the metric is multiplied by a number. -/
def sphereRic (T : Type u) (g : Form T) (n : Nat) : Form T → Form T :=
  fun _ v w => ((n : Int) - 1) * g v w

/-- The metric of the sphere is multiplied by a factor that decreases linearly. -/
noncomputable def sphereFlow {T : Type u} (g : Form T) (n : Nat) (r : Int) :
    RicciFlow (sphereRic T g n) (fun v w => r * g v w) where
  metricFamily := fun t v w => (r - 2 * ((n : Int) - 1) * t) * g v w
  initial := Path.stepChain (by
    funext v w
    simp)
  evolution_eq := fun t v w => Path.stepChain (by
    show (r - 2 * ((n : Int) - 1) * ((t + 1 : Nat) : Int)) * g v w = _
    unfold sphereRic
    push_cast
    ring)

/-- The sphere of dimension `n` with factor `2 (n - 1) T` disappears at time `T`. -/
theorem sphereFlow_extinct {T : Type u} (g : Form T) (n s : Nat) (v w : T) :
    (sphereFlow g n (2 * ((n : Int) - 1) * s)).metricFamily s v w = 0 := by
  show (2 * ((n : Int) - 1) * s - 2 * ((n : Int) - 1) * s) * g v w = 0
  rw [sub_self, zero_mul]

/-- In dimension at least 2 the lengths of the vectors decrease. -/
theorem sphereFlow_shrinks {T : Type u} (g : Form T) (n : Nat) (hn : 2 ≤ n) (r : Int)
    (v : T) (hv : 0 < g v v) (t : Nat) :
    (sphereFlow g n r).metricFamily (t + 1) v v < (sphereFlow g n r).metricFamily t v v := by
  rw [((sphereFlow g n r).evolution_eq t v v).toEq]
  have h1 : 0 < ((n : Int) - 1) * g v v := mul_pos (by omega) hv
  show _ - 2 * (((n : Int) - 1) * g v v) < _
  linarith

/-- The circle doesn't change, because its Ricci tensor is zero. -/
theorem circle_stationary {T : Type u} (g : Form T) (r : Int) (t : Nat) (v w : T) :
    (sphereFlow g 1 r).metricFamily t v w = r * g v w := by
  show (r - 2 * (((1 : Nat) : Int) - 1) * t) * g v w = r * g v w
  push_cast
  ring

/-! ## 3. Hamilton's Maximum Principle -/

/-- One step of the discrete heat equation on the integers, multiplied by 4. -/
def heatStep (h : Int → Int) (x : Int) : Int :=
  h (x - 1) + 2 * h x + h (x + 1)

/-- The maximum principle: a step doesn't raise the maximum. -/
theorem heat_max_principle (h : Int → Int) (M : Int) (hM : ∀ x, h x ≤ M) (x : Int) :
    heatStep h x ≤ 4 * M := by
  have h1 := hM (x - 1)
  have h2 := hM x
  have h3 := hM (x + 1)
  unfold heatStep
  linarith

/-- The strong principle: if a step keeps the maximum at a point, the function takes it on
the neighbours. -/
theorem heat_strong_max_principle (h : Int → Int) (M : Int) (hM : ∀ x, h x ≤ M) (x : Int)
    (hx : heatStep h x = 4 * M) : h (x - 1) = M ∧ h x = M ∧ h (x + 1) = M := by
  have h1 := hM (x - 1)
  have h2 := hM x
  have h3 := hM (x + 1)
  unfold heatStep at hx
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The inverse heat equation has no maximum principle: a step raises the maximum of the
function that is 1 at 0 and 0 elsewhere. -/
theorem inverse_heat_no_max_principle :
    ∃ h : Int → Int, (∀ x, h x ≤ 1) ∧ ∃ x, 4 * 1 < 8 * h x - heatStep h x := by
  refine ⟨fun x => if x = 0 then 1 else 0, fun x => ?_, 0, by decide⟩
  show (if x = 0 then (1 : Int) else 0) ≤ 1
  split <;> decide

/-! ## 4. Monotone quantities -/

/-- A nondecreasing sequence of integers.  Perelman's entropies are monotone along the
Ricci flow, but nothing here links a `MonotoneQuantity` to a flow. -/
structure MonotoneQuantity where
  /-- The value at each time. -/
  value : Nat → Int
  /-- It doesn't decrease. -/
  monotone : ∀ t, value t ≤ value (t + 1)

/-- The value at a later time is at least as large. -/
theorem MonotoneQuantity.value_le (P : MonotoneQuantity) {s t : Nat} (h : s ≤ t) :
    P.value s ≤ P.value t :=
  monotone_nat_of_le_succ P.monotone h

/-- If a monotone quantity returns to a value, it was constant in between. -/
theorem MonotoneQuantity.const_of_return (P : MonotoneQuantity) {s t : Nat}
    (h : P.value s = P.value t) {r : Nat} (h1 : s ≤ r) (h2 : r ≤ t) :
    P.value r = P.value s :=
  le_antisymm ((P.value_le h2).trans h.ge) (P.value_le h1)

/-- The former name of `MonotoneQuantity`. -/
@[deprecated MonotoneQuantity (since := "2026-12-24")]
abbrev PerelmanF := MonotoneQuantity

/-- The former name of `MonotoneQuantity.value_le`. -/
@[deprecated MonotoneQuantity.value_le (since := "2026-12-24")]
alias perelman_F_monotone := MonotoneQuantity.value_le

/-- The former name of `MonotoneQuantity.const_of_return`. -/
@[deprecated MonotoneQuantity.const_of_return (since := "2026-12-24")]
alias no_steady_breather := MonotoneQuantity.const_of_return

/-! ## 5. Einstein metrics -/

/-- The three kinds of solitons. -/
inductive SolitonType
  | Shrinking
  | Steady
  | Expanding
  deriving DecidableEq

/-- The kind of a soliton with constant `c`. -/
def solitonType (c : Int) : SolitonType :=
  if 0 < c then SolitonType.Shrinking
  else if c = 0 then SolitonType.Steady
  else SolitonType.Expanding

/-- An Einstein metric: a Ricci soliton without a vector field. -/
structure EinsteinMetric {M : MetricAtPoint.{u}} (R : RiemannTensor M) {ι : Type v}
    [Fintype ι] (e : ι → M.tangent) where
  /-- The constant. -/
  constant : Int
  /-- The equation `Ric = c g`. -/
  soliton_eq : ∀ X Y, Path (ricci R e X Y) (constant * M.metric X Y)

/-- The former name of `EinsteinMetric`. -/
@[deprecated EinsteinMetric (since := "2026-12-24")]
abbrev RicciSoliton {M : MetricAtPoint.{u}} (R : RiemannTensor M) {ι : Type v}
    [Fintype ι] (e : ι → M.tangent) :=
  EinsteinMetric R e

/-- A metric of constant curvature is an Einstein metric. -/
noncomputable def constCurvatureSoliton (n : Nat) (k : Int) :
    EinsteinMetric (constCurvature (euclidean n) k) (frame n) where
  constant := k * ((n : Int) - 1)
  soliton_eq := euclidean_ricci n k

/-- In dimension 3, positive curvature gives a shrinking soliton, zero curvature a steady
one, and negative curvature an expanding one. -/
theorem soliton_types :
    solitonType (constCurvatureSoliton 3 1).constant = SolitonType.Shrinking ∧
      solitonType (constCurvatureSoliton 3 0).constant = SolitonType.Steady ∧
      solitonType (constCurvatureSoliton 3 (-1)).constant = SolitonType.Expanding := by
  decide

/-- The constant of a soliton is determined if there is a frame vector. -/
theorem soliton_constant_unique (n : Nat) (i : Fin n) (R : RiemannTensor (euclidean n))
    (S S' : EinsteinMetric R (frame n)) : S.constant = S'.constant := by
  have h := (S.soliton_eq (frame n i) (frame n i)).toEq.symm.trans
    (S'.soliton_eq (frame n i) (frame n i)).toEq
  have h1 : frame n i i = 1 := if_pos rfl
  rwa [metric_frame, h1, mul_one, mul_one] at h

/-! ## 6. Surgery -/

/-- The volumes of a flow with surgery.  Nothing here links them to a flow. -/
structure SurgeryVolumes where
  /-- Number of surgeries. -/
  count : Nat
  /-- The volume before each surgery, and at the end. -/
  volume : Nat → Nat
  /-- The volume that a surgery removes at least. -/
  removed : Nat
  /-- It is positive. -/
  removed_pos : 0 < removed
  /-- Each surgery removes that much. -/
  surgery : ∀ i, i < count → volume (i + 1) + removed ≤ volume i

/-- The number of surgeries is bounded by the initial volume. -/
theorem surgery_count_le (S : SurgeryVolumes) : S.count * S.removed ≤ S.volume 0 := by
  have h : ∀ i, i ≤ S.count → i * S.removed + S.volume i ≤ S.volume 0 := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := S.surgery i (by omega)
        rw [Nat.succ_mul]
        omega
  have h1 := h S.count (le_refl _)
  omega

/-- The former name of `SurgeryVolumes`. -/
@[deprecated SurgeryVolumes (since := "2026-12-24")]
abbrev RicciFlowWithSurgery := SurgeryVolumes

/-! ## 7. Mean Curvature Flow of spheres -/

/-- The mean curvature flow of a round sphere of dimension `n`, by the square of its
radius: `(r²)' = - 2 n`. -/
structure SphereMeanCurvatureFlow (n : Nat) where
  /-- The square of the radius. -/
  radiusSq : Nat → Int
  /-- The flow equation. -/
  evolution_eq : ∀ t, Path (radiusSq (t + 1)) (radiusSq t - 2 * n)

/-- The former name of `SphereMeanCurvatureFlow`. -/
@[deprecated SphereMeanCurvatureFlow (since := "2026-12-24")]
abbrev MeanCurvatureFlow := SphereMeanCurvatureFlow

/-- The square of the radius decreases linearly. -/
noncomputable def SphereMeanCurvatureFlow.radiusSq_eq {n : Nat} (F : SphereMeanCurvatureFlow n)
    (t : Nat) : Path (F.radiusSq t) (F.radiusSq 0 - 2 * n * t) :=
  Path.stepChain (by
    induction t with
    | zero => simp
    | succ t ih =>
        rw [(F.evolution_eq t).toEq, ih]
        push_cast
        ring)

@[deprecated SphereMeanCurvatureFlow.radiusSq_eq (since := "2026-12-24")]
noncomputable alias MeanCurvatureFlow.radiusSq_eq := SphereMeanCurvatureFlow.radiusSq_eq

/-- The avoidance principle: concentric spheres stay disjoint, and the distance between the
squares of the radii doesn't change. -/
theorem mcf_avoidance_principle {n : Nat} (F G : SphereMeanCurvatureFlow n)
    (h : F.radiusSq 0 < G.radiusSq 0) (t : Nat) : F.radiusSq t < G.radiusSq t := by
  rw [(F.radiusSq_eq t).toEq, (G.radiusSq_eq t).toEq]
  omega

/-- A sphere of positive dimension disappears in finite time. -/
theorem mcf_extinct {n : Nat} (hn : 0 < n) (F : SphereMeanCurvatureFlow n) :
    ∃ t, F.radiusSq t ≤ 0 := by
  refine ⟨(F.radiusSq 0).toNat, ?_⟩
  rw [(F.radiusSq_eq _).toEq]
  have h1 : F.radiusSq 0 ≤ ((F.radiusSq 0).toNat : Int) := Int.self_le_toNat _
  have h2 : (0 : Int) ≤ ((F.radiusSq 0).toNat : Int) := Int.natCast_nonneg _
  have h3 : (1 : Int) ≤ n := by omega
  nlinarith [mul_nonneg (show (0 : Int) ≤ n - 1 by omega) h2]

/-- A sphere doesn't stay the same, so it is not a stationary solution. -/
theorem mcf_not_stationary {n : Nat} (hn : 0 < n) (F : SphereMeanCurvatureFlow n) :
    F.radiusSq 1 ≠ F.radiusSq 0 := by
  have h := (F.evolution_eq 0).toEq
  rw [show 0 + 1 = 1 from rfl] at h
  omega

end GeometricFlows
end Topology
end Path
end ComputationalPaths
