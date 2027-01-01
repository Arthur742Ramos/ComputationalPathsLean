/-
Copyright (c) 2026 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Topology.Category.TopCat.Sphere
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Linarith
import ComputationalPaths.Path.Basic.Core

/-!
# Real projective spaces as topological quotients

The actual space RPⁿ is the quotient of nonzero vectors in Euclidean ℝⁿ⁺¹ by
nonzero real scalar multiplication, with the quotient topology. This uses Mathlib's
`projectivizationSetoid`; it does not install a global topology instance on
`Projectivization`.

Normalizing a nonzero vector to the unit sphere preserves its projective class.
The projection from the unit sphere is a continuous quotient map whose fibers
consist of exactly a point and its antipode. Thus a continuous map on the sphere
descends uniquely precisely when it is invariant under the antipodal map.
The distinct coordinate axes give a concrete nontrivial example in RP².

This construction is separate from the one-point trace models and the groups
defined by presentations elsewhere in the library. No covering-space property
or computation of a topological fundamental group is claimed.
-/

namespace ComputationalPaths.Path.Topology.TopologicalRealProjective

open _root_.Topology

noncomputable section

/-- The Euclidean vector space of dimension `n + 1`. -/
abbrev Vector (n : Nat) := EuclideanSpace ℝ (Fin (n + 1))
/-- Nonzero vectors, with the Euclidean subspace topology. -/
abbrev NonzeroVector (n : Nat) := {v : Vector n // v ≠ 0}
/-- The unit sphere in `Vector n`, with its subspace topology. -/
abbrev UnitSphere (n : Nat) := Metric.sphere (0 : Vector n) 1

/-- RPⁿ, with the standard quotient topology on nonzero real lines. -/
abbrev RealProjective (n : Nat) := Quotient (projectivizationSetoid ℝ (Vector n))

/-- The quotient projection sending a nonzero vector to its real line. -/
def project {n : Nat} (v : NonzeroVector n) : RealProjective n := Quotient.mk (projectivizationSetoid ℝ (Vector n)) v

/-- The topology of RPⁿ is exactly the topology induced by its quotient projection. -/
theorem project_isQuotientMap (n : Nat) : IsQuotientMap (@project n) :=
  @isQuotientMap_quotient_mk' (NonzeroVector n) _ (projectivizationSetoid ℝ (Vector n))

/-- The projection from nonzero vectors is continuous. -/
theorem project_continuous (n : Nat) : Continuous (@project n) :=
  (project_isQuotientMap n).continuous

/-- Every projective point is represented by a nonzero vector. -/
theorem project_surjective (n : Nat) : Function.Surjective (@project n) :=
  (project_isQuotientMap n).surjective

/-- Two nonzero representatives define the same line exactly when one is a scalar multiple
of the other. The scalar cannot be zero, since the representatives are nonzero. -/
theorem project_eq_iff {n : Nat} (u v : NonzeroVector n) :
    project u = project v ↔ ∃ c : ℝ, c • v.1 = u.1 := by
  change Projectivization.mk ℝ u.1 u.2 = Projectivization.mk ℝ v.1 v.2 ↔ _
  exact Projectivization.mk_eq_mk_iff' ℝ _ _ _ _

/-- Every point of the unit sphere has norm one. -/
theorem sphere_norm {n : Nat} (x : UnitSphere n) : ‖x.1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.2

/-- Include the unit sphere into the nonzero vectors. -/
def sphereToNonzero {n : Nat} (x : UnitSphere n) : NonzeroVector n :=
  ⟨x.1, by
    intro h
    have hn := sphere_norm x
    rw [h, norm_zero] at hn
    exact zero_ne_one hn⟩

/-- The inclusion is continuous. -/
theorem sphereToNonzero_continuous (n : Nat) : Continuous (@sphereToNonzero n) :=
  continuous_subtype_val.subtype_mk _

/-- Project the unit sphere to RPⁿ. -/
def sphereProject {n : Nat} (x : UnitSphere n) : RealProjective n :=
  project (sphereToNonzero x)

/-- The sphere projection is continuous. -/
theorem sphereProject_continuous (n : Nat) : Continuous (@sphereProject n) :=
  (project_continuous n).comp (sphereToNonzero_continuous n)

/-- Normalize a nonzero vector to length one. -/
def normalize {n : Nat} (v : NonzeroVector n) : UnitSphere n :=
  ⟨‖v.1‖⁻¹ • v.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.2)]⟩

/-- Normalization is continuous on the nonzero vectors. -/
theorem normalize_continuous (n : Nat) : Continuous (@normalize n) := by
  apply Continuous.subtype_mk
  exact ((continuous_norm.comp continuous_subtype_val).inv₀
    fun v : NonzeroVector n => norm_ne_zero_iff.mpr v.2).smul continuous_subtype_val

/-- Normalization preserves the represented line. -/
theorem sphereProject_normalize {n : Nat} (v : NonzeroVector n) :
    sphereProject (normalize v) = project v :=
  (project_eq_iff (sphereToNonzero (normalize v)) v).mpr ⟨‖v.1‖⁻¹, rfl⟩

/-- Every projective point has a unit representative. -/
theorem sphereProject_surjective (n : Nat) : Function.Surjective (@sphereProject n) := by
  intro p
  obtain ⟨v, rfl⟩ := project_surjective n p
  exact ⟨normalize v, sphereProject_normalize v⟩

/-- Unit representatives of a single line agree or are negatives of each other. -/
theorem sphereProject_eq_iff {n : Nat} (x y : UnitSphere n) :
    sphereProject x = sphereProject y ↔ x.1 = y.1 ∨ x.1 = -y.1 := by
  change project (sphereToNonzero x) = project (sphereToNonzero y) ↔ _
  rw [project_eq_iff]
  change (∃ c : ℝ, c • y.1 = x.1) ↔ _
  constructor
  · rintro ⟨c, hc⟩
    have hn : |c| = 1 := by
      calc
        |c| = ‖c • y.1‖ := by rw [norm_smul, Real.norm_eq_abs, sphere_norm, mul_one]
        _ = 1 := by rw [hc, sphere_norm]
    by_cases hnonneg : 0 ≤ c
    · have hc' : c = 1 := by simpa only [abs_of_nonneg hnonneg] using hn
      left
      simpa only [hc', one_smul] using hc.symm
    · have hc' : -c = 1 := by simpa only [abs_of_nonpos (le_of_not_ge hnonneg)] using hn
      have hc'' : c = -1 := by linarith
      right
      simpa only [hc'', neg_one_smul] using hc.symm
  · rintro (he | hn)
    · exact ⟨1, by simpa only [one_smul] using he.symm⟩
    · exact ⟨-1, by simpa only [neg_one_smul] using hn.symm⟩

/-- The sphere projection is also a quotient map, by continuity of normalization. -/
theorem sphereProject_isQuotientMap (n : Nat) : IsQuotientMap (@sphereProject n) := by
  apply IsQuotientMap.of_comp (normalize_continuous n) (sphereProject_continuous n)
  have he : (@sphereProject n) ∘ normalize = @project n := funext sphereProject_normalize
  rw [he]
  exact project_isQuotientMap n

/-- Test continuity of a map from RPⁿ by composing it with the sphere projection. -/
theorem sphereProject_continuous_iff {n : Nat} {Y : Type*} [TopologicalSpace Y]
    {f : RealProjective n → Y} :
    Continuous f ↔ Continuous (f ∘ sphereProject) := by
  exact (sphereProject_isQuotientMap n).continuous_iff

/-- Negate a unit vector to get the antipodal point. -/
def antipode {n : Nat} (x : UnitSphere n) : UnitSphere n :=
  ⟨-x.1, mem_sphere_zero_iff_norm.mpr ((norm_neg x.1).trans (sphere_norm x))⟩

/-- The two antipodal points project to the same line. -/
theorem sphereProject_antipode {n : Nat} (x : UnitSphere n) :
    sphereProject (antipode x) = sphereProject x :=
  (sphereProject_eq_iff _ _).mpr (Or.inr rfl)

/-- Antipodal points of the unit sphere are distinct. -/
theorem antipode_ne {n : Nat} (x : UnitSphere n) : antipode x ≠ x := by
  intro h
  have hn : -x.1 = x.1 := _root_.congrArg Subtype.val h
  have hz : x.1 + x.1 = 0 := neg_eq_iff_add_eq_zero.mp hn
  have hz' : (2 : ℝ) • x.1 = 0 := by rw [two_smul, hz]
  exact (sphereToNonzero x).2 ((smul_eq_zero.mp hz').resolve_left (by norm_num))

/-- The fibers of the sphere projection are precisely antipodal pairs. -/
theorem sphereProject_eq_iff_point {n : Nat} (x y : UnitSphere n) :
    sphereProject x = sphereProject y ↔ x = y ∨ x = antipode y := by
  rw [sphereProject_eq_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (h | h)
    · exact Or.inl (_root_.congrArg Subtype.val h)
    · exact Or.inr (_root_.congrArg Subtype.val h)

/-- A continuous antipodally invariant function descends uniquely to RPⁿ. -/
theorem sphereProject_descends {n : Nat} {Y : Type*} [TopologicalSpace Y]
    (f : UnitSphere n → Y) (hf : Continuous f)
    (ha : ∀ x, f (antipode x) = f x) :
    ∃! g : RealProjective n → Y, Continuous g ∧ ∀ x, g (sphereProject x) = f x := by
  classical
  let rep : RealProjective n → UnitSphere n := fun p =>
    Classical.choose (sphereProject_surjective n p)
  have hr (p : RealProjective n) : sphereProject (rep p) = p :=
    Classical.choose_spec (sphereProject_surjective n p)
  let g : RealProjective n → Y := f ∘ rep
  have hg (x : UnitSphere n) : g (sphereProject x) = f x := by
    change f (rep (sphereProject x)) = f x
    rcases (sphereProject_eq_iff_point _ _).mp (hr (sphereProject x)) with h | h
    · rw [h]
    · rw [h, ha]
  have hgCont : Continuous g :=
    (sphereProject_continuous_iff).mpr (by
      have he : g ∘ sphereProject = f := funext hg
      rwa [he])
  refine ⟨g, ⟨hgCont, hg⟩, ?_⟩
  intro g' hg'
  funext p
  obtain ⟨x, rfl⟩ := sphereProject_surjective n p
  exact (hg'.2 x).trans (hg x).symm

/-- For a continuous sphere function, antipodal invariance is also necessary
for continuous descent. -/
theorem sphereProject_descends_iff {n : Nat} {Y : Type*} [TopologicalSpace Y]
    (f : UnitSphere n → Y) (hf : Continuous f) :
    (∀ x, f (antipode x) = f x) ↔
      ∃! g : RealProjective n → Y, Continuous g ∧ ∀ x, g (sphereProject x) = f x := by
  constructor
  · exact sphereProject_descends f hf
  · rintro ⟨g, ⟨_, hg⟩, _⟩ x
    exact (hg (antipode x)).symm.trans
      ((_root_.congrArg g (sphereProject_antipode x)).trans (hg x))

/-- The unit vector along the specified coordinate axis. -/
def axis {n : Nat} (i : Fin (n + 1)) : UnitSphere n :=
  ⟨EuclideanSpace.single i 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single]
    norm_num⟩

/-- Distinct coordinate axes give distinct projective points. -/
theorem project_axis_injective (n : Nat) :
    Function.Injective (fun i : Fin (n + 1) => sphereProject (axis i)) := by
  intro i j h
  by_contra hij
  rcases (sphereProject_eq_iff _ _).mp h with he | hn
  · have hc := _root_.congrArg (fun v : Vector n => v i) he
    simp [axis, hij] at hc
  · have hc := _root_.congrArg (fun v : Vector n => v i) hn
    simp [axis, hij] at hc

/-- In particular the topological projective plane has two distinct points. -/
theorem rp2_distinct_axes :
    sphereProject (axis (n := 2) 0) ≠ sphereProject (axis (n := 2) 1) :=
  fun h => (by decide : (0 : Fin 3) ≠ 1) (project_axis_injective 2 h)

/-- Record the normalization equality as a computational path over RPⁿ. -/
def normalizePath {n : Nat} (v : NonzeroVector n) :
    ComputationalPaths.Path (sphereProject (normalize v)) (project v) :=
  ComputationalPaths.Path.stepChain (sphereProject_normalize v)

/-- Record the antipodal identification as a computational path over RPⁿ. -/
def antipodalPath {n : Nat} (x : UnitSphere n) :
    ComputationalPaths.Path (sphereProject (antipode x)) (sphereProject x) :=
  ComputationalPaths.Path.stepChain (sphereProject_antipode x)


end

end ComputationalPaths.Path.Topology.TopologicalRealProjective
