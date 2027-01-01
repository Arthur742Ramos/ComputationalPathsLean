/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Data.NNReal.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Nonnegative barycentric coordinates on Mathlib's topological simplices

Mathlib now defines `SimplexCategory.toTop` through the real standard simplex
`Convexity.StdSimplex ℝ (Fin (n + 1))`, a finitely supported probability
distribution. It used to use functions into `ℝ≥0` with sum one,
under the names `SimplexCategory.toTopObj`, `toTopMap` and `toTopObjOneHomeo`,
which have been removed.

The nerve-realization modules argue with `ℝ≥0`-valued barycentric coordinates.
This file provides that interface on top of the current Mathlib simplex:
`toTopObj n` *is* the real simplex, so its points are the points of
`SimplexCategory.toTop`, and `p i : ℝ≥0` is its `i`-th coordinate.
-/

open CategoryTheory Simplicial NNReal Convexity

namespace SimplexCategory

noncomputable section

/-- The topological simplex associated to `x : SimplexCategory`: the real
standard simplex underlying `SimplexCategory.toTop`. -/
abbrev toTopObj (x : SimplexCategory) : Type :=
  StdSimplex ℝ (Fin (x.len + 1))

namespace toTopObj

variable {x : SimplexCategory}

instance : TopologicalSpace x.toTopObj :=
  inferInstanceAs (TopologicalSpace (StdSimplex ℝ (Fin (x.len + 1))))

instance : PathConnectedSpace x.toTopObj :=
  inferInstanceAs (PathConnectedSpace (StdSimplex ℝ (Fin (x.len + 1))))

instance : Unique ⦋0⦌.toTopObj :=
  inferInstanceAs (Unique (StdSimplex ℝ (Fin 1)))

/-- The barycentric coordinate `p i`, as a nonnegative real. -/
def coord (p : x.toTopObj) (i : ToType x) : ℝ≥0 :=
  ⟨p.1 i, StdSimplex.weights_nonneg (w := p) i⟩

instance : CoeFun x.toTopObj fun _ => ToType x → ℝ≥0 :=
  ⟨coord⟩

theorem coe_coord (p : x.toTopObj) (i : ToType x) :
    ((p i : ℝ≥0) : ℝ) = p.1 i := rfl

@[ext]
theorem ext (f g : x.toTopObj) (h : (f : ToType x → ℝ≥0) = g) : f = g := by
  apply StdSimplex.ext
  exact Finsupp.ext (fun i => _root_.congrArg NNReal.toReal (congrFun h i))

theorem sum_eq_one (p : x.toTopObj) : ∑ i, p i = 1 :=
  NNReal.eq (by
    rw [NNReal.coe_sum]
    exact StdSimplex.total_of_fintype p)

@[continuity, fun_prop]
theorem continuous_coord (i : ToType x) :
    Continuous fun p : x.toTopObj => p i := by
  change Continuous (fun p : x.toTopObj =>
    (⟨p.1 i, StdSimplex.weights_nonneg (w := p) i⟩ : ℝ≥0))
  have hc : Continuous (fun p : x.toTopObj => p.1 i) :=
    StdSimplex.continuous_weights_apply ℝ i
  exact hc.subtype_mk _

/-- Build a point of the simplex from nonnegative coordinates of sum one. -/
def ofCoords (f : ToType x → ℝ≥0) (h : ∑ i, f i = 1) : x.toTopObj :=
  { weights := Finsupp.equivFunOnFinite.symm (fun i => (f i : ℝ))
    nonneg := fun i => by simpa using (f i).2
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      have hr := _root_.congrArg NNReal.toReal h
      rw [NNReal.coe_sum] at hr
      simpa using hr }

@[simp]
theorem ofCoords_apply (f : ToType x → ℝ≥0) (h : ∑ i, f i = 1)
    (i : ToType x) : (ofCoords f h) i = f i := by
  apply NNReal.eq
  simp [ofCoords, coord] <;> rfl

theorem continuous_ofCoords {Y : Type*} [TopologicalSpace Y]
    {f : Y → ToType x → ℝ≥0} (h : ∀ y, ∑ i, f y i = 1)
    (hf : ∀ i, Continuous fun y => f y i) :
    Continuous fun y => ofCoords (f y) (h y) := by
  change Continuous (fun y => (ofCoords (f y) (h y) : StdSimplex ℝ (ToType x)))
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (ToType x)).continuous_iff.mpr
  apply continuous_pi
  intro i
  change Continuous (fun y => ((ofCoords (f y) (h y)) i : ℝ))
  simp only [ofCoords_apply]
  exact NNReal.continuous_coe.comp (hf i)

end toTopObj

@[simp]
theorem toTopObj_zero_apply_zero (f : ⦋0⦌.toTopObj) :
    f (0 : Fin 1) = 1 := by
  have h := f.sum_eq_one
  exact (Fin.sum_univ_one (f : Fin 1 → ℝ≥0)).symm.trans h

theorem toTopObj_one_add_eq_one (f : ⦋1⦌.toTopObj) :
    f (0 : Fin 2) + f (1 : Fin 2) = 1 := by
  have h := f.sum_eq_one
  exact (Fin.sum_univ_two (f : Fin 2 → ℝ≥0)).symm.trans h

/-- The topological one-simplex is homeomorphic to the unit interval through
its zeroth coordinate. -/
noncomputable def toTopObjOneHomeo : ⦋1⦌.toTopObj ≃ₜ unitInterval :=
  StdSimplex.homeomorphI.trans unitInterval.symmHomeomorph

theorem toTopObjOneHomeo_symm_apply_zero (t : unitInterval) :
    (toTopObjOneHomeo.symm t) (0 : Fin 2) = unitInterval.toNNReal t := by
  apply NNReal.eq
  change (StdSimplex.homeomorphI.symm (unitInterval.symm t)).weights 0 = (t : ℝ)
  have h : (StdSimplex.homeomorphI.symm (unitInterval.symm t)).weights 1 =
      (unitInterval.symm t : ℝ) := by
    have ht := _root_.congrArg Subtype.val (StdSimplex.homeomorphI.apply_symm_apply (unitInterval.symm t))
    simpa only [StdSimplex.homeomorphI_apply_coe] using ht
  calc
    _ = (1 : ℝ) - (StdSimplex.homeomorphI.symm (unitInterval.symm t)).weights 1 :=
      eq_sub_of_add_eq (StdSimplex.total_fin_two _)
    _ = (t : ℝ) := by rw [h, unitInterval.coe_symm_eq]; ring

theorem toTopObjOneHomeo_symm_apply_one (t : unitInterval) :
    (toTopObjOneHomeo.symm t) (1 : Fin 2) =
      unitInterval.toNNReal (unitInterval.symm t) := by
  apply NNReal.eq
  change (StdSimplex.homeomorphI.symm (unitInterval.symm t)).weights 1 =
    (unitInterval.symm t : ℝ)
  have ht := _root_.congrArg Subtype.val (StdSimplex.homeomorphI.apply_symm_apply (unitInterval.symm t))
  simpa only [StdSimplex.homeomorphI_apply_coe] using ht

/-- The map of topological simplices induced by `f`; this is the function
underlying `SimplexCategory.toTop.map f`. -/
noncomputable def toTopMap {x y : SimplexCategory} (f : x ⟶ y)
    (g : x.toTopObj) : y.toTopObj :=
  StdSimplex.map f g

open Classical in
@[simp]
theorem coe_toTopMap {x y : SimplexCategory} (f : x ⟶ y) (g : x.toTopObj)
    (i : ToType y) :
    toTopMap f g i = ∑ j ∈ Finset.univ.filter (f · = i), g j := by
  apply NNReal.eq
  rw [NNReal.coe_sum]
  simp only [toTopObj.coe_coord]
  let g' : StdSimplex ℝ (ToType x) := g
  change (StdSimplex.map (R := ℝ) (f : ToType x → ToType y) g').weights i =
    ∑ j ∈ Finset.univ.filter (f · = i), g'.weights j
  rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finsupp.sum_apply,
    ← Finset.sum_eq_of_subset (s₁ := { j | f j = i }) (by simp)
      _ (fun j _ hj => Finsupp.single_eq_of_ne' (by simpa using hj))]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  obtain rfl : f j = i := by simpa using hj
  simp

@[continuity, fun_prop]
theorem continuous_toTopMap {x y : SimplexCategory} (f : x ⟶ y) :
    Continuous (toTopMap f) :=
  StdSimplex.continuous_map ℝ f

end

end SimplexCategory
