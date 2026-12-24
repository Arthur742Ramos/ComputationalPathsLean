/-
# Nonnegative barycentric coordinates on Mathlib's topological simplices

Mathlib now defines `SimplexCategory.toTop` through the real standard simplex
`stdSimplex ℝ (Fin (n + 1))`. It used to use functions into `ℝ≥0` with sum one,
under the names `SimplexCategory.toTopObj`, `toTopMap` and `toTopObjOneHomeo`,
which have been removed.

The nerve-realization modules argue with `ℝ≥0`-valued barycentric coordinates.
This file provides that interface on top of the current Mathlib simplex:
`toTopObj n` *is* the real simplex, so its points are the points of
`SimplexCategory.toTop`, and `p i : ℝ≥0` is its `i`-th coordinate.
-/

import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Data.NNReal.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# `ℝ≥0` coordinates on topological simplices

`SimplexCategory.toTopObj` is the real standard simplex, with coordinates in `ℝ≥0`
(`toTopObj.coord`, `toTopObj.ofCoords`) and face and degeneracy action `toTopMap`.
It also provides `toTopObjOneHomeo`, a homeomorphism from the one-simplex to the
unit interval.  `SimplexCategory.toTop` uses the same simplex up to `ULift`.
-/

open CategoryTheory Simplicial NNReal

namespace SimplexCategory

/-- The topological simplex associated to `x : SimplexCategory`: the real
standard simplex underlying `SimplexCategory.toTop`. -/
def toTopObj (x : SimplexCategory) : Type :=
  stdSimplex ℝ (Fin (x.len + 1))

namespace toTopObj

variable {x : SimplexCategory}

instance : TopologicalSpace x.toTopObj :=
  inferInstanceAs (TopologicalSpace (stdSimplex ℝ (Fin (x.len + 1))))

instance : PathConnectedSpace x.toTopObj :=
  inferInstanceAs (PathConnectedSpace (stdSimplex ℝ (Fin (x.len + 1))))

instance : Unique ⦋0⦌.toTopObj :=
  inferInstanceAs (Unique (stdSimplex ℝ (Fin 1)))

/-- The barycentric coordinate `p i`, as a nonnegative real. -/
def coord (p : x.toTopObj) (i : ToType x) : ℝ≥0 :=
  ⟨p.1 i, p.2.1 i⟩

instance : CoeFun x.toTopObj fun _ => ToType x → ℝ≥0 :=
  ⟨coord⟩

theorem coe_coord (p : x.toTopObj) (i : ToType x) :
    ((p i : ℝ≥0) : ℝ) = p.1 i := rfl

@[ext]
theorem ext (f g : x.toTopObj) (h : (f : ToType x → ℝ≥0) = g) : f = g :=
  Subtype.ext (funext fun i => _root_.congrArg NNReal.toReal (congrFun h i))

theorem sum_eq_one (p : x.toTopObj) : ∑ i, p i = 1 :=
  NNReal.eq (by
    rw [NNReal.coe_sum]
    exact p.2.2)

@[continuity, fun_prop]
theorem continuous_coord (i : ToType x) :
    Continuous fun p : x.toTopObj => p i :=
  Continuous.subtype_mk
    ((continuous_apply i).comp continuous_subtype_val) _

/-- Build a point of the simplex from nonnegative coordinates of sum one. -/
def ofCoords (f : ToType x → ℝ≥0) (h : ∑ i, f i = 1) : x.toTopObj :=
  ⟨fun i => (f i : ℝ), fun i => (f i).2, by
    have := _root_.congrArg NNReal.toReal h
    rwa [NNReal.coe_sum] at this⟩

@[simp]
theorem ofCoords_apply (f : ToType x → ℝ≥0) (h : ∑ i, f i = 1)
    (i : ToType x) : (ofCoords f h) i = f i := rfl

theorem continuous_ofCoords {Y : Type*} [TopologicalSpace Y]
    {f : Y → ToType x → ℝ≥0} (h : ∀ y, ∑ i, f y i = 1)
    (hf : ∀ i, Continuous fun y => f y i) :
    Continuous fun y => ofCoords (f y) (h y) :=
  Continuous.subtype_mk
    (continuous_pi fun i => NNReal.continuous_coe.comp (hf i)) _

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
  stdSimplexHomeomorphUnitInterval.trans unitInterval.symmHomeomorph

theorem toTopObjOneHomeo_symm_apply_zero (t : unitInterval) :
    (toTopObjOneHomeo.symm t) (0 : Fin 2) = unitInterval.toNNReal t := by
  apply NNReal.eq
  change (1 : ℝ) - (1 - (t : ℝ)) = t
  ring

theorem toTopObjOneHomeo_symm_apply_one (t : unitInterval) :
    (toTopObjOneHomeo.symm t) (1 : Fin 2) =
      unitInterval.toNNReal (unitInterval.symm t) := by
  apply NNReal.eq
  rfl

/-- The map of topological simplices induced by `f`; this is the function
underlying `SimplexCategory.toTop.map f`. -/
noncomputable def toTopMap {x y : SimplexCategory} (f : x ⟶ y)
    (g : x.toTopObj) : y.toTopObj :=
  stdSimplex.map f g

open Classical in
@[simp]
theorem coe_toTopMap {x y : SimplexCategory} (f : x ⟶ y) (g : x.toTopObj)
    (i : ToType y) :
    toTopMap f g i = ∑ j ∈ Finset.univ.filter (f · = i), g j := by
  apply NNReal.eq
  rw [NNReal.coe_sum]
  exact FunOnFinite.linearMap_apply_apply ℝ ℝ f g.1 i

@[continuity, fun_prop]
theorem continuous_toTopMap {x y : SimplexCategory} (f : x ⟶ y) :
    Continuous (toTopMap f) :=
  stdSimplex.continuous_map f

end SimplexCategory
