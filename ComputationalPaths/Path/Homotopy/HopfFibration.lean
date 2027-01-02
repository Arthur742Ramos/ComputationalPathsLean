/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import Mathlib.Topology.Category.TopCat.Sphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import ComputationalPaths.Path.Rewrite.SimpleEquiv
import ComputationalPaths.Path.Homotopy.Fibration
import ComputationalPaths.Path.Homotopy.FundamentalGroup

/-!
# Hopf Fibration (Mathlib interface)

The Hopf fibration is a map `S³ → S²` with fiber `S¹`.  A `HopfFibrationData` is a continuous map
between Mathlib's spheres that is locally trivial with fiber `S¹`.  `hopfFibration` is the classical
one, `(z, w) ↦ (2 z w̄, |z|² - |w|²)`, written in real coordinates.  The file then derives the fiber
sequence and its first consequences.

Key identities additionally carry computational `Path` witnesses.

## Key Results

- `HopfFibrationData`: a locally trivial map `S³ → S²` with fiber `S¹`
- `hopfMap`, `hopfFibration`: the classical Hopf map, with a proof that it is locally trivial
- `HopfFibrationData.fiber_nonempty`: such a map is surjective, so a constant map isn't one
  (`const_not_hopf`)
- `HopfFibrationData.fiber_homeomorph_circle`: every fiber is homeomorphic to `S¹`
- `hopfFiberSeq`: the fiber sequence `S¹ → S³ → S²`
- `hopfFiberIncl_isEmbedding`, `range_hopfFiberIncl`: the map `S¹ → S³` is an embedding onto the
  fiber
- `hopfFiberSeq_exact`: exactness at the total space
- `hopfInducedPi1Map`: induced map on `π₁` from the Hopf projection

`Path` companions:
- `hopfBaseProj_path`
- `hopfFiberEquiv_roundtrip_path`, `hopfFiberEquiv_fwd_roundtrip_path`
- `hopfFiberIncl_proj_path`, `hopfFiberSeq_exact_path`

## References

- Hatcher, *Algebraic Topology*, Example 4.45
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace HopfFibration

open Fibration

noncomputable section

universe u v

/-! ## Sphere aliases -/

/-- The 1-sphere `S¹` as a Mathlib `TopCat` sphere. -/
abbrev S1 : Type u := TopCat.sphere (n := 1)

/-- The 2-sphere `S²` as a Mathlib `TopCat` sphere. -/
abbrev S2 : Type u := TopCat.sphere (n := 2)

/-- The 3-sphere `S³` as a Mathlib `TopCat` sphere. -/
abbrev S3 : Type u := TopCat.sphere (n := 3)

/-! ## Coordinates on spheres -/

/-- The coordinates of a point of the `n`-sphere. -/
def coord {n : ℕ} (x : (TopCat.sphere n : TopCat.{u})) (i : Fin (n + 1)) : ℝ :=
  x.down.1 i

@[fun_prop] theorem continuous_coord {n : ℕ} (i : Fin (n + 1)) :
    Continuous fun x : (TopCat.sphere n : TopCat.{u}) => coord x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
    (continuous_subtype_val.comp continuous_uliftDown)

theorem coord_sum {n : ℕ} (x : (TopCat.sphere n : TopCat.{u})) :
    ∑ i, coord x i ^ 2 = 1 := by
  have h : ‖(x.down.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 x.down.2
  show ∑ i, (x.down.1 i) ^ 2 = 1
  rw [← EuclideanSpace.real_norm_sq_eq, h, one_pow]

/-- The point of the `n`-sphere with given coordinates. -/
def spherePoint {n : ℕ} (v : Fin (n + 1) → ℝ) (h : ∑ i, v i ^ 2 = 1) :
    (TopCat.sphere n : TopCat.{u}) :=
  ULift.up ⟨WithLp.toLp 2 v, by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, one_pow]
    exact h⟩

@[simp] theorem coord_spherePoint {n : ℕ} (v : Fin (n + 1) → ℝ) (h : ∑ i, v i ^ 2 = 1)
    (i : Fin (n + 1)) : coord (spherePoint.{u} v h) i = v i := rfl

theorem sphere_ext {n : ℕ} {x y : (TopCat.sphere n : TopCat.{u})}
    (h : ∀ i, coord x i = coord y i) : x = y := by
  apply ULift.ext
  apply Subtype.ext
  exact PiLp.ext h

theorem continuous_spherePoint {n : ℕ} {A : Type*} [TopologicalSpace A]
    {v : A → Fin (n + 1) → ℝ} (hv : Continuous v) (h : ∀ a, ∑ i, v a i ^ 2 = 1) :
    Continuous fun a => spherePoint.{u} (v a) (h a) :=
  continuous_uliftUp.comp (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp hv) _)

/-! ## Hopf fibration data -/

/-- A map `p` is trivial over the set `U` with fiber `F`: there is a homeomorphism
`p⁻¹(U) ≃ U × F` over `U`. -/
def IsTrivialOver {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] (F : Type*)
    [TopologicalSpace F] (p : E → B) (U : Set B) : Prop :=
  ∃ h : (p ⁻¹' U) ≃ₜ U × F, ∀ x, ((h x).1 : B) = p x

/-- The fiber of a map has the subspace topology. -/
instance instTopologicalSpaceFiber {E B : Type u} [TopologicalSpace E] (p : E → B) (b : B) :
    TopologicalSpace (Fiber p b) :=
  instTopologicalSpaceSubtype

/-- If `p` is trivial over `U` with fiber `F`, then the fiber of `p` over each point of `U` is
homeomorphic to `F`. -/
theorem IsTrivialOver.fiberHomeomorph {E B : Type u} {F : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [TopologicalSpace F] {p : E → B} {U : Set B} (hU : IsTrivialOver F p U)
    {b : B} (hb : b ∈ U) :
    Nonempty (Fiber p b ≃ₜ F) := by
  obtain ⟨h, hh⟩ := hU
  have mem : ∀ x : Fiber p b, x.1 ∈ p ⁻¹' U := fun x => by
    show p x.1 ∈ U
    rw [x.2]; exact hb
  refine ⟨{ toFun := fun x => (h ⟨x.1, mem x⟩).2
            invFun := fun c => ⟨(h.symm (⟨b, hb⟩, c)).1, by rw [← hh, h.apply_symm_apply]⟩
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }⟩
  · rintro ⟨x, hx⟩
    subst hx
    apply Subtype.ext
    show (h.symm (⟨p x, hb⟩, (h ⟨x, hb⟩).2)).1 = x
    have e : ((⟨p x, hb⟩ : U), (h ⟨x, hb⟩).2) = h ⟨x, hb⟩ :=
      Prod.ext (Subtype.ext (hh ⟨x, hb⟩).symm) rfl
    rw [e, h.symm_apply_apply]
  · intro c
    show (h (h.symm (⟨b, hb⟩, c))).2 = c
    rw [h.apply_symm_apply]
  · exact continuous_snd.comp (h.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
  · exact Continuous.subtype_mk (continuous_subtype_val.comp
      (h.symm.continuous.comp (continuous_const.prodMk continuous_id))) _

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- Data for the Hopf fibration `S³ → S²` with fiber `S¹`: a fiber bundle with these three
spaces.  A bundle over `S²` with fiber `S¹` whose total space is `S³` is the Hopf bundle up to
orientation, but this classification is not proved here. -/
structure HopfFibrationData.{u_1, u_2} where
  /-- The Hopf projection `S³ → S²`. -/
  proj : S3.{u_1} → S2
  /-- The projection is continuous. -/
  proj_continuous : Continuous proj
  /-- Every point of `S²` has an open neighbourhood over which the projection is trivial. -/
  locally_trivial : ∀ b : S2, ∃ U : Set S2, IsOpen U ∧ b ∈ U ∧ IsTrivialOver S1.{u_2} proj U
  /-- Basepoint in `S²`. -/
  base : S2
  /-- Basepoint in `S³` lying over `base`. -/
  baseTotal : S3
  /-- The projection sends `baseTotal` to `base`. -/
  base_proj : proj baseTotal = base
  /-- Identification of the fiber over `base` with `S¹`. -/
  fiberEquiv : SimpleEquiv.{_, u_2 + 1} (Fiber proj base) S1
  /-- The identification is continuous. -/
  fiberEquiv_continuous : Continuous fiberEquiv.toFun
  /-- Its inverse is continuous. -/
  fiberEquiv_symm_continuous : Continuous fiberEquiv.invFun

/-- The chosen identification of the fiber over the base point with `S¹`, as a homeomorphism. -/
def HopfFibrationData.fiberHomeomorph.{u_1, u_2} (data : HopfFibrationData.{u_1, u_2}) :
    Fiber data.proj data.base ≃ₜ S1.{u_2} where
  toFun := data.fiberEquiv.toFun
  invFun := data.fiberEquiv.invFun
  left_inv := data.fiberEquiv.left_inv
  right_inv := data.fiberEquiv.right_inv
  continuous_toFun := data.fiberEquiv_continuous
  continuous_invFun := data.fiberEquiv_symm_continuous

/-- The fibers over all points are homeomorphic to the circle. -/
theorem HopfFibrationData.fiber_homeomorph_circle.{u_1, u_2}
    (data : HopfFibrationData.{u_1, u_2}) (b : S2) :
    Nonempty (Fiber data.proj b ≃ₜ S1.{u_2}) := by
  obtain ⟨U, -, hb, hU⟩ := data.locally_trivial b
  exact hU.fiberHomeomorph hb

/-- The fibers over all points are in bijection with the circle.  `fiber_homeomorph_circle` has the
topology too. -/
theorem HopfFibrationData.fiber_circle.{u_1, u_2} (data : HopfFibrationData.{u_1, u_2})
    (b : S2) : Nonempty (SimpleEquiv (Fiber data.proj b) S1.{u_2}) := by
  obtain ⟨h⟩ := data.fiber_homeomorph_circle b
  exact ⟨⟨h, h.symm, h.symm_apply_apply, h.apply_symm_apply⟩⟩

/-- The Hopf projection is surjective. -/
theorem HopfFibrationData.fiber_nonempty (data : HopfFibrationData) (b : S2) :
    ∃ x, data.proj x = b := by
  obtain ⟨e⟩ := data.fiber_circle b
  let x := e.invFun (spherePoint ![1, 0] (by simp [Fin.sum_univ_two]))
  exact ⟨x.1, x.2⟩

/-- A constant map is not a Hopf projection. -/
theorem const_not_hopf (c : S2) : ¬ ∃ data : HopfFibrationData, data.proj = fun _ => c := by
  rintro ⟨data, h⟩
  have key : ∀ b : S2, c = b := by
    intro b
    obtain ⟨x, hx⟩ := data.fiber_nonempty b
    rw [h] at hx
    exact hx
  have e := (key (spherePoint ![1, 0, 0] (by simp [Fin.sum_univ_three]))).symm.trans
    (key (spherePoint ![-1, 0, 0] (by simp [Fin.sum_univ_three])))
  have e' := _root_.congrArg (fun x => coord x 0) e
  simp at e'
  norm_num at e'

/-! ## The classical Hopf map -/

theorem coord_sum_one (l : S1.{u}) : coord l 0 ^ 2 + coord l 1 ^ 2 = 1 := by
  have h := coord_sum l
  rwa [Fin.sum_univ_two] at h

theorem coord_sum_two (b : S2.{u}) : coord b 0 ^ 2 + coord b 1 ^ 2 + coord b 2 ^ 2 = 1 := by
  have h := coord_sum b
  rwa [Fin.sum_univ_three] at h

theorem coord_sum_three (x : S3.{u}) :
    coord x 0 ^ 2 + coord x 1 ^ 2 + coord x 2 ^ 2 + coord x 3 ^ 2 = 1 := by
  have h := coord_sum x
  rwa [Fin.sum_univ_four] at h

/-- **The Hopf map** `(z, w) ↦ (2 z w̄, |z|² - |w|²)`, with `z = x₀ + i x₁` and `w = x₂ + i x₃`. -/
def hopfMap (x : S3.{u}) : S2.{u} :=
  spherePoint ![2 * (coord x 0 * coord x 2 + coord x 1 * coord x 3),
    2 * (coord x 1 * coord x 2 - coord x 0 * coord x 3),
    coord x 0 ^ 2 + coord x 1 ^ 2 - coord x 2 ^ 2 - coord x 3 ^ 2] (by
    have h := coord_sum_three x
    refine (Fin.sum_univ_three _).trans ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (coord x 0 ^ 2 + coord x 1 ^ 2 + coord x 2 ^ 2 + coord x 3 ^ 2 + 1) * h)

theorem hopfMap_zero (x : S3.{u}) :
    coord (hopfMap x) 0 = 2 * (coord x 0 * coord x 2 + coord x 1 * coord x 3) := rfl

theorem hopfMap_one (x : S3.{u}) :
    coord (hopfMap x) 1 = 2 * (coord x 1 * coord x 2 - coord x 0 * coord x 3) := rfl

theorem hopfMap_two (x : S3.{u}) :
    coord (hopfMap x) 2 = coord x 0 ^ 2 + coord x 1 ^ 2 - coord x 2 ^ 2 - coord x 3 ^ 2 := rfl

theorem continuous_hopfMap : Continuous hopfMap.{u} := by
  refine continuous_spherePoint (continuous_pi fun i => ?_) _
  fin_cases i <;> (dsimp; fun_prop)

/-- The points of the base where the section below is defined: all but the south pole. -/
def northChart : Set S2.{u} := {b | -1 < coord b 2}

/-- The radius `|z|` of the points over `b`. -/
def radius (b : S2.{u}) : ℝ := √((1 + coord b 2) / 2)

theorem radius_pos {b : S2.{u}} (hb : b ∈ northChart) : 0 < radius b :=
  Real.sqrt_pos.2 (by have : -1 < coord b 2 := hb; linarith)

theorem radius_sq {b : S2.{u}} (hb : b ∈ northChart) : radius b ^ 2 = (1 + coord b 2) / 2 :=
  Real.sq_sqrt (by have : -1 < coord b 2 := hb; linarith)

@[fun_prop] theorem continuous_radius : Continuous radius.{u} :=
  Real.continuous_sqrt.comp (by fun_prop)

theorem radius_hopf_sq {x : S3.{u}} (hx : hopfMap x ∈ northChart) :
    radius (hopfMap x) ^ 2 = coord x 0 ^ 2 + coord x 1 ^ 2 := by
  rw [radius_sq hx, hopfMap_two]
  linear_combination (-1 / 2 : ℝ) * coord_sum_three x

/-- The phase `z / |z|` of a point. -/
def phase (x : hopfMap.{u} ⁻¹' northChart) : S1.{v} :=
  spherePoint ![coord x.1 0 / radius (hopfMap x.1), coord x.1 1 / radius (hopfMap x.1)] (by
    have h := radius_pos (b := hopfMap x.1) x.2
    have h2 := radius_hopf_sq (x := x.1) x.2
    refine (Fin.sum_univ_two _).trans ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_pow, div_pow, ← add_div, ← h2, div_self (pow_pos h 2).ne'])

/-- The point over `b` with a given phase. -/
def withPhase (b : northChart.{u}) (l : S1.{v}) : S3.{u} :=
  spherePoint ![coord l 0 * radius b.1, coord l 1 * radius b.1,
    (coord l 0 * coord b.1 0 + coord l 1 * coord b.1 1) / (2 * radius b.1),
    (coord l 1 * coord b.1 0 - coord l 0 * coord b.1 1) / (2 * radius b.1)] (by
    have h := radius_pos b.2
    have h2 := radius_sq b.2
    have hl := coord_sum_one l
    have hb := coord_sum_two b.1
    have ht : coord b.1 2 = 2 * radius b.1 ^ 2 - 1 := by linarith
    refine (Fin.sum_univ_four _).trans ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [ht] at hb
    field_simp
    linear_combination (4 * radius b.1 ^ 4 + coord b.1 0 ^ 2 + coord b.1 1 ^ 2) * hl + hb)

theorem hopfMap_withPhase (b : northChart.{u}) (l : S1.{v}) :
    hopfMap (withPhase b l) = b.1 := by
  have h := radius_pos b.2
  have h2 := radius_sq b.2
  have hl := coord_sum_one l
  have hb := coord_sum_two b.1
  have ht : coord b.1 2 = 2 * radius b.1 ^ 2 - 1 := by linarith
  apply sphere_ext
  intro i
  fin_cases i
  · show 2 * (coord l 0 * radius b.1 * ((coord l 0 * coord b.1 0 + coord l 1 * coord b.1 1) /
        (2 * radius b.1)) + coord l 1 * radius b.1 * ((coord l 1 * coord b.1 0 -
        coord l 0 * coord b.1 1) / (2 * radius b.1))) = coord b.1 0
    field_simp
    linear_combination coord b.1 0 * hl
  · show 2 * (coord l 1 * radius b.1 * ((coord l 0 * coord b.1 0 + coord l 1 * coord b.1 1) /
        (2 * radius b.1)) - coord l 0 * radius b.1 * ((coord l 1 * coord b.1 0 -
        coord l 0 * coord b.1 1) / (2 * radius b.1))) = coord b.1 1
    field_simp
    linear_combination coord b.1 1 * hl
  · show (coord l 0 * radius b.1) ^ 2 + (coord l 1 * radius b.1) ^ 2 -
        ((coord l 0 * coord b.1 0 + coord l 1 * coord b.1 1) / (2 * radius b.1)) ^ 2 -
        ((coord l 1 * coord b.1 0 - coord l 0 * coord b.1 1) / (2 * radius b.1)) ^ 2 = coord b.1 2
    rw [ht] at hb ⊢
    field_simp
    linear_combination (4 * radius b.1 ^ 4 - coord b.1 0 ^ 2 - coord b.1 1 ^ 2) * hl - hb

/-- The Hopf map is trivial away from the south pole. -/
theorem hopfMap_trivial_north : IsTrivialOver S1.{v} hopfMap.{u} northChart := by
  refine ⟨{ toFun := fun x => (⟨hopfMap x.1, x.2⟩, phase x)
            invFun := fun q => ⟨withPhase q.1 q.2, by
              show hopfMap _ ∈ northChart
              rw [hopfMap_withPhase]; exact q.1.2⟩
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun _ => rfl⟩
  · rintro ⟨x, hx⟩
    have h := radius_pos (b := hopfMap x) hx
    have h2 := radius_hopf_sq (x := x) hx
    apply Subtype.ext
    apply sphere_ext
    intro i
    fin_cases i
    · show coord x 0 / radius (hopfMap x) * radius (hopfMap x) = coord x 0
      exact div_mul_cancel₀ _ h.ne'
    · show coord x 1 / radius (hopfMap x) * radius (hopfMap x) = coord x 1
      exact div_mul_cancel₀ _ h.ne'
    · show (coord x 0 / radius (hopfMap x) * (2 * (coord x 0 * coord x 2 + coord x 1 * coord x 3)) +
          coord x 1 / radius (hopfMap x) * (2 * (coord x 1 * coord x 2 - coord x 0 * coord x 3))) /
          (2 * radius (hopfMap x)) = coord x 2
      field_simp
      linear_combination -coord x 2 * h2
    · show (coord x 1 / radius (hopfMap x) * (2 * (coord x 0 * coord x 2 + coord x 1 * coord x 3)) -
          coord x 0 / radius (hopfMap x) * (2 * (coord x 1 * coord x 2 - coord x 0 * coord x 3))) /
          (2 * radius (hopfMap x)) = coord x 3
      field_simp
      linear_combination -coord x 3 * h2
  · rintro ⟨b, l⟩
    have h := radius_pos b.2
    have e := hopfMap_withPhase b l
    refine Prod.ext (Subtype.ext e) (sphere_ext fun i => ?_)
    fin_cases i
    · show coord l 0 * radius b.1 / radius (hopfMap (withPhase b l)) = coord l 0
      rw [e]
      exact mul_div_cancel_right₀ _ h.ne'
    · show coord l 1 * radius b.1 / radius (hopfMap (withPhase b l)) = coord l 1
      rw [e]
      exact mul_div_cancel_right₀ _ h.ne'
  · have hr : Continuous fun x : hopfMap.{u} ⁻¹' northChart => radius (hopfMap x.1) :=
      continuous_radius.comp (continuous_hopfMap.comp continuous_subtype_val)
    have hc : ∀ i, Continuous fun x : hopfMap.{u} ⁻¹' northChart => coord x.1 i :=
      fun i => (continuous_coord i).comp continuous_subtype_val
    refine (Continuous.subtype_mk (continuous_hopfMap.comp continuous_subtype_val) _).prodMk ?_
    refine continuous_spherePoint (continuous_pi fun i => ?_) _
    fin_cases i
    · exact (hc 0).div hr fun x => (radius_pos x.2).ne'
    · exact (hc 1).div hr fun x => (radius_pos x.2).ne'
  · have hr : Continuous fun q : northChart.{u} × S1.{v} => radius q.1.1 :=
      continuous_radius.comp (continuous_subtype_val.comp continuous_fst)
    have hb : ∀ i, Continuous fun q : northChart.{u} × S1.{v} => coord q.1.1 i :=
      fun i => (continuous_coord i).comp (continuous_subtype_val.comp continuous_fst)
    have hl : ∀ i, Continuous fun q : northChart.{u} × S1.{v} => coord q.2 i :=
      fun i => (continuous_coord i).comp continuous_snd
    have h2 : ∀ q : northChart.{u} × S1.{v}, 2 * radius q.1.1 ≠ 0 :=
      fun q => (mul_pos two_pos (radius_pos q.1.2)).ne'
    refine Continuous.subtype_mk (continuous_spherePoint (continuous_pi fun i => ?_) _) _
    fin_cases i
    · exact (hl 0).mul hr
    · exact (hl 1).mul hr
    · exact (((hl 0).mul (hb 0)).add ((hl 1).mul (hb 1))).div (continuous_const.mul hr) h2
    · exact (((hl 1).mul (hb 0)).sub ((hl 0).mul (hb 1))).div (continuous_const.mul hr) h2

/-- A symmetry of a map moves the sets over which it is trivial. -/
theorem IsTrivialOver.symmetry {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace F] {p : E → B} (hp : Continuous p) {U : Set B} (h : IsTrivialOver F p U)
    (φ : E ≃ₜ E) (ψ : B ≃ₜ B) (e : ∀ x, p (φ x) = ψ (p x)) :
    IsTrivialOver F p (ψ ⁻¹' U) := by
  obtain ⟨H, hH⟩ := h
  have mem : ∀ x : p ⁻¹' (ψ ⁻¹' U), φ x.1 ∈ p ⁻¹' U := fun x => by
    show p (φ x.1) ∈ U
    rw [e]; exact x.2
  have over : ∀ q : (ψ ⁻¹' U : Set B) × F,
      p (φ.symm (H.symm (⟨ψ q.1.1, q.1.2⟩, q.2)).1) = q.1.1 := by
    intro q
    apply ψ.injective
    rw [← e, φ.apply_symm_apply, ← hH, H.apply_symm_apply]
  refine ⟨{ toFun := fun x => (⟨p x.1, x.2⟩, (H ⟨φ x.1, mem x⟩).2)
            invFun := fun q => ⟨φ.symm (H.symm (⟨ψ q.1.1, q.1.2⟩, q.2)).1, by
              show p _ ∈ ψ ⁻¹' U
              rw [over]; exact q.1.2⟩
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun _ => rfl⟩
  · rintro ⟨x, hx⟩
    apply Subtype.ext
    show φ.symm (H.symm (⟨ψ (p x), hx⟩, (H ⟨φ x, mem ⟨x, hx⟩⟩).2)).1 = x
    have e' : ((⟨ψ (p x), hx⟩ : U), (H ⟨φ x, mem ⟨x, hx⟩⟩).2) = H ⟨φ x, mem ⟨x, hx⟩⟩ :=
      Prod.ext (Subtype.ext (by rw [hH]; exact (e x).symm)) rfl
    rw [e', H.symm_apply_apply, φ.symm_apply_apply]
  · rintro ⟨b, f⟩
    refine Prod.ext (Subtype.ext (over (b, f))) ?_
    show (H ⟨φ (φ.symm (H.symm (⟨ψ b.1, b.2⟩, f)).1), _⟩).2 = f
    have e' : (⟨φ (φ.symm (H.symm (⟨ψ b.1, b.2⟩, f)).1), by
        rw [φ.apply_symm_apply]; exact (H.symm _).2⟩ : p ⁻¹' U) = H.symm (⟨ψ b.1, b.2⟩, f) :=
      Subtype.ext (φ.apply_symm_apply _)
    rw [e', H.apply_symm_apply]
  · exact (Continuous.subtype_mk (hp.comp continuous_subtype_val) _).prodMk
      (continuous_snd.comp (H.continuous.comp
        (Continuous.subtype_mk (φ.continuous.comp continuous_subtype_val) _)))
  · refine Continuous.subtype_mk (φ.symm.continuous.comp (continuous_subtype_val.comp
      (H.symm.continuous.comp ?_))) _
    exact (Continuous.subtype_mk (ψ.continuous.comp (continuous_subtype_val.comp
      continuous_fst)) _).prodMk continuous_snd

theorem swap_sum (x : S3.{u}) :
    ∑ i, ![coord x 2, coord x 3, coord x 0, coord x 1] i ^ 2 = 1 := by
  have h := coord_sum_three x
  refine (Fin.sum_univ_four _).trans ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

theorem halfTurn_sum (b : S2.{u}) : ∑ i, ![coord b 0, -coord b 1, -coord b 2] i ^ 2 = 1 := by
  have h := coord_sum_two b
  refine (Fin.sum_univ_three _).trans ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

theorem continuous_swap : Continuous fun x : S3.{u} => (spherePoint _ (swap_sum x) : S3.{u}) :=
  continuous_spherePoint (continuous_pi fun i => by fin_cases i <;> exact continuous_coord _) _

theorem continuous_halfTurn :
    Continuous fun b : S2.{u} => (spherePoint _ (halfTurn_sum b) : S2.{u}) :=
  continuous_spherePoint (continuous_pi fun i => by
    fin_cases i
    · exact continuous_coord 0
    · exact (continuous_coord 1).neg
    · exact (continuous_coord 2).neg) _

/-- Exchange the two complex coordinates. -/
def swapTotal : S3.{u} ≃ₜ S3.{u} where
  toFun x := spherePoint _ (swap_sum x)
  invFun x := spherePoint _ (swap_sum x)
  left_inv x := sphere_ext fun i => by fin_cases i <;> rfl
  right_inv x := sphere_ext fun i => by fin_cases i <;> rfl
  continuous_toFun := continuous_swap
  continuous_invFun := continuous_swap

/-- The half turn `(X, Y, t) ↦ (X, -Y, -t)`. -/
def halfTurn : S2.{u} ≃ₜ S2.{u} where
  toFun b := spherePoint _ (halfTurn_sum b)
  invFun b := spherePoint _ (halfTurn_sum b)
  left_inv b := sphere_ext fun i => by
    fin_cases i
    · rfl
    · exact neg_neg (coord b 1)
    · exact neg_neg (coord b 2)
  right_inv b := sphere_ext fun i => by
    fin_cases i
    · rfl
    · exact neg_neg (coord b 1)
    · exact neg_neg (coord b 2)
  continuous_toFun := continuous_halfTurn
  continuous_invFun := continuous_halfTurn

theorem hopfMap_swapTotal (x : S3.{u}) : hopfMap (swapTotal x) = halfTurn (hopfMap x) := by
  apply sphere_ext
  intro i
  fin_cases i
  · show 2 * (coord x 2 * coord x 0 + coord x 3 * coord x 1) =
      2 * (coord x 0 * coord x 2 + coord x 1 * coord x 3)
    ring
  · show 2 * (coord x 3 * coord x 0 - coord x 2 * coord x 1) =
      -(2 * (coord x 1 * coord x 2 - coord x 0 * coord x 3))
    ring
  · show coord x 2 ^ 2 + coord x 3 ^ 2 - coord x 0 ^ 2 - coord x 1 ^ 2 =
      -(coord x 0 ^ 2 + coord x 1 ^ 2 - coord x 2 ^ 2 - coord x 3 ^ 2)
    ring

theorem isOpen_northChart : IsOpen northChart.{u} :=
  isOpen_lt continuous_const (continuous_coord 2)

/-- **The Hopf map is locally trivial** with fiber `S¹`. -/
theorem hopfMap_locally_trivial (b : S2.{u}) :
    ∃ U : Set S2.{u}, IsOpen U ∧ b ∈ U ∧ IsTrivialOver S1.{v} hopfMap U := by
  by_cases hb : -1 < coord b 2
  · exact ⟨northChart, isOpen_northChart, hb, hopfMap_trivial_north⟩
  · refine ⟨halfTurn ⁻¹' northChart, isOpen_northChart.preimage halfTurn.continuous, ?_,
      hopfMap_trivial_north.symmetry continuous_hopfMap swapTotal halfTurn hopfMap_swapTotal⟩
    show -1 < -coord b 2
    linarith

/-- The base point `(1, 0)` of `S³`. -/
def hopfBasePoint : S3.{u} :=
  spherePoint ![1, 0, 0, 0] (by simp [Fin.sum_univ_four])

/-- The fiber of the Hopf map over the image of the base point is homeomorphic to the circle. -/
theorem hopfMap_fiber_homeomorph :
    Nonempty (Fiber hopfMap.{u} (hopfMap hopfBasePoint) ≃ₜ S1.{v}) := by
  obtain ⟨U, -, hb, hU⟩ := hopfMap_locally_trivial.{u, v} (hopfMap hopfBasePoint)
  exact hU.fiberHomeomorph hb

/-- A homeomorphism from the fiber of the Hopf map over the image of the base point to the
circle. -/
def hopfMapFiberHomeomorph : Fiber hopfMap.{u} (hopfMap hopfBasePoint) ≃ₜ S1.{v} :=
  Classical.choice hopfMap_fiber_homeomorph

/-- The fiber of the Hopf map over the image of the base point is in bijection with the circle, by
the homeomorphism `hopfMapFiberHomeomorph`. -/
theorem hopfMap_fiber_circle :
    Nonempty (SimpleEquiv (Fiber hopfMap.{u} (hopfMap hopfBasePoint)) S1.{v}) :=
  let h := hopfMapFiberHomeomorph
  ⟨⟨h, h.symm, h.symm_apply_apply, h.apply_symm_apply⟩⟩

/-- **The classical Hopf fibration.** -/
noncomputable def hopfFibration : HopfFibrationData.{u, v} where
  proj := hopfMap
  proj_continuous := continuous_hopfMap
  locally_trivial := hopfMap_locally_trivial
  base := hopfMap hopfBasePoint
  baseTotal := hopfBasePoint
  base_proj := rfl
  fiberEquiv :=
    { toFun := hopfMapFiberHomeomorph
      invFun := hopfMapFiberHomeomorph.symm
      left_inv := hopfMapFiberHomeomorph.symm_apply_apply
      right_inv := hopfMapFiberHomeomorph.apply_symm_apply }
  fiberEquiv_continuous := hopfMapFiberHomeomorph.continuous
  fiberEquiv_symm_continuous := hopfMapFiberHomeomorph.symm.continuous

/-! ## Path witnesses for the Hopf data -/

/-- `Path` witnessing the base-projection condition. -/
noncomputable def hopfBaseProj_path (data : HopfFibrationData) :
    ComputationalPaths.Path (data.proj data.baseTotal) data.base :=
  ComputationalPaths.Path.stepChain data.base_proj

/-- `Path` witnessing that the fiber equivalence round-trip is the identity. -/
noncomputable def hopfFiberEquiv_roundtrip_path (data : HopfFibrationData)
    (x : Fiber data.proj data.base) :
    ComputationalPaths.Path
      (data.fiberEquiv.invFun (data.fiberEquiv.toFun x)) x :=
  ComputationalPaths.Path.stepChain (data.fiberEquiv.left_inv x)

/-- `Path` witnessing the forward round-trip of the fiber equivalence. -/
noncomputable def hopfFiberEquiv_fwd_roundtrip_path (data : HopfFibrationData) (x : S1) :
    ComputationalPaths.Path
      (data.fiberEquiv.toFun (data.fiberEquiv.invFun x)) x :=
  ComputationalPaths.Path.stepChain (data.fiberEquiv.right_inv x)

/-! ## Fiber sequence package -/

/-- The fiber of the Hopf projection over the chosen basepoint. -/
abbrev hopfFiber (data : HopfFibrationData) : Type u :=
  Fiber data.proj data.base

/-- Transport in Hopf fibers along a base path. -/
noncomputable def hopfFiberTransport (data : HopfFibrationData) {b₁ b₂ : S2} (p : Path b₁ b₂) :
    Fiber data.proj b₁ → Fiber data.proj b₂ :=
  Path.transport (D := fun b => Fiber data.proj b) p

/-- Fiber transport along composite paths composes via `Path.trans`. -/
theorem hopfFiberTransport_trans (data : HopfFibrationData) {b₁ b₂ b₃ : S2}
    (p : Path b₁ b₂) (q : Path b₂ b₃) (x : Fiber data.proj b₁) :
    hopfFiberTransport data (Path.trans p q) x =
      hopfFiberTransport data q (hopfFiberTransport data p x) := by
  simpa [hopfFiberTransport] using
    (Path.transport_trans (D := fun b => Fiber data.proj b) p q x)

/-- The Hopf fiber sequence `S¹ → S³ → S²`. -/
noncomputable def hopfFiberSeq (data : HopfFibrationData) : FiberSeq S1 S3 S2 where
  proj := data.proj
  baseB := data.base
  baseE := data.baseTotal
  base_proj := Path.stepChain data.base_proj
  toFiber := data.fiberEquiv.invFun
  fromFiber := data.fiberEquiv.toFun
  left_inv := data.fiberEquiv.right_inv
  right_inv := data.fiberEquiv.left_inv

/-! ## Applications -/

/-- The inclusion of the Hopf fiber into the total space. -/
noncomputable def hopfFiberIncl (data : HopfFibrationData) : S1 → S3 :=
  (hopfFiberSeq data).incl

/-- The fiber inclusion is a topological embedding of the circle. -/
theorem hopfFiberIncl_isEmbedding (data : HopfFibrationData) :
    Topology.IsEmbedding (hopfFiberIncl data) :=
  Topology.IsEmbedding.subtypeVal.comp data.fiberHomeomorph.symm.isEmbedding

/-- The image of the fiber inclusion is the whole fiber over the base point. -/
theorem range_hopfFiberIncl (data : HopfFibrationData) :
    Set.range (hopfFiberIncl data) = data.proj ⁻¹' {data.base} := by
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    exact (data.fiberEquiv.invFun c).2
  · intro hx
    exact ⟨data.fiberEquiv.toFun ⟨x, hx⟩,
      _root_.congrArg Subtype.val (data.fiberEquiv.left_inv ⟨x, hx⟩)⟩

/-- The projection of the fiber inclusion is the Hopf basepoint. -/
noncomputable def hopfFiberIncl_proj (data : HopfFibrationData) (x : S1) :
    Path (data.proj (hopfFiberIncl data x)) data.base :=
  (hopfFiberSeq data).proj_incl x

/-- `Path` witnessing that the fiber inclusion projects to the base. -/
noncomputable def hopfFiberIncl_proj_path (data : HopfFibrationData) (x : S1) :
    ComputationalPaths.Path (data.proj (hopfFiberIncl data x)) data.base :=
  (hopfFiberSeq data).proj_incl x

/-- The Hopf fiber sequence is exact at the total space. -/
noncomputable def hopfFiberSeq_exact (data : HopfFibrationData) :
    IsExactAt (hopfFiberSeq data) := by
  refine { incl_to_base := ?_, base_from_fiber := ?_ }
  · intro f
    exact (hopfFiberSeq data).proj_incl f
  · intro e h
    refine ⟨(hopfFiberSeq data).fromFiber ⟨e, h.toEq⟩, ?_⟩
    have h' := (hopfFiberSeq data).right_inv ⟨e, h.toEq⟩
    have h'' : (hopfFiberSeq data).incl
        ((hopfFiberSeq data).fromFiber ⟨e, h.toEq⟩) = e := by
      exact _root_.congrArg Fiber.point h'
    exact Path.stepChain h''

/-- `Path` witnessing exactness: incl composed with proj yields the base. -/
noncomputable def hopfFiberSeq_exact_path (data : HopfFibrationData) (f : S1) :
    ComputationalPaths.Path
      (data.proj ((hopfFiberSeq data).incl f))
      data.base :=
  (hopfFiberSeq data).proj_incl f

/-- Fiber transport along a composite base path decomposes. -/
theorem hopfFiberTransport_trans_path (data : HopfFibrationData)
    {b₁ b₂ b₃ : S2}
    (p : Path b₁ b₂) (q : Path b₂ b₃) (x : Fiber data.proj b₁) :
    hopfFiberTransport data (Path.trans p q) x =
      hopfFiberTransport data q (hopfFiberTransport data p x) :=
  hopfFiberTransport_trans data p q x

/-- Fiber transport along the reflexive path is the identity. -/
@[simp] theorem hopfFiberTransport_refl (data : HopfFibrationData)
    {b : S2} (x : Fiber data.proj b) :
    hopfFiberTransport data (Path.refl b) x = x := by
  simp [hopfFiberTransport, Path.transport]

/-- Fiber transport along `symm p` is a left inverse of transport along `p`. -/
theorem hopfFiberTransport_symm_left (data : HopfFibrationData)
    {b₁ b₂ : S2} (p : Path b₁ b₂) (x : Fiber data.proj b₁) :
    hopfFiberTransport data (Path.symm p)
      (hopfFiberTransport data p x) = x := by
  unfold hopfFiberTransport
  exact Path.transport_symm_left (D := fun b => Fiber data.proj b) p x

/-- Fiber transport along `symm p` is a right inverse of transport along `p`. -/
theorem hopfFiberTransport_symm_right (data : HopfFibrationData)
    {b₁ b₂ : S2} (p : Path b₁ b₂) (y : Fiber data.proj b₂) :
    hopfFiberTransport data p
      (hopfFiberTransport data (Path.symm p) y) = y := by
  unfold hopfFiberTransport
  exact Path.transport_symm_right (D := fun b => Fiber data.proj b) p y

/-- The induced map on `π₁` from the Hopf projection. -/
noncomputable def hopfInducedPi1Map (data : HopfFibrationData) :
    π₁(S3, data.baseTotal) → π₁(S2, data.base) :=
  by
    intro α
    refine Eq.ndrec (motive := fun b => π₁(S2, b)) ?_ data.base_proj
    exact Fibration.inducedPi1Map data.proj data.baseTotal α

end

end HopfFibration
end Homotopy
end Path
end ComputationalPaths
