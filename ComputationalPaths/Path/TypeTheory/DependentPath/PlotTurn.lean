/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/-!
# How often a function turns around zero along the boundary of a square

* `Plot.exists_log`: a function without zeros on the square has a continuous logarithm.  This uses
  that the exponential function is a covering map.
* `Plot.turn κ`: how much the logarithm of `κ` grows around the boundary of the square.
* `Plot.turn_eq_zero`: it does not grow if `κ` has no zeros on the whole square.
* `Plot.turn_family`: it does not change in a continuous family.
* `Plot.turn_mul`: it sends products to sums.
-/

namespace ComputationalPaths.DependentPath.Plot

open unitInterval Complex

/-- A function without zeros on the square has a continuous logarithm. -/
theorem exists_log {f : I × I → ℂ} (hf : Continuous f) (h : ∀ z, f z ≠ 0) :
    ∃ L : I × I → ℂ, Continuous L ∧ ∀ z, exp (L z) = f z := by
  let c : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hc : Continuous c := continuous_projIcc
  let g : C(ℝ × ℝ, ℂ) := ⟨fun z => f (c z.1, c z.2), by fun_prop⟩
  obtain ⟨F, ⟨_, hF⟩, _⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts g (a₀ := (0, 0))
    (e₀ := log (g (0, 0))) (exp_log (h _)) fun z => h _
  refine ⟨fun z => F (z.1, z.2), by fun_prop, fun z => (congrFun hF (_, _)).trans ?_⟩
  exact congrArg f (Prod.ext (Set.projIcc_val zero_le_one z.1) (Set.projIcc_val zero_le_one z.2))

/-- Two logarithms differ by a constant. -/
theorem eq_of_exp_eq_one {L : I → ℂ} (hL : Continuous L) (h : ∀ s, exp (L s) = 1) (s t : I) :
    L s = L t := by
  have := isCoveringMap_exp.eq_of_comp_eq (g₁ := L) (g₂ := fun _ => L t) hL (by fun_prop)
    (funext fun s => Subtype.ext ((h s).trans (h t).symm)) t rfl
  exact congrFun this s

open Classical in
/-- How much the logarithm of a function grows from `0` to `1`. -/
noncomputable def rise (f : I → ℂ) : ℂ :=
  if h : ∃ L : I → ℂ, Continuous L ∧ ∀ s, exp (L s) = f s then h.choose 1 - h.choose 0 else 0

theorem rise_eq {f L : I → ℂ} (hL : Continuous L) (h : ∀ s, exp (L s) = f s) :
    rise f = L 1 - L 0 := by
  have k : ∃ L : I → ℂ, Continuous L ∧ ∀ s, exp (L s) = f s := ⟨L, hL, h⟩
  have k' := k.choose_spec
  rw [rise, dif_pos k]
  have := eq_of_exp_eq_one (L := fun s => k.choose s - L s) (k'.1.sub hL)
    (fun s => by rw [exp_sub, k'.2, h, div_self]; rw [← h]; exact exp_ne_zero _) 1 0
  linear_combination this

theorem exists_log₁ {f : I → ℂ} (hf : Continuous f) (h : ∀ s, f s ≠ 0) :
    ∃ L : I → ℂ, Continuous L ∧ ∀ s, exp (L s) = f s := by
  obtain ⟨L, hL, e⟩ := exists_log (f := fun z => f z.1) (by fun_prop) fun z => h _
  exact ⟨fun s => L (s, 0), by fun_prop, fun s => e _⟩

theorem rise_mul {f g : I → ℂ} (hf : Continuous f) (hf' : ∀ s, f s ≠ 0) (hg : Continuous g)
    (hg' : ∀ s, g s ≠ 0) : rise (fun s => f s * g s) = rise f + rise g := by
  obtain ⟨L, hL, e⟩ := exists_log₁ hf hf'
  obtain ⟨L', hL', e'⟩ := exists_log₁ hg hg'
  rw [rise_eq hL e, rise_eq hL' e', rise_eq (L := fun s => L s + L' s) (hL.add hL')
    fun s => by rw [exp_add, e, e']]
  ring

/-- `κ` is continuous and has no zeros on each side of the square. -/
structure Sides (κ : I → I → ℂ) : Prop where
  /-- The side `s = 0`. -/
  h₀ : Continuous fun r => κ r 0
  /-- The side `s = 1`. -/
  h₁ : Continuous fun r => κ r 1
  /-- The side `r = 0`. -/
  v₀ : Continuous fun s => κ 0 s
  /-- The side `r = 1`. -/
  v₁ : Continuous fun s => κ 1 s
  /-- There are no zeros on the boundary. -/
  ne : ∀ r s, r = 0 ∨ r = 1 ∨ s = 0 ∨ s = 1 → κ r s ≠ 0

/-- How much the logarithm grows around the square. -/
noncomputable def turn (κ : I → I → ℂ) : ℂ :=
  rise (fun r => κ r 1) - rise (fun r => κ r 0) - rise (fun s => κ 1 s) + rise fun s => κ 0 s

theorem turn_mul {κ μ : I → I → ℂ} (h : Sides κ) (h' : Sides μ) :
    turn (fun r s => κ r s * μ r s) = turn κ + turn μ := by
  unfold turn
  rw [rise_mul h.h₀ (fun s => h.ne _ _ (by simp)) h'.h₀ fun s => h'.ne _ _ (by simp),
    rise_mul h.h₁ (fun s => h.ne _ _ (by simp)) h'.h₁ fun s => h'.ne _ _ (by simp),
    rise_mul h.v₀ (fun s => h.ne _ _ (by simp)) h'.v₀ fun s => h'.ne _ _ (by simp),
    rise_mul h.v₁ (fun s => h.ne _ _ (by simp)) h'.v₁ fun s => h'.ne _ _ (by simp)]
  ring

/-- A function without zeros on the whole square does not turn. -/
theorem turn_eq_zero {κ : I → I → ℂ} (h : Continuous fun z : I × I => κ z.1 z.2)
    (h' : ∀ r s, κ r s ≠ 0) : turn κ = 0 := by
  obtain ⟨L, hL, e⟩ := exists_log h fun z => h' _ _
  unfold turn
  rw [rise_eq (L := fun r => L (r, 1)) (by fun_prop) fun r => e _,
    rise_eq (L := fun r => L (r, 0)) (by fun_prop) fun r => e _,
    rise_eq (L := fun s => L (1, s)) (by fun_prop) fun r => e _,
    rise_eq (L := fun s => L (0, s)) (by fun_prop) fun r => e _]
  ring

/-- The number of turns does not change along a continuous family. -/
theorem turn_family {κ : I → I → I → ℂ} (h₀ : Continuous fun y : I × I => κ y.1 y.2 0)
    (h₁ : Continuous fun y : I × I => κ y.1 y.2 1) (v₀ : Continuous fun y : I × I => κ y.1 0 y.2)
    (v₁ : Continuous fun y : I × I => κ y.1 1 y.2)
    (ne : ∀ u r s, r = 0 ∨ r = 1 ∨ s = 0 ∨ s = 1 → κ u r s ≠ 0) (u u' : I) :
    turn (κ u) = turn (κ u') := by
  obtain ⟨L₀, c₀, e₀⟩ := exists_log h₀ fun y => ne _ _ _ (by simp)
  obtain ⟨L₁, c₁, e₁⟩ := exists_log h₁ fun y => ne _ _ _ (by simp)
  obtain ⟨M₀, d₀, f₀⟩ := exists_log v₀ fun y => ne _ _ _ (by simp)
  obtain ⟨M₁, d₁, f₁⟩ := exists_log v₁ fun y => ne _ _ _ (by simp)
  have k : ∀ u, turn (κ u) = (L₁ (u, 1) - L₁ (u, 0)) - (L₀ (u, 1) - L₀ (u, 0)) -
      (M₁ (u, 1) - M₁ (u, 0)) + (M₀ (u, 1) - M₀ (u, 0)) := fun u => by
    unfold turn
    rw [rise_eq (L := fun r => L₁ (u, r)) (by fun_prop) fun r => e₁ _,
      rise_eq (L := fun r => L₀ (u, r)) (by fun_prop) fun r => e₀ _,
      rise_eq (L := fun s => M₁ (u, s)) (by fun_prop) fun r => f₁ _,
      rise_eq (L := fun s => M₀ (u, s)) (by fun_prop) fun r => f₀ _]
  rw [k, k]
  refine eq_of_exp_eq_one (L := fun u => (L₁ (u, 1) - L₁ (u, 0)) - (L₀ (u, 1) - L₀ (u, 0)) -
      (M₁ (u, 1) - M₁ (u, 0)) + (M₀ (u, 1) - M₀ (u, 0))) (by fun_prop) (fun u => ?_) u u'
  have n₀₀ := ne u 0 0 (by simp)
  have n₀₁ := ne u 0 1 (by simp)
  have n₁₀ := ne u 1 0 (by simp)
  have n₁₁ := ne u 1 1 (by simp)
  simp only [exp_add, exp_sub, e₀, e₁, f₀, f₁]
  field_simp

end ComputationalPaths.DependentPath.Plot
