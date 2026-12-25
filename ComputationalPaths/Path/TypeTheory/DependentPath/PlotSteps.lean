/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Functions from the interval into a discrete group

`Plot.Steps H` is the set of all functions from the unit interval into a group `H`.  The distance of
two functions is the measure of the set where they differ.

* `Plot.Steps.mix r a b`: follow `b` up to the time `r` and then `a`.  This is continuous in all
  arguments, so the space is contractible.
* `Plot.Steps.isLocallyConstant`: `H` acts by multiplication, and two continuous families over the
  same orbits differ by a locally constant element.

So the orbits form a space with the loops of `H` and nothing above (`PlotCover.lean`).
-/

namespace ComputationalPaths.DependentPath.Plot

open unitInterval MeasureTheory Topology

universe w

/-- Functions from the interval to `H`, with the distance below. -/
@[ext] structure Steps (H : Type w) where
  /-- The function. -/
  val : I → H

namespace Steps

variable {H : Type w}

/-- The distance of two functions is the size of the set where they differ. -/
noncomputable instance : PseudoEMetricSpace (Steps H) where
  edist a b := volume {x | a.val x ≠ b.val x}
  edist_self a := by simp
  edist_comm a b := by simp only [ne_comm]
  edist_triangle a b c := by
    refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
    by_contra k
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at k hx
    exact hx (k.1.trans k.2)

theorem edist_def (a b : Steps H) : edist a b = volume {x | a.val x ≠ b.val x} := rfl

open Classical in
/-- Follow `b` up to the time `r` and then `a`. -/
noncomputable def mix (r : I) (a b : Steps H) : Steps H :=
  ⟨fun x => if x < r ∨ r = 1 then b.val x else a.val x⟩

@[simp] theorem mix_zero (a b : Steps H) : mix 0 a b = a :=
  Steps.ext (funext fun x => if_neg (by
    rintro (h | h)
    · exact not_lt.2 x.2.1 h
    · exact zero_ne_one h))

@[simp] theorem mix_one (a b : Steps H) : mix 1 a b = b :=
  Steps.ext (funext fun _ => if_pos (.inr rfl))

@[simp] theorem mix_self (r : I) (a : Steps H) : mix r a a = a :=
  Steps.ext (funext fun _ => ite_self _)

theorem edist_mix (r r' : I) (a a' b b' : Steps H) :
    edist (mix r a b) (mix r' a' b') ≤ edist a a' + edist b b' + volume (Set.uIcc r r') := by
  have h₁ : volume ({1} : Set I) = 0 := by simp
  have : volume (Set.uIcc r r') = volume (Set.uIcc r r' ∪ {1}) := by
    refine le_antisymm (measure_mono Set.subset_union_left) ?_
    refine (measure_union_le _ _).trans ?_
    rw [h₁, add_zero]
  rw [this]
  refine (measure_mono fun x hx => ?_).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))
  by_contra k
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Set.mem_singleton_iff] at k
  obtain ⟨⟨ha, hb⟩, hr, hx1⟩ := k
  refine hx ?_
  have hlt : x < 1 := lt_of_le_of_ne x.2.2 fun h => hx1 h
  have e : (x < r ∨ r = 1) ↔ (x < r' ∨ r' = 1) := by
    have e₁ : ∀ r : I, (x < r ∨ r = 1) ↔ x < r := fun r =>
      ⟨fun h => h.elim id fun h => h ▸ hlt, .inl⟩
    rw [e₁, e₁]
    constructor
    · intro h; by_contra h'
      exact hr (Set.mem_uIcc.2 (.inr ⟨not_lt.1 h', h.le⟩))
    · intro h; by_contra h'
      exact hr (Set.mem_uIcc.2 (.inl ⟨not_lt.1 h', h.le⟩))
  simp only [mix, e, ha, hb]

variable {P : Type} [TopologicalSpace P]

theorem continuous_mix {r : P → I} {a b : P → Steps H} (hr : Continuous r) (ha : Continuous a)
    (hb : Continuous b) : Continuous fun p => mix (r p) (a p) (b p) := by
  refine continuous_iff_continuousAt.2 fun p₀ => tendsto_iff_edist_tendsto_0.2 ?_
  have h₁ := tendsto_iff_edist_tendsto_0.1 (ha.tendsto p₀)
  have h₂ := tendsto_iff_edist_tendsto_0.1 (hb.tendsto p₀)
  have h₃ : Filter.Tendsto (fun p => volume (Set.uIcc (r p) (r p₀))) (𝓝 p₀) (𝓝 0) := by
    have := tendsto_iff_edist_tendsto_0.1 (hr.tendsto p₀)
    refine this.congr fun p => ?_
    rw [unitInterval.volume_uIcc, edist_comm]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
    fun p => edist_mix _ _ _ _ _ _
  simpa using (h₁.add h₂).add h₃

variable [Group H]

instance : MulAction H (Steps H) where
  smul g a := ⟨fun x => g * a.val x⟩
  one_smul _ := Steps.ext (funext fun _ => one_mul _)
  mul_smul _ _ _ := Steps.ext (funext fun _ => mul_assoc _ _ _)

theorem smul_val (g : H) (a : Steps H) (x : I) : (g • a).val x = g * a.val x := rfl

/-- The constant function. -/
def const (g : H) : Steps H := ⟨fun _ => g⟩

theorem smul_const (g h : H) : g • const h = const (g * h) := rfl

omit [Group H] in
theorem const_injective : Function.Injective (const : H → Steps H) := fun _ _ h =>
  congrFun (congrArg val h) 0

@[simp] theorem edist_smul' (g : H) (a b : Steps H) : edist (g • a) (g • b) = edist a b := by
  simp only [edist_def, smul_val, ne_eq, mul_right_inj]

/-- Multiply with a locally constant function. -/
theorem continuous_smul' {g : P → H} {a : P → Steps H} (hg : IsLocallyConstant g)
    (ha : Continuous a) : Continuous fun p => g p • a p := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  have h : ContinuousAt (fun p => g p₀ • a p) p₀ := tendsto_iff_edist_tendsto_0.2 (by
    simpa using tendsto_iff_edist_tendsto_0.1 (ha.tendsto p₀))
  refine h.congr ?_
  filter_upwards [hg.eventually_eq p₀] with p hp
  rw [hp]

/-- Two continuous families differ by a locally constant factor. -/
theorem isLocallyConstant {g : P → H} {a b : P → Steps H} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ p, b p = g p • a p) : IsLocallyConstant g := by
  refine (IsLocallyConstant.iff_eventually_eq g).2 fun p₀ => ?_
  have h₁ := (tendsto_iff_edist_tendsto_0.1 (ha.tendsto p₀)).eventually
    (gt_mem_nhds (show (0 : ENNReal) < 1 / 2 by simp))
  have h₂ := (tendsto_iff_edist_tendsto_0.1 (hb.tendsto p₀)).eventually
    (gt_mem_nhds (show (0 : ENNReal) < 1 / 2 by simp))
  filter_upwards [h₁, h₂] with p h₁ h₂
  obtain ⟨x, hx⟩ : ∃ x, x ∉ {x | (a p).val x ≠ (a p₀).val x} ∪
      {x | (b p).val x ≠ (b p₀).val x} := by
    by_contra k
    have k : {x | (a p).val x ≠ (a p₀).val x} ∪ {x | (b p).val x ≠ (b p₀).val x} = Set.univ :=
      Set.eq_univ_of_forall fun x => by_contra fun hx => k ⟨x, hx⟩
    have l := (measure_union_le (μ := volume) _ _).trans_lt (ENNReal.add_lt_add h₁ h₂)
    rw [k, measure_univ, ENNReal.add_halves] at l
    exact lt_irrefl _ l
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hx
  have e := hx.2
  rw [h, h, smul_val, smul_val, hx.1] at e
  exact mul_right_cancel e

end Steps

end ComputationalPaths.DependentPath.Plot
