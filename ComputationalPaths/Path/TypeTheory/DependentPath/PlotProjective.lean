/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotTurn
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotValues
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Ring

/-!
# A space with a path between paths that is not contractible

The points are the complex polynomials up to scalars, which is the infinite complex projective
space.  A family of points is continuous if it lifts to polynomials of bounded degree with
continuous coefficients.  The space has a multiplication, so a square that is not contractible gives
one at every point.

* `Plot.projSpace`: the space.  `Plot.Lifts.ratio`: two lifts differ by a continuous scalar.
* `Plot.turnAt`: multiply with a square that covers a projective line once.
* `Plot.turnAt_not_contractible`: there is no homotopy from this square to the constant one that
  fixes the boundary.  The constant coefficient of the first one turns once around zero.
-/

namespace ComputationalPaths.DependentPath.Plot

open unitInterval Polynomial

/-- Points of the infinite projective space: polynomials up to scalars, with leading
coefficient `1`. -/
abbrev Proj : Type := {f : ℂ[X] // f.Monic}

/-- A continuous family of points: up to scalars, the coefficients are continuous. -/
structure Lifts {P : Type} [TopologicalSpace P] (f : P → Proj) (e : P → ℂ[X]) : Prop where
  /-- The coefficients are continuous. -/
  cont : ∀ i, Continuous fun p => (e p).coeff i
  /-- The degree is bounded. -/
  bound : ∃ n, ∀ p, (e p).natDegree ≤ n
  /-- The polynomial at `p` is a multiple of `f p`. -/
  eq : ∀ p, ∃ k : ℂ, k ≠ 0 ∧ e p = C k * (f p).1

theorem Lifts.ne {P : Type} [TopologicalSpace P] {f : P → Proj} {e : P → ℂ[X]} (h : Lifts f e)
    (p : P) : e p ≠ 0 := by
  obtain ⟨k, hk, he⟩ := h.eq p
  rw [he]; exact mul_ne_zero (C_ne_zero.2 hk) (f p).2.ne_zero

theorem Lifts.comp {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {f : P → Proj}
    {e : P → ℂ[X]} (h : Lifts f e) {g : Q → P} (hg : Continuous g) :
    Lifts (fun q => f (g q)) fun q => e (g q) :=
  ⟨fun i => (h.cont i).comp hg, h.bound.imp fun _ k _ => k _, fun _ => h.eq _⟩

/-- Two lifts differ by a continuous scalar. -/
theorem Lifts.ratio {P : Type} [TopologicalSpace P] {f : P → Proj} {e e' : P → ℂ[X]}
    (h : Lifts f e) (h' : Lifts f e') :
    ∃ θ : P → ℂ, Continuous θ ∧ (∀ p, θ p ≠ 0) ∧ ∀ p, e' p = C (θ p) * e p := by
  obtain ⟨n, hn⟩ := h.bound
  choose k hk ek using h.eq
  choose k' hk' ek' using h'.eq
  have e₀ : ∀ p, e' p = C (k' p / k p) * e p := fun p => by
    rw [ek', ek, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ (hk p)]
  let N : P → ℂ := fun p => ∑ i ∈ Finset.range (n + 1), (e p).coeff i * star ((e p).coeff i)
  let T : P → ℂ := fun p => ∑ i ∈ Finset.range (n + 1), (e' p).coeff i * star ((e p).coeff i)
  have hN : ∀ p, N p ≠ 0 := fun p => by
    have : N p = ((∑ i ∈ Finset.range (n + 1), Complex.normSq ((e p).coeff i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => Complex.mul_conj _
    rw [this, Complex.ofReal_ne_zero]
    refine (Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
      ⟨(e p).natDegree, Finset.mem_range.2 (Nat.lt_succ_of_le (hn p)), ?_⟩).ne'
    exact Complex.normSq_pos.2 (leadingCoeff_ne_zero.2 (h.ne p))
  have hT : ∀ p, T p = k' p / k p * N p := fun p => by
    simp only [T, N, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e₀ p, coeff_C_mul, mul_assoc]
  have c := h.cont
  have c' := h'.cont
  have e₁ : ∀ p, T p / N p = k' p / k p := fun p => by rw [hT, mul_div_cancel_right₀ _ (hN p)]
  refine ⟨fun p => T p / N p, Continuous.div ?_ ?_ hN, fun p => ?_, fun p => ?_⟩
  · exact continuous_finsetSum _ fun i _ => (c' i).mul (c i).star
  · exact continuous_finsetSum _ fun i _ => (c i).mul (c i).star
  · change T p / N p ≠ 0
    rw [e₁]; exact div_ne_zero (hk' p) (hk p)
  · change e' p = C (T p / N p) * e p
    rw [e₁]; exact e₀ p

theorem Lifts.scale {P : Type} [TopologicalSpace P] {f : P → Proj} {e : P → ℂ[X]} (h : Lifts f e)
    {θ : P → ℂ} (hθ : Continuous θ) (hθ' : ∀ p, θ p ≠ 0) : Lifts f fun p => C (θ p) * e p := by
  refine ⟨fun i => ?_, ?_, fun p => ?_⟩
  · simp only [coeff_C_mul]; exact hθ.mul (h.cont i)
  · obtain ⟨n, hn⟩ := h.bound
    exact ⟨n, fun p => (natDegree_C_mul_le _ _).trans (hn p)⟩
  · obtain ⟨k, hk, e⟩ := h.eq p
    exact ⟨θ p * k, mul_ne_zero (hθ' p) hk, by rw [e, C_mul, mul_assoc]⟩

/-- The infinite projective space. -/
def projSpace : PlotSpace Proj where
  Pl f := ∃ e, Lifts f e
  comp := fun ⟨_, h⟩ hg => ⟨_, h.comp hg⟩
  const x := ⟨fun _ => x.1, fun _ => continuous_const, ⟨_, fun _ => le_rfl⟩,
    fun _ => ⟨1, one_ne_zero, by simp⟩⟩
  glue := by
    intro P _ φ w hφ ⟨e, h⟩ ⟨e', h'⟩
    have hs : Continuous fun p => (p, φ p) := by fun_prop
    have k := h.comp hs
    have k' := h'.comp hs
    simp only [min_self] at k
    simp only [max_self] at k'
    obtain ⟨θ, cθ, nθ, eθ⟩ := k.ratio k'
    have h₂ := h.scale (θ := fun z => θ z.1) (by fun_prop) fun z => nθ _
    refine ⟨fun z => if z.2 ≤ φ z.1 then C (θ z.1) * e z else e' z, fun i => ?_, ?_, fun z => ?_⟩
    · have := Continuous.if_le (h₂.cont i) (h'.cont i) (f := fun z : P × I => z.2)
        (g := fun z : P × I => φ z.1) (by fun_prop) (by fun_prop) fun z hz => by
          have := congrArg (fun q => q.coeff i) (eθ z.1)
          have ez : (z.1, φ z.1) = z := Prod.ext rfl hz.symm
          rw [ez] at this; exact this.symm
      refine this.congr fun z => ?_
      split_ifs <;> rfl
    · obtain ⟨n, hn⟩ := h₂.bound
      obtain ⟨n', hn'⟩ := h'.bound
      refine ⟨max n n', fun z => ?_⟩
      split_ifs
      · exact (hn z).trans (le_max_left _ _)
      · exact (hn' z).trans (le_max_right _ _)
    · split_ifs with hz
      · have := h₂.eq z
        rwa [min_eq_left hz] at this
      · have := h'.eq z
        rwa [max_eq_left (not_le.1 hz).le] at this

/-! ## A path between paths that is not contractible -/

noncomputable instance : Inhabited Proj := ⟨⟨1, monic_one⟩⟩

/-- A function that turns once around `0` along the boundary of the square. -/
noncomputable def loopFn (r s : I) : ℂ :=
  (1 - (s : ℝ)) + (s : ℝ) * Complex.exp (2 * Real.pi * Complex.I * (r : ℝ))

/-- A function that is `0` exactly on the boundary of the square. -/
noncomputable def bump (r s : I) : ℂ := (((r : ℝ) * (1 - r) * (s * (1 - s)) : ℝ) : ℂ)

theorem continuous_loopFn : Continuous fun z : I × I => loopFn z.1 z.2 := by
  unfold loopFn; fun_prop

theorem continuous_bump : Continuous fun z : I × I => bump z.1 z.2 := by
  unfold bump; fun_prop

theorem side_of_bump {r s : I} (h : bump r s = 0) : r = 0 ∨ r = 1 ∨ s = 0 ∨ s = 1 := by
  have h := Complex.ofReal_eq_zero.1 h
  rcases mul_eq_zero.1 h with h | h <;> rcases mul_eq_zero.1 h with h | h
  · exact .inl (Subtype.ext h)
  · exact .inr (.inl (Subtype.ext (by simp only [Set.Icc.coe_one]; linarith)))
  · exact .inr (.inr (.inl (Subtype.ext h)))
  · exact .inr (.inr (.inr (Subtype.ext (by simp only [Set.Icc.coe_one]; linarith))))

theorem bump_side {r s : I} (h : r = 0 ∨ r = 1 ∨ s = 0 ∨ s = 1) : bump r s = 0 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [bump]

theorem loopFn_side {r s : I} (h : r = 0 ∨ r = 1 ∨ s = 0 ∨ s = 1) : loopFn r s ≠ 0 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [loopFn, Complex.exp_two_pi_mul_I]

/-- The square that covers a line of the projective space once. -/
noncomputable def cap (r s : I) : ℂ[X] := C (loopFn r s) + C (bump r s) * X

theorem cap_ne (r s : I) : cap r s ≠ 0 := fun h => by
  have h₀ := congrArg (fun p => p.coeff 0) h
  have h₁ := congrArg (fun p => p.coeff 1) h
  simp only [cap, coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one, coeff_C_zero, coeff_zero,
    coeff_C_succ, mul_zero, mul_one, add_zero, zero_add] at h₀ h₁
  exact loopFn_side (side_of_bump h₁) h₀

/-- The point of the projective space of a polynomial. -/
noncomputable def point (p : ℂ[X]) (h : p ≠ 0) : Proj :=
  ⟨p * C p.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv h⟩

/-- Move a point of the projective space by `cap`. -/
noncomputable def turnAt (r s : I) (x : Proj) : Proj :=
  ⟨x.1 * (point (cap r s) (cap_ne r s)).1, x.2.mul (point _ _).2⟩

theorem turnAt_side (r s : I) (x : Proj) (h : r = 0 ∨ r = 1 ∨ s = 0 ∨ s = 1) :
    turnAt r s x = x := by
  refine Subtype.ext ?_
  have e : cap r s = C (loopFn r s) := by rw [cap, bump_side h]; simp
  change x.1 * (cap r s * C (cap r s).leadingCoeff⁻¹) = x.1
  rw [e, leadingCoeff_C, ← C_mul, mul_inv_cancel₀ (loopFn_side h), C_1, mul_one]

theorem Lifts.turnAt {P : Type} [TopologicalSpace P] {f : P → Proj} {e : P → ℂ[X]} (h : Lifts f e)
    {r s : P → I} (hr : Continuous r) (hs : Continuous s) :
    Lifts (fun p => Plot.turnAt (r p) (s p) (f p)) fun p => e p * cap (r p) (s p) := by
  have c₁ : Continuous fun p => loopFn (r p) (s p) := continuous_loopFn.comp (hr.prodMk hs)
  have c₂ : Continuous fun p => bump (r p) (s p) := continuous_bump.comp (hr.prodMk hs)
  refine ⟨fun i => ?_, ?_, fun p => ?_⟩
  · simp only [coeff_mul]
    refine continuous_finsetSum _ fun x _ => (h.cont _).mul ?_
    simp only [cap, coeff_add, coeff_C_mul, coeff_C]
    refine .add ?_ (c₂.mul continuous_const)
    split_ifs
    · exact c₁
    · exact continuous_const
  · obtain ⟨n, hn⟩ := h.bound
    refine ⟨n + 1, fun p => natDegree_mul_le.trans (Nat.add_le_add (hn p) ?_)⟩
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  · obtain ⟨k, hk, he⟩ := h.eq p
    have hc := leadingCoeff_ne_zero.2 (cap_ne (r p) (s p))
    refine ⟨k * (cap (r p) (s p)).leadingCoeff, mul_ne_zero hk hc, ?_⟩
    change _ = _ * ((f p).1 * (cap (r p) (s p) * C (cap (r p) (s p)).leadingCoeff⁻¹))
    have : C (cap (r p) (s p)).leadingCoeff * C (cap (r p) (s p)).leadingCoeff⁻¹ = 1 := by
      rw [← C_mul, mul_inv_cancel₀ hc, C_1]
    rw [he, C_mul]
    linear_combination (-(C k * (f p).1 * cap (r p) (s p))) * this

theorem turn_loopFn : turn loopFn = 2 * Real.pi * Complex.I := by
  unfold turn
  rw [rise_eq (L := fun r => 2 * Real.pi * Complex.I * ((r : ℝ) : ℂ)) (by fun_prop)
      fun r => by simp [loopFn],
    rise_eq (L := fun _ => 0) (by fun_prop) fun r => by simp [loopFn],
    rise_eq (L := fun _ => 0) (by fun_prop) fun r => by simp [loopFn, Complex.exp_two_pi_mul_I],
    rise_eq (L := fun _ => 0) (by fun_prop) fun r => by simp [loopFn]]
  simp

/-- **The square `turnAt` can not be contracted** with a fixed boundary. -/
theorem turnAt_not_contractible {W : I × I × I → Proj} (hW : projSpace.Pl W)
    (h₀ : ∀ r s, W (0, r, s) = turnAt r s default) (h₁ : ∀ r s, W (1, r, s) = default)
    (hs : ∀ u r s, r = 0 ∨ r = 1 ∨ s = 0 ∨ s = 1 → W (u, r, s) = default) : False := by
  obtain ⟨e, he⟩ := hW
  have c := he.cont 0
  -- on the sides, and at the end, the constant coefficient has no zeros
  have k : ∀ z, W z = default → (e z).coeff 0 ≠ 0 := fun z hz => by
    obtain ⟨a, ha, h⟩ := he.eq z
    rw [h, hz]; simpa [default] using ha
  have t := turn_family (κ := fun u r s => (e (u, r, s)).coeff 0)
    (c.comp (g := fun z => (e z).coeff 0) (f := fun y : I × I => (y.1, y.2, 0)) (by fun_prop))
    (c.comp (f := fun y : I × I => (y.1, y.2, 1)) (by fun_prop))
    (c.comp (f := fun y : I × I => (y.1, 0, y.2)) (by fun_prop))
    (c.comp (f := fun y : I × I => (y.1, 1, y.2)) (by fun_prop))
    (fun u r s h => k _ (hs u r s h)) 0 1
  rw [turn_eq_zero (κ := fun r s => (e (1, r, s)).coeff 0)
    (c.comp (f := fun y : I × I => (1, y)) (by fun_prop))
    fun r s => k _ (h₁ r s)] at t
  -- at the start it differs from `loopFn` by a scalar
  have l₀ : Lifts (fun z : I × I => W (0, z)) fun z => e (0, z) := he.comp (by fun_prop)
  have l₁ : Lifts (fun z : I × I => W (0, z)) fun z => cap z.1 z.2 := by
    have : Lifts (fun _ : I × I => (default : Proj)) fun _ => 1 :=
      ⟨fun _ => continuous_const, ⟨0, fun _ => natDegree_one.le⟩,
        fun _ => ⟨1, one_ne_zero, by simp [default]⟩⟩
    have := this.turnAt (r := fun z => z.1) (s := fun z => z.2) (by fun_prop) (by fun_prop)
    simp only [one_mul] at this
    refine Eq.mp (congrArg (Lifts · _) (funext fun z => ?_)) this
    exact (h₀ _ _).symm
  obtain ⟨θ, cθ, nθ, eθ⟩ := l₁.ratio l₀
  have e₀ : (fun r s => (e (0, r, s)).coeff 0) = fun r s => θ (r, s) * loopFn r s := by
    funext r s
    rw [eθ (r, s), coeff_C_mul]
    simp [cap]
  have cl := continuous_loopFn
  rw [e₀, turn_mul (κ := fun r s => θ (r, s)) ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop,
      fun r s _ => nθ _⟩ ⟨cl.comp (by fun_prop : Continuous fun r : I => (r, (0 : I))),
      cl.comp (by fun_prop : Continuous fun r : I => (r, (1 : I))),
      cl.comp (by fun_prop : Continuous fun s : I => ((0 : I), s)),
      cl.comp (by fun_prop : Continuous fun s : I => ((1 : I), s)), fun r s h => loopFn_side h⟩,
    turn_eq_zero (κ := fun r s => θ (r, s)) (by fun_prop) fun r s => nθ _, turn_loopFn] at t
  simp [Real.pi_ne_zero] at t

end ComputationalPaths.DependentPath.Plot
