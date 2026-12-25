/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotProjective

/-!
# How often a square covers the projective line

* `Plot.Closed f`: the square `f` in the projective space is constant on its boundary.
* `Plot.deg f`: how often it covers the line, times `2πi`.  This is how much the logarithm of the
  constant coefficient grows around the boundary, for any lift (`Plot.deg_eq`).
* `Plot.deg_family`: the degree does not change in a continuous family.
* `Plot.deg_param`, `Plot.deg_symm₁`, `Plot.deg_symm₂`: other parameters do not change it, and it
  changes its sign if one side is followed backwards.
* `Plot.deg_mul`: it sends products to sums.
* `Plot.deg_turnAt`: the square `Plot.turnAt` covers the line once.
-/

namespace ComputationalPaths.DependentPath.Plot

open unitInterval Polynomial

/-! ## Growth along reversed paths -/

theorem rise_symm {f : I → ℂ} (hf : Continuous f) (h : ∀ s, f s ≠ 0) :
    rise (fun s => f (σ s)) = - rise f := by
  obtain ⟨L, hL, e⟩ := exists_log₁ hf h
  rw [rise_eq hL e, rise_eq (L := fun s => L (σ s)) (by fun_prop) fun s => e _]
  simp

theorem Sides.symm₁ {κ : I → I → ℂ} (h : Sides κ) : Sides fun r s => κ (σ r) s :=
  ⟨h.h₀.comp continuous_symm, h.h₁.comp continuous_symm, by simpa using h.v₁, by simpa using h.v₀,
    fun r s k => h.ne _ _ (by rcases k with rfl | rfl | rfl | rfl <;> simp)⟩

theorem turn_symm₁ {κ : I → I → ℂ} (h : Sides κ) : turn (fun r s => κ (σ r) s) = - turn κ := by
  unfold turn
  rw [rise_symm h.h₁ fun s => h.ne _ _ (by simp), rise_symm h.h₀ fun s => h.ne _ _ (by simp)]
  simp only [symm_zero, symm_one]
  ring

theorem Sides.symm₂ {κ : I → I → ℂ} (h : Sides κ) : Sides fun r s => κ r (σ s) :=
  ⟨by simpa using h.h₁, by simpa using h.h₀, h.v₀.comp continuous_symm, h.v₁.comp continuous_symm,
    fun r s k => h.ne _ _ (by rcases k with rfl | rfl | rfl | rfl <;> simp)⟩

theorem turn_symm₂ {κ : I → I → ℂ} (h : Sides κ) : turn (fun r s => κ r (σ s)) = - turn κ := by
  unfold turn
  rw [rise_symm h.v₁ fun s => h.ne _ _ (by simp), rise_symm h.v₀ fun s => h.ne _ _ (by simp)]
  simp only [symm_zero, symm_one]
  ring

/-! ## Squares in the projective space -/

/-- A continuous square that is constant on the boundary. -/
structure Closed (f : I → I → Proj) : Prop where
  /-- The square is continuous. -/
  pl : projSpace.Pl fun z : I × I => f z.1 z.2
  /-- It is constant on the boundary. -/
  side : ∀ r s, r = 0 ∨ r = 1 ∨ s = 0 ∨ s = 1 → f r s = default

theorem Lifts.sides {f : I → I → Proj} (h : Closed f) {e : I × I → ℂ[X]}
    (he : Lifts (fun z => f z.1 z.2) e) : Sides fun r s => (e (r, s)).coeff 0 := by
  have c := he.cont 0
  refine ⟨c.comp (g := fun z => (e z).coeff 0) (f := fun r : I => (r, (0 : I))) (by fun_prop),
    c.comp (g := fun z => (e z).coeff 0) (f := fun r : I => (r, (1 : I))) (by fun_prop),
    c.comp (g := fun z => (e z).coeff 0) (f := fun s : I => ((0 : I), s)) (by fun_prop),
    c.comp (g := fun z => (e z).coeff 0) (f := fun s : I => ((1 : I), s)) (by fun_prop),
    fun r s k => ?_⟩
  obtain ⟨a, ha, e⟩ := he.eq (r, s)
  rw [e]
  simpa [h.side r s k, default] using ha

open Classical in
/-- How often a closed square covers the projective line, times `2πi`. -/
noncomputable def deg (f : I → I → Proj) : ℂ :=
  if h : ∃ e, Lifts (fun z : I × I => f z.1 z.2) e then turn fun r s => (h.choose (r, s)).coeff 0
  else 0

/-- Every lift gives the degree. -/
theorem deg_eq {f : I → I → Proj} (h : Closed f) {e : I × I → ℂ[X]}
    (he : Lifts (fun z => f z.1 z.2) e) : deg f = turn fun r s => (e (r, s)).coeff 0 := by
  have k : ∃ e, Lifts (fun z : I × I => f z.1 z.2) e := ⟨e, he⟩
  obtain ⟨θ, cθ, nθ, eθ⟩ := k.choose_spec.ratio he
  have e₀ : (fun r s => (e (r, s)).coeff 0) =
      fun r s => θ (r, s) * (k.choose (r, s)).coeff 0 := by
    funext r s; rw [eθ, coeff_C_mul]
  rw [deg, dif_pos k, e₀, turn_mul (κ := fun r s => θ (r, s)) ⟨by fun_prop, by fun_prop,
    by fun_prop, by fun_prop, fun r s _ => nθ _⟩ (Lifts.sides h k.choose_spec),
    turn_eq_zero (κ := fun r s => θ (r, s)) (by fun_prop) fun r s => nθ _, zero_add]

theorem Closed.const : Closed fun _ _ => default := ⟨projSpace.const _, fun _ _ _ => rfl⟩

@[simp] theorem deg_const : deg (fun _ _ => default) = 0 := by
  have he : Lifts (fun _ : I × I => (default : Proj)) fun _ => 1 :=
    ⟨fun _ => continuous_const, ⟨0, fun _ => natDegree_one.le⟩,
      fun _ => ⟨1, one_ne_zero, by simp [default]⟩⟩
  rw [deg_eq .const he]
  exact turn_eq_zero (by fun_prop) fun _ _ => by simp

/-- The degree does not change in a continuous family of closed squares. -/
theorem deg_family {W : I → I → I → Proj}
    (hW : projSpace.Pl fun z : I × I × I => W z.1 z.2.1 z.2.2)
    (hs : ∀ u r s, r = 0 ∨ r = 1 ∨ s = 0 ∨ s = 1 → W u r s = default) (u u' : I) :
    deg (W u) = deg (W u') := by
  obtain ⟨e, he⟩ := hW
  have c := he.cont 0
  have hu : ∀ u, Closed (W u) := fun u =>
    ⟨projSpace.comp ⟨e, he⟩ (g := fun z : I × I => (u, z)) (by fun_prop), hs u⟩
  have k : ∀ u, deg (W u) = turn fun r s => (e (u, r, s)).coeff 0 := fun u =>
    deg_eq (hu u) (he.comp (g := fun z : I × I => (u, z)) (by fun_prop))
  rw [k, k]
  refine turn_family (κ := fun u r s => (e (u, r, s)).coeff 0)
    (c.comp (g := fun z => (e z).coeff 0) (f := fun y : I × I => (y.1, y.2, 0)) (by fun_prop))
    (c.comp (f := fun y : I × I => (y.1, y.2, 1)) (by fun_prop))
    (c.comp (f := fun y : I × I => (y.1, 0, y.2)) (by fun_prop))
    (c.comp (f := fun y : I × I => (y.1, 1, y.2)) (by fun_prop)) (fun u r s h => ?_) u u'
  exact (Lifts.sides (hu u) (he.comp (g := fun z : I × I => (u, z)) (by fun_prop))).ne r s h

theorem Closed.symm₁ {f : I → I → Proj} (h : Closed f) : Closed fun r s => f (σ r) s :=
  ⟨projSpace.comp h.pl (g := fun z : I × I => (σ z.1, z.2)) (by fun_prop), fun r s k =>
    h.side _ _ (by rcases k with rfl | rfl | rfl | rfl <;> simp)⟩

theorem Closed.symm₂ {f : I → I → Proj} (h : Closed f) : Closed fun r s => f r (σ s) :=
  ⟨projSpace.comp h.pl (g := fun z : I × I => (z.1, σ z.2)) (by fun_prop), fun r s k =>
    h.side _ _ (by rcases k with rfl | rfl | rfl | rfl <;> simp)⟩

theorem deg_symm₁ {f : I → I → Proj} (h : Closed f) : deg (fun r s => f (σ r) s) = - deg f := by
  obtain ⟨e, he⟩ := h.pl
  rw [deg_eq h he, deg_eq h.symm₁ (he.comp (g := fun z : I × I => (σ z.1, z.2)) (by fun_prop))]
  exact turn_symm₁ (he.sides h)

theorem deg_symm₂ {f : I → I → Proj} (h : Closed f) : deg (fun r s => f r (σ s)) = - deg f := by
  obtain ⟨e, he⟩ := h.pl
  rw [deg_eq h he, deg_eq h.symm₂ (he.comp (g := fun z : I × I => (z.1, σ z.2)) (by fun_prop))]
  exact turn_symm₂ (he.sides h)

/-- The point between `r` and `s` at the time `u`. -/
noncomputable def between (u r s : I) : I :=
  ⟨(1 - (u : ℝ)) * r + u * s, by
    have := u.2.1; have := u.2.2; have := r.2.1; have := s.2.1
    have : 0 ≤ 1 - (u : ℝ) := by linarith
    positivity, by
    have := u.2.1; have := u.2.2; have := r.2.2; have := s.2.2
    nlinarith⟩

theorem continuous_between : Continuous fun z : I × I × I => between z.1 z.2.1 z.2.2 :=
  Continuous.subtype_mk (by fun_prop) _

@[simp] theorem between_zero (r s : I) : between 0 r s = r := Subtype.ext (by simp [between])
@[simp] theorem between_one (r s : I) : between 1 r s = s := Subtype.ext (by simp [between])
@[simp] theorem between_self (u r : I) : between u r r = r := Subtype.ext (by
  simp only [between]; ring)

/-- A change of parameters that sends each side of the square to itself. -/
structure Param (ψ χ : I → I → I) : Prop where
  /-- The first parameter is continuous. -/
  c₁ : Continuous fun z : I × I => ψ z.1 z.2
  /-- The second parameter is continuous. -/
  c₂ : Continuous fun z : I × I => χ z.1 z.2
  /-- The side `r = 0`. -/
  z₁ : ∀ s, ψ 0 s = 0
  /-- The side `r = 1`. -/
  o₁ : ∀ s, ψ 1 s = 1
  /-- The side `s = 0`. -/
  z₂ : ∀ r, χ r 0 = 0
  /-- The side `s = 1`. -/
  o₂ : ∀ r, χ r 1 = 1

theorem Closed.param {f : I → I → Proj} (h : Closed f) {ψ χ : I → I → I} (k : Param ψ χ) :
    Closed fun r s => f (ψ r s) (χ r s) := by
  refine ⟨projSpace.comp h.pl (g := fun z : I × I => (ψ z.1 z.2, χ z.1 z.2)) (k.c₁.prodMk k.c₂),
    fun r s hs => h.side _ _ ?_⟩
  rcases hs with rfl | rfl | rfl | rfl
  · simp [k.z₁]
  · simp [k.o₁]
  · simp [k.z₂]
  · simp [k.o₂]

/-- Such a change does not change the degree. -/
theorem deg_param {f : I → I → Proj} (h : Closed f) {ψ χ : I → I → I} (k : Param ψ χ) :
    deg (fun r s => f (ψ r s) (χ r s)) = deg f := by
  have c₁ := k.c₁
  have c₂ := k.c₂
  have cb := continuous_between
  have := deg_family (W := fun u r s => f (between u r (ψ r s)) (between u s (χ r s)))
    (projSpace.comp h.pl (g := fun z : I × I × I =>
      (between z.1 z.2.1 (ψ z.2.1 z.2.2), between z.1 z.2.2 (χ z.2.1 z.2.2)))
      ((cb.comp (f := fun z : I × I × I => (z.1, z.2.1, ψ z.2.1 z.2.2)) (by fun_prop)).prodMk
        (cb.comp (f := fun z : I × I × I => (z.1, z.2.2, χ z.2.1 z.2.2)) (by fun_prop))))
    (fun u r s hs => h.side _ _ (by
      rcases hs with rfl | rfl | rfl | rfl
      · simp [k.z₁]
      · simp [k.o₁]
      · simp [k.z₂]
      · simp [k.o₂])) 1 0
  simpa using this

/-- The product of two points of the projective space. -/
noncomputable def Proj.mul (x y : Proj) : Proj := ⟨x.1 * y.1, x.2.mul y.2⟩

@[simp] theorem Proj.mul_default (x : Proj) : x.mul default = x := Subtype.ext (mul_one _)
@[simp] theorem Proj.default_mul (x : Proj) : Proj.mul default x = x := Subtype.ext (one_mul _)

theorem Lifts.mul {P : Type} [TopologicalSpace P] {f g : P → Proj} {e e' : P → ℂ[X]}
    (h : Lifts f e) (h' : Lifts g e') : Lifts (fun p => (f p).mul (g p)) fun p => e p * e' p := by
  refine ⟨fun i => ?_, ?_, fun p => ?_⟩
  · simp only [coeff_mul]
    exact continuous_finsetSum _ fun x _ => (h.cont _).mul (h'.cont _)
  · obtain ⟨n, hn⟩ := h.bound
    obtain ⟨n', hn'⟩ := h'.bound
    exact ⟨n + n', fun p => natDegree_mul_le.trans (Nat.add_le_add (hn p) (hn' p))⟩
  · obtain ⟨k, hk, he⟩ := h.eq p
    obtain ⟨k', hk', he'⟩ := h'.eq p
    refine ⟨k * k', mul_ne_zero hk hk', ?_⟩
    change _ = _ * ((f p).1 * (g p).1)
    rw [he, he', C_mul]; ring

theorem Closed.mul {f g : I → I → Proj} (h : Closed f) (h' : Closed g) :
    Closed fun r s => (f r s).mul (g r s) := by
  obtain ⟨e, he⟩ := h.pl
  obtain ⟨e', he'⟩ := h'.pl
  exact ⟨⟨_, he.mul he'⟩, fun r s k => by rw [h.side r s k, h'.side r s k, Proj.mul_default]⟩

theorem deg_mul {f g : I → I → Proj} (h : Closed f) (h' : Closed g) :
    deg (fun r s => (f r s).mul (g r s)) = deg f + deg g := by
  obtain ⟨e, he⟩ := h.pl
  obtain ⟨e', he'⟩ := h'.pl
  rw [deg_eq (h.mul h') (he.mul he'), deg_eq h he, deg_eq h' he', ← turn_mul (he.sides h)
    (he'.sides h')]
  simp only [mul_coeff_zero]

/-- The square `turnAt` is closed. -/
theorem lifts_turnAt : Lifts (fun z : I × I => turnAt z.1 z.2 default) fun z => cap z.1 z.2 := by
  have := (show Lifts (fun _ : I × I => (default : Proj)) fun _ => 1 from
    ⟨fun _ => continuous_const, ⟨0, fun _ => natDegree_one.le⟩,
      fun _ => ⟨1, one_ne_zero, by simp [default]⟩⟩).turnAt
        (r := fun z => z.1) (s := fun z => z.2) (by fun_prop) (by fun_prop)
  simpa only [one_mul] using this

theorem closed_turnAt : Closed fun r s => turnAt r s default :=
  ⟨⟨_, lifts_turnAt⟩, fun r s h => turnAt_side r s _ h⟩

/-- The square `turnAt` covers the line once. -/
theorem deg_turnAt : deg (fun r s => turnAt r s default) = 2 * Real.pi * Complex.I := by
  rw [deg_eq closed_turnAt lifts_turnAt, ← turn_loopFn]
  congr 1
  funext r s
  simp [cap]

end ComputationalPaths.DependentPath.Plot
