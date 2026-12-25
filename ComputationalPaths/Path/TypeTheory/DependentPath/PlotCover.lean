/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotProjective
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotSteps

/-!
# A space with given loops and projective lines

A group `H` acts on a set `K` of places.  A point of `Plot.Cover H K` is a function from the
interval into `H`, together with a point of a projective line at each place.  A family of orbits is
continuous if it lifts to a continuous family in `Plot.Cover H K`.

* `Plot.Line`: the points of a projective line, as polynomials of degree at most one.
* `Plot.orbitSpace H K`: the space of orbits.  Its loops are the elements of `H`, and a square with
  a constant boundary covers the line at each place for some number of times (`PlotCount.lean`).
* `Plot.Cover.Pl.isLocallyConstant`: two lifts differ by a locally constant element of `H`.
-/

namespace ComputationalPaths.DependentPath.Plot

open unitInterval Polynomial Topology

universe w

/-- Points of a projective line. -/
abbrev Line : Type := {f : ℂ[X] // f.Monic ∧ f.natDegree ≤ 1}

/-- A point of the line as a point of the projective space. -/
def Line.proj (x : Line) : Proj := ⟨x.1, x.2.1⟩

theorem Line.proj_injective : Function.Injective Line.proj := fun _ _ h =>
  Subtype.ext (congrArg (fun x : Proj => x.1) h)

noncomputable instance : Inhabited Line := ⟨⟨1, monic_one, by simp⟩⟩

/-- A continuous family of points of the line. -/
def LinePl {P : Type} [TopologicalSpace P] (f : P → Line) : Prop :=
  projSpace.Pl fun p => (f p).proj

section

variable {P : Type} [TopologicalSpace P]

/-- The index of a coordinate may be locally constant. -/
theorem linePl_index {K : Type w} {b : P → K → Line} (h : ∀ k, LinePl fun p => b p k) {j : P → K}
    (hj : IsLocallyConstant j) : LinePl fun p => b p (j p) := by
  choose e he using h
  refine ⟨fun p => e (j p) p, fun i => continuous_iff_continuousAt.2 fun p₀ => ?_, ⟨1, fun p => ?_⟩,
    fun p => (he _).eq p⟩
  · refine ((he (j p₀)).cont i).continuousAt.congr ?_
    filter_upwards [hj.eventually_eq p₀] with p hp
    rw [hp]
  · obtain ⟨k, _, h⟩ := (he (j p)).eq p
    rw [h]
    exact (natDegree_C_mul_le _ _).trans (b p (j p)).2.2

end

variable (H : Type w) [Group H] (K : Type w) [MulAction H K]

/-- Points of the covering space: a function into `H`, and a point of the line at each place. -/
@[ext] structure Cover where
  /-- The function into `H`. -/
  fst : Steps H
  /-- The point at each place. -/
  snd : K → Line

variable {H K}

namespace Cover

instance : MulAction H (Cover H K) where
  smul g x := ⟨g • x.fst, fun k => x.snd (g⁻¹ • k)⟩
  one_smul x := Cover.ext (one_smul _ _) (funext fun k => congrArg x.snd (by simp))
  mul_smul g h x := Cover.ext (mul_smul _ _ _)
    (funext fun k => congrArg x.snd (by rw [mul_inv_rev, mul_smul]))

theorem smul_fst (g : H) (x : Cover H K) : (g • x).fst = g • x.fst := rfl
theorem smul_snd (g : H) (x : Cover H K) (k : K) : (g • x).snd k = x.snd (g⁻¹ • k) := rfl

/-- The point with constant coordinates over a function into `H`. -/
noncomputable def flat (a : Steps H) : Cover H K := ⟨a, fun _ => default⟩

theorem smul_flat (g : H) (a : Steps H) : g • (flat a : Cover H K) = flat (g • a) := rfl

/-- A continuous family of points of the covering space. -/
structure Pl {P : Type} [TopologicalSpace P] (x : P → Cover H K) : Prop where
  /-- The functions into `H` are continuous. -/
  fst : Continuous fun p => (x p).fst
  /-- The points at each place are continuous. -/
  snd : ∀ k, LinePl fun p => (x p).snd k

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]

omit [Group H] [MulAction H K] in
theorem Pl.comp {x : P → Cover H K} (h : Pl x) {g : Q → P} (hg : Continuous g) :
    Pl fun q => x (g q) := ⟨h.fst.comp hg, fun k =>
    projSpace.comp (f := fun p => ((x p).snd k).proj) (h.snd k) hg⟩

theorem Pl.smul {x : P → Cover H K} (h : Pl x) {g : P → H} (hg : IsLocallyConstant g) :
    Pl fun p => g p • x p :=
  ⟨Steps.continuous_smul' hg h.fst, fun k =>
    linePl_index h.snd (hg.comp fun g => g⁻¹ • k)⟩

omit [Group H] [MulAction H K] in
theorem Pl.flat {a : P → Steps H} (h : Continuous a) : Pl fun p => (Cover.flat (a p) : Cover H K) :=
  ⟨h, fun _ => projSpace.const (default : Line).proj⟩

omit [Group H] [MulAction H K] in
/-- Families over two sides of the graph of `φ` can be put together. -/
theorem Pl.ite {φ : P → I} (hφ : Continuous φ) {x y : P × I → Cover H K}
    (hx : Pl fun z : P × I => x (z.1, min z.2 (φ z.1)))
    (hy : Pl fun z : P × I => y (z.1, max z.2 (φ z.1))) (h : ∀ p, x (p, φ p) = y (p, φ p)) :
    Pl fun z : P × I => if z.2 ≤ φ z.1 then x z else y z := by
  have e₁ : ∀ z : P × I,
      (fun z : P × I => if z.2 ≤ φ z.1 then x z else y z) (z.1, min z.2 (φ z.1)) =
      x (z.1, min z.2 (φ z.1)) := fun z => if_pos (min_le_right _ _)
  have e₂ : ∀ z : P × I,
      (fun z : P × I => if z.2 ≤ φ z.1 then x z else y z) (z.1, max z.2 (φ z.1)) =
      y (z.1, max z.2 (φ z.1)) := fun z => by
    change (if max z.2 (φ z.1) ≤ φ z.1 then x (z.1, max z.2 (φ z.1)) else _) = _
    by_cases k : z.2 ≤ φ z.1
    · rw [max_eq_right k, if_pos le_rfl, h]
    · rw [max_eq_left (not_le.1 k).le, if_neg k]
  refine ⟨?_, fun k => ?_⟩
  · have := Continuous.if_le hx.fst hy.fst (f := fun z : P × I => z.2) (g := fun z => φ z.1)
      (by fun_prop) (by fun_prop) fun z hz => by
        simp only [hz, min_self, max_self, h]
    refine this.congr fun z => ?_
    split_ifs with k
    · rw [min_eq_left k]
    · rw [max_eq_left (not_le.1 k).le]
  · refine projSpace.glue hφ ?_ ?_
    · exact Eq.mp (congrArg _ (funext fun z => congrArg (fun x => (x.snd k).proj) (e₁ z).symm))
        (hx.snd k)
    · exact Eq.mp (congrArg _ (funext fun z => congrArg (fun x => (x.snd k).proj) (e₂ z).symm))
        (hy.snd k)

/-- Two continuous families over the same points differ by a locally constant element. -/
theorem Pl.isLocallyConstant {x y : P → Cover H K} (hx : Pl x) (hy : Pl y) {g : P → H}
    (h : ∀ p, y p = g p • x p) : IsLocallyConstant g :=
  Steps.isLocallyConstant hx.fst hy.fst fun p => congrArg Cover.fst (h p)

end Cover

variable (H K) in
/-- The points of the covering space up to the action of `H`. -/
abbrev Orbit : Type w := MulAction.orbitRel.Quotient H (Cover H K)

/-- The point below. -/
abbrev orb (x : Cover H K) : Orbit H K := Quotient.mk _ x

theorem orb_eq_iff {x y : Cover H K} : orb x = orb y ↔ ∃ g : H, y = g • x := by
  refine Quotient.eq.trans ?_
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, h⟩ => ⟨g⁻¹, by rw [← h, inv_smul_smul]⟩,
    fun ⟨g, h⟩ => ⟨g⁻¹, by rw [h, inv_smul_smul]⟩⟩

theorem orb_smul (g : H) (x : Cover H K) : orb (g • x) = orb x := orb_eq_iff.2 ⟨g⁻¹, by simp⟩

theorem exists_orb (z : Orbit H K) : ∃ x, orb x = z := Quotient.exists_rep z

variable (H K) in
/-- The space of orbits.  A family is continuous if it lifts to the covering space. -/
def orbitSpace : PlotSpace (Orbit H K) where
  Pl f := ∃ x : _ → Cover H K, Cover.Pl x ∧ ∀ p, f p = orb (x p)
  comp := fun ⟨x, hx, h⟩ hg => ⟨_, hx.comp hg, fun _ => h _⟩
  const z := by
    obtain ⟨x, hx⟩ := exists_orb z
    exact ⟨fun _ => x, ⟨continuous_const, fun k => projSpace.const _⟩, fun _ => hx.symm⟩
  glue := by
    intro P _ φ f hφ ⟨x, hx, ex⟩ ⟨y, hy, ey⟩
    have hs : Continuous fun p => (p, φ p) := by fun_prop
    have k : ∀ p, ∃ g : H, y (p, φ p) = g • x (p, φ p) := fun p => orb_eq_iff.1 (by
      rw [← ex, ← ey]; simp only [min_self, max_self])
    choose g hg using k
    have lg : IsLocallyConstant g := (hx.comp hs).isLocallyConstant (hy.comp hs) hg
    have hx' := hx.smul (g := fun z => g z.1) (lg.comp_continuous continuous_fst)
    refine ⟨fun z => if z.2 ≤ φ z.1 then g z.1 • x z else y z, Cover.Pl.ite hφ ?_ ?_ fun p => ?_,
      fun z => ?_⟩
    · exact hx'.comp (g := fun z : P × I => (z.1, min z.2 (φ z.1))) (by fun_prop)
    · exact hy.comp (g := fun z : P × I => (z.1, max z.2 (φ z.1))) (by fun_prop)
    · exact (hg p).symm
    · change _ = orb (if z.2 ≤ φ z.1 then _ else _)
      split_ifs with h
      · rw [orb_smul, ← ex]; simp only [min_eq_left h]
      · rw [← ey]; simp only [max_eq_left (not_le.1 h).le]

end ComputationalPaths.DependentPath.Plot
