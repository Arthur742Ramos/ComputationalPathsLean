/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotCover
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotDegree
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotSquares

/-!
# A model with spaces: counting cells

`Plot.Count g a b n` says that the square `g` in `Plot.orbitSpace H K` covers the line at the place
`k` for `n k` times (times `2πi`).  Here `a` and `b` are the lifts of two of its sides, and the
other two sides are constant.

* `Plot.Cover.Pl.unique`: lifts are determined by one point, because `H` acts freely.
* `Plot.Count.unique`, `Plot.Count.family`: so a square has one count, and it does not change in a
  continuous family.
* `Plot.Count.trans`, `Plot.Count.symm`, `Plot.Count.right`, `Plot.Count.left`, `Plot.Count.inv`:
  the counts of composites.  They follow the same rules as the uses of cells in a derivation
  (`TwoComplex.uses`): a square after a path is seen from the end of that path.
* `Plot.count_cellAt`: the square of a cell covers the line once, at the place of the cell.
-/

namespace ComputationalPaths.DependentPath.Plot

open unitInterval Topology Polynomial

universe w

variable {H : Type w} [Group H] {K : Type w} [MulAction H K]

/-! ## Lifts are unique -/

/-- The action on points is free. -/
theorem Cover.smul_ne {g : H} {x : Cover H K} (h : g • x = x) : g = 1 := by
  have := congrArg (fun y : Cover H K => y.fst.val 0) h
  exact mul_eq_right.1 this

/-- **Two lifts of the same family that agree at one point are equal.** -/
theorem Cover.Pl.unique {P : Type} [TopologicalSpace P] [PreconnectedSpace P] {x y : P → Cover H K}
    (hx : Cover.Pl x) (hy : Cover.Pl y) (h : ∀ p, orb (x p) = orb (y p)) (p₀ : P)
    (h₀ : x p₀ = y p₀) (p : P) : x p = y p := by
  choose g hg using fun p => orb_eq_iff.1 (h p)
  have l := hx.isLocallyConstant hy hg
  have e : g p₀ = 1 := Cover.smul_ne (x := x p₀) ((hg p₀).symm.trans h₀.symm)
  rw [hg p, l.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ p) (Set.mem_univ p₀), e,
    one_smul]

/-! ## Counts -/

/-- **The square `g` covers the line at the place `k` for `n k` times** (times `2πi`).  The sides
`r = 0` and `r = 1` of the square lift to `a` and `b`, and the other two sides are constant. -/
def Count (g : I → I → Orbit H K) (a b : I → Steps H) (n : K → ℂ) : Prop :=
  ∃ x : I × I → Cover H K, Cover.Pl x ∧ (∀ r s, g r s = orb (x (r, s))) ∧
    (∀ s, x (0, s) = Cover.flat (a s)) ∧ (∀ s, x (1, s) = Cover.flat (b s)) ∧
    (∀ r, x (r, 0) = Cover.flat (a 0)) ∧ (∀ r, x (r, 1) = Cover.flat (a 1)) ∧
    ∀ k, deg (fun r s => ((x (r, s)).snd k).proj) = n k

/-- What the sides of a square have to satisfy. -/
structure Ends (a b : I → Steps H) (e : H) : Prop where
  /-- The first side is continuous. -/
  ca : Continuous a
  /-- The second side is continuous. -/
  cb : Continuous b
  /-- The first side starts at the unit. -/
  a₀ : a 0 = Steps.const 1
  /-- The second side starts at the unit. -/
  b₀ : b 0 = Steps.const 1
  /-- The first side ends at `e`. -/
  a₁ : a 1 = Steps.const e
  /-- The second side ends at `e`. -/
  b₁ : b 1 = Steps.const e

theorem Ends.symm {a b : I → Steps H} {e : H} (h : Ends a b e) : Ends b a e :=
  ⟨h.cb, h.ca, h.b₀, h.a₀, h.b₁, h.a₁⟩

/-- **A continuous family of squares has one count.** -/
theorem Count.family {a b : I → Steps H} {e : H} (h : Ends a b e) {W : I → I → I → Orbit H K}
    (hW : (orbitSpace H K).Pl fun z : I × I × I => W z.1 z.2.1 z.2.2)
    (h₀ : ∀ u s, W u 0 s = orb (.flat (a s))) (h₁ : ∀ u s, W u 1 s = orb (.flat (b s)))
    (h₂ : ∀ u r, W u r 0 = orb (.flat (a 0))) (h₃ : ∀ u r, W u r 1 = orb (.flat (a 1))) :
    ∃ n, ∀ u, Count (W u) a b n := by
  obtain ⟨x', hx', ex'⟩ := hW
  obtain ⟨g, hg⟩ : ∃ g : H, Cover.flat (a 0) = g • x' (0, 0, 0) :=
    orb_eq_iff.1 ((ex' _).symm.trans (h₀ _ _))
  obtain ⟨x, hx, ex, x₀⟩ : ∃ x : I × I × I → Cover H K, Cover.Pl x ∧
      (∀ z, W z.1 z.2.1 z.2.2 = orb (x z)) ∧ x (0, 0, 0) = .flat (a 0) :=
    ⟨fun z => g • x' z, hx'.smul (g := fun _ => g) (IsLocallyConstant.const _),
      fun z => (ex' z).trans (orb_smul _ _).symm, hg.symm⟩
  have k₀ : ∀ y : I × I, x (y.1, 0, y.2) = .flat (a y.2) :=
    (hx.comp (g := fun y : I × I => (y.1, 0, y.2)) (by fun_prop)).unique
      (.flat (h.ca.comp continuous_snd)) (fun y => (ex _).symm.trans (h₀ _ _)) (0, 0) x₀
  have k₂ : ∀ y : I × I, x (y.1, y.2, 0) = .flat (a 0) :=
    (hx.comp (g := fun y : I × I => (y.1, y.2, 0)) (by fun_prop)).unique
      (.flat continuous_const) (fun y => (ex _).symm.trans (h₂ _ _)) (0, 0) x₀
  have k₃ : ∀ y : I × I, x (y.1, y.2, 1) = .flat (a 1) :=
    (hx.comp (g := fun y : I × I => (y.1, y.2, 1)) (by fun_prop)).unique
      (.flat continuous_const) (fun y => (ex _).symm.trans (h₃ _ _)) (0, 0) (k₀ (0, 1))
  have k₁ : ∀ y : I × I, x (y.1, 1, y.2) = .flat (b y.2) :=
    (hx.comp (g := fun y : I × I => (y.1, 1, y.2)) (by fun_prop)).unique
      (.flat (h.cb.comp continuous_snd)) (fun y => (ex _).symm.trans (h₁ _ _)) (0, 0)
      ((k₂ (0, 1)).trans (by rw [h.a₀, h.b₀]))
  refine ⟨fun k => deg fun r s => ((x (0, r, s)).snd k).proj, fun u =>
    ⟨fun z => x (u, z), hx.comp (g := fun z : I × I => (u, z)) (by fun_prop),
      fun r s => ex (u, r, s),
      fun s => k₀ (u, s), fun s => k₁ (u, s), fun r => k₂ (u, r), fun r => k₃ (u, r),
      fun k => ?_⟩⟩
  refine deg_family (W := fun u r s => ((x (u, r, s)).snd k).proj) (hx.snd k) (fun u r s hs => ?_)
    u 0
  rcases hs with rfl | rfl | rfl | rfl
  · rw [k₀ (u, s)]; rfl
  · rw [k₁ (u, s)]; rfl
  · rw [k₂ (u, r)]; rfl
  · rw [k₃ (u, r)]; rfl

section

variable {g g' : I → I → Orbit H K} {a b c : I → Steps H} {n n' : K → ℂ} {e : H}

/-- The count is determined by the square. -/
theorem Count.unique (h : Count g a b n) (h' : Count g a b n') : n = n' := by
  obtain ⟨x, hx, ex, x₀, -, -, -, d⟩ := h
  obtain ⟨y, hy, ey, y₀, -, -, -, d'⟩ := h'
  have : x = y := funext (hx.unique hy (fun p => (ex _ _).symm.trans (ey _ _)) (0, 0)
    ((x₀ 0).trans (y₀ 0).symm))
  subst this
  exact funext fun k => (d k).symm.trans (d' k)

omit [Group H] [MulAction H K] in
/-- The parts of a count at one place form a closed square. -/
theorem closed_snd {x : I × I → Cover H K} (hx : Cover.Pl x) (h₀ : ∀ s, x (0, s) = .flat (a s))
    (h₁ : ∀ s, x (1, s) = .flat (b s)) (h₂ : ∀ r, x (r, 0) = .flat (a 0))
    (h₃ : ∀ r, x (r, 1) = .flat (a 1)) (k : K) :
    Closed fun r s => ((x (r, s)).snd k).proj := by
  refine ⟨hx.snd k, fun r s h => ?_⟩
  rcases h with rfl | rfl | rfl | rfl
  · rw [h₀]; rfl
  · rw [h₁]; rfl
  · rw [h₂]; rfl
  · rw [h₃]; rfl

/-- Other parameters. -/
theorem Count.param (h : Count g a b n) {ψ χ : I → I → I} (k : Param ψ χ)
    (k₀ : ∀ s, χ 0 s = s) (k₁ : ∀ s, χ 1 s = s) :
    Count (fun r s => g (ψ r s) (χ r s)) a b n := by
  obtain ⟨x, hx, ex, x₀, x₁, x₂, x₃, d⟩ := h
  refine ⟨fun z => x (ψ z.1 z.2, χ z.1 z.2), hx.comp (k.c₁.prodMk k.c₂), fun r s => ex _ _,
    fun s => ?_, fun s => ?_, fun r => ?_, fun r => ?_, fun p => ?_⟩
  · simp only [k.z₁, k₀, x₀]
  · simp only [k.o₁, k₁, x₁]
  · simp only [k.z₂, x₂]
  · simp only [k.o₂, x₃]
  · rw [← d p]
    exact deg_param (closed_snd hx x₀ x₁ x₂ x₃ p) k

/-! ### Operations -/

theorem Param.fst {ψ : I → I} (h : Continuous ψ) (h₀ : ψ 0 = 0) (h₁ : ψ 1 = 1) :
    Param (fun r _ => ψ r) fun _ s => s :=
  ⟨h.comp continuous_fst, continuous_snd, fun _ => h₀, fun _ => h₁, fun _ => rfl, fun _ => rfl⟩

theorem Param.snd {χ : I → I} (h : Continuous χ) (h₀ : χ 0 = 0) (h₁ : χ 1 = 1) :
    Param (fun r _ => r) fun _ s => χ s :=
  ⟨continuous_fst, h.comp continuous_snd, fun _ => rfl, fun _ => rfl, fun _ => h₀, fun _ => h₁⟩

/-- Follow `a` and then `c`.  The first ends at `e`, so the second is moved by `e`. -/
noncomputable def conc (a : I → Steps H) (e : H) (c : I → Steps H) (s : I) : Steps H :=
  if s ≤ cut then a (early s) else e • c (late s)

/-- Follow `a` backwards.  It ends at `e`, so it is moved by the inverse of `e`. -/
noncomputable def back (a : I → Steps H) (e : H) (s : I) : Steps H := e⁻¹ • a (rev s)

/-- One square after another. -/
theorem Count.trans (E : Ends a b e) (h : Count g a b n) (h' : Count g' b c n') :
    Count (fun r s => if r ≤ cut then g (early r) s else g' (late r) s) a c
      fun k => n k + n' k := by
  obtain ⟨x, hx, ex, x₀, x₁, x₂, x₃, d⟩ := h
  obtain ⟨y, hy, ey, y₀, y₁, y₂, y₃, d'⟩ := h'
  have ce := continuous_early
  have cl := continuous_late
  have hp := (Cover.Pl.ite (φ := fun _ : I => cut) continuous_const
    (x := fun z => x (early z.2, z.1)) (y := fun z => y (late z.2, z.1))
    (hx.comp (g := fun z : I × I => (early (min z.2 cut), z.1)) (by fun_prop))
    (hy.comp (g := fun z : I × I => (late (max z.2 cut), z.1)) (by fun_prop))
    fun p => by simp only [early_cut, late_cut, x₁, y₀]).comp (g := fun z : I × I => (z.2, z.1))
      (by fun_prop)
  refine ⟨_, hp, fun r s => ?_, fun s => ?_, fun s => ?_, fun r => ?_, fun r => ?_, fun k => ?_⟩
  · change (if r ≤ cut then _ else _) = orb (if r ≤ cut then _ else _)
    split_ifs
    · exact ex _ _
    · exact ey _ _
  · refine (if_pos zero_le_cut).trans ?_
    simp only [early_zero, x₀]
  · refine (if_neg not_one_le_cut).trans ?_
    simp only [late_one, y₁]
  · change (if r ≤ cut then _ else _) = _
    simp only [x₂, y₂, E.a₀, E.b₀, ite_self]
  · change (if r ≤ cut then _ else _) = _
    simp only [x₃, y₃, E.a₁, E.b₁, ite_self]
  · have C := closed_snd hx x₀ x₁ x₂ x₃ k
    have C' := closed_snd hy y₀ y₁ y₂ y₃ k
    have P := Param.fst ce early_zero early_one
    have P' := Param.fst cl late_zero late_one
    change _ = n k + n' k
    rw [← d k, ← d' k, ← deg_param C P, ← deg_param C' P', ← deg_mul (C.param P) (C'.param P')]
    congr 1
    funext r s
    change (Cover.snd (if r ≤ cut then x (early r, s) else y (late r, s)) k).proj = _
    split_ifs with h
    · rw [late_eq h, y₀]; exact (Proj.mul_default _).symm
    · rw [early_eq h, x₁]; exact (Proj.default_mul _).symm

/-- A square backwards. -/
theorem Count.symm (E : Ends a b e) (h : Count g a b n) :
    Count (fun r s => g (rev r) s) b a fun k => - n k := by
  obtain ⟨x, hx, ex, x₀, x₁, x₂, x₃, d⟩ := h
  have ce := continuous_rev
  refine ⟨fun z => x (rev z.1, z.2), hx.comp (by fun_prop), fun r s => ex _ _, fun s => ?_,
    fun s => ?_, fun r => ?_, fun r => ?_, fun k => ?_⟩
  · simp only [rev_zero, x₁]
  · simp only [rev_one, x₀]
  · simp only [x₂, E.a₀, E.b₀]
  · simp only [x₃, E.a₁, E.b₁]
  · have C := closed_snd hx x₀ x₁ x₂ x₃ k
    change _ = - n k
    rw [← d k, ← deg_symm₁ C, ← deg_param C.symm₁ (Param.fst (ψ := fun r => cl (3 * r))
      (continuous_cl.comp (by fun_prop)) (cl_zero (by simp)) (cl_one (by norm_num)))]
    simp only [rev_eq]

/-- A square followed by a constant one. -/
theorem Count.right (E : Ends a b e) (h : Count g a b n) (hc : Continuous c)
    (c₀ : c 0 = Steps.const 1) :
    Count (fun r s => if s ≤ cut then g r (early s) else orb (.flat (c (late s)))) (conc a e c)
      (conc b e c) n := by
  obtain ⟨x, hx, ex, x₀, x₁, x₂, x₃, d⟩ := h
  have ce := continuous_early
  have cl := continuous_late
  have hf : Cover.Pl fun z : I × I => (Cover.flat (e • c (late z.2)) : Cover H K) :=
    .flat (Steps.continuous_smul' (g := fun _ : I × I => e) (IsLocallyConstant.const _)
      (by fun_prop))
  have hp := Cover.Pl.ite (φ := fun _ : I => cut) continuous_const
    (x := fun z => x (z.1, early z.2)) (y := fun z => Cover.flat (e • c (late z.2)))
    (hx.comp (g := fun z : I × I => (z.1, early (min z.2 cut))) (by fun_prop))
    (hf.comp (g := fun z : I × I => (z.1, max z.2 cut)) (by fun_prop))
    fun p => by simp only [early_cut, late_cut, x₃, c₀, Steps.smul_const, mul_one, E.a₁]
  refine ⟨_, hp, fun r s => ?_, fun s => ?_, fun s => ?_, fun r => ?_, fun r => ?_, fun k => ?_⟩
  · change (if s ≤ cut then _ else _) = orb (if s ≤ cut then _ else _)
    split_ifs
    · exact ex _ _
    · rw [← Cover.smul_flat, orb_smul]
  · change (if s ≤ cut then _ else _) = Cover.flat (if s ≤ cut then _ else _)
    split_ifs
    · exact x₀ _
    · rfl
  · change (if s ≤ cut then _ else _) = Cover.flat (if s ≤ cut then _ else _)
    split_ifs
    · exact x₁ _
    · rfl
  · refine (if_pos zero_le_cut).trans ?_
    simp only [early_zero, x₂, conc, if_pos zero_le_cut]
  · refine (if_neg not_one_le_cut).trans ?_
    simp only [conc, if_neg not_one_le_cut]
  · have C := closed_snd hx x₀ x₁ x₂ x₃ k
    rw [← d k, ← deg_param C (Param.snd ce early_zero early_one)]
    congr 1
    funext r s
    change (Cover.snd (if s ≤ cut then x (r, early s) else _) k).proj = _
    split_ifs with h
    · rfl
    · rw [early_eq h, x₃]; rfl

/-- A constant square followed by a square. -/
theorem Count.left (E : Ends a b e) (h : Count g a b n) {f : H} (hc : Continuous c)
    (c₁ : c 1 = Steps.const f) :
    Count (fun r s => if s ≤ cut then orb (.flat (c (early s))) else g r (late s)) (conc c f a)
      (conc c f b) fun k => n (f⁻¹ • k) := by
  obtain ⟨x, hx, ex, x₀, x₁, x₂, x₃, d⟩ := h
  have ce := continuous_early
  have cl := continuous_late
  have hf : Cover.Pl fun z : I × I => (Cover.flat (c (early z.2)) : Cover H K) :=
    .flat (by fun_prop)
  have hx' := hx.smul (g := fun _ => f) (IsLocallyConstant.const _)
  have hp := Cover.Pl.ite (φ := fun _ : I => cut) continuous_const
    (x := fun z => Cover.flat (c (early z.2))) (y := fun z => f • x (z.1, late z.2))
    (hf.comp (g := fun z : I × I => (z.1, min z.2 cut)) (by fun_prop))
    (hx'.comp (g := fun z : I × I => (z.1, late (max z.2 cut))) (by fun_prop))
    fun p => by simp only [early_cut, late_cut, x₂, c₁, Cover.smul_flat, Steps.smul_const, mul_one,
      E.a₀]
  refine ⟨_, hp, fun r s => ?_, fun s => ?_, fun s => ?_, fun r => ?_, fun r => ?_, fun k => ?_⟩
  · change (if s ≤ cut then _ else _) = orb (if s ≤ cut then _ else _)
    split_ifs
    · rfl
    · rw [orb_smul]; exact ex _ _
  · change (if s ≤ cut then _ else _) = Cover.flat (if s ≤ cut then _ else _)
    split_ifs
    · rfl
    · rw [x₀]; rfl
  · change (if s ≤ cut then _ else _) = Cover.flat (if s ≤ cut then _ else _)
    split_ifs
    · rfl
    · rw [x₁]; rfl
  · refine (if_pos zero_le_cut).trans ?_
    simp only [conc, if_pos zero_le_cut]
  · refine (if_neg not_one_le_cut).trans ?_
    simp only [conc, if_neg not_one_le_cut, late_one, x₃, Cover.smul_flat]
  · have C := closed_snd hx x₀ x₁ x₂ x₃ (f⁻¹ • k)
    change _ = n (f⁻¹ • k)
    rw [← d, ← deg_param C (Param.snd cl late_zero late_one)]
    congr 1
    funext r s
    change (Cover.snd (if s ≤ cut then _ else f • x (r, late s)) k).proj = _
    split_ifs with h
    · rw [late_eq h, x₂]; rfl
    · rfl

/-- A square of paths that are followed backwards. -/
theorem Count.inv (h : Count g a b n) :
    Count (fun r s => g r (rev s)) (back a e) (back b e) fun k => - n (e • k) := by
  obtain ⟨x, hx, ex, x₀, x₁, x₂, x₃, d⟩ := h
  have ce := continuous_rev
  refine ⟨fun z => e⁻¹ • x (z.1, rev z.2), (hx.smul (g := fun _ => e⁻¹)
    (IsLocallyConstant.const _)).comp (g := fun z : I × I => (z.1, rev z.2)) (by fun_prop),
    fun r s => (ex _ _).trans (orb_smul _ _).symm, fun s => ?_, fun s => ?_, fun r => ?_,
    fun r => ?_, fun k => ?_⟩
  · simp only [x₀]; rfl
  · simp only [x₁]; rfl
  · simp only [rev_zero, x₃, back]; rfl
  · simp only [rev_one, x₂, back]; rfl
  · have C := closed_snd hx x₀ x₁ x₂ x₃ (e • k)
    change _ = - n (e • k)
    rw [← d, ← deg_symm₂ C, ← deg_param C.symm₂ (Param.snd (χ := fun r => cl (3 * r))
      (continuous_cl.comp (by fun_prop)) (cl_zero (by simp)) (cl_one (by norm_num)))]
    simp only [← rev_eq, Cover.smul_snd, inv_inv]

theorem Ends.conc (E : Ends a b e) {f : H} {a' b' : I → Steps H} (E' : Ends a' b' f) :
    Ends (conc a e a') (conc b e b') (e * f) := by
  have ce := continuous_early
  have cl := continuous_late
  have key : ∀ {a a' : I → Steps H}, Continuous a → Continuous a' → a 1 = Steps.const e →
      a' 0 = Steps.const 1 → Continuous (Plot.conc a e a') := fun h h' h₁ h₀ =>
    Continuous.if_le (h.comp ce) (Steps.continuous_smul' (IsLocallyConstant.const _) (h'.comp cl))
      continuous_id continuous_const fun s hs => by
        rw [show s = cut from hs]
        simp only [early_cut, late_cut, h₁, h₀, Steps.smul_const, mul_one]
  refine ⟨key E.ca E'.ca E.a₁ E'.a₀, key E.cb E'.cb E.b₁ E'.b₀, ?_, ?_, ?_, ?_⟩
  · rw [Plot.conc, if_pos zero_le_cut, early_zero, E.a₀]
  · rw [Plot.conc, if_pos zero_le_cut, early_zero, E.b₀]
  · rw [Plot.conc, if_neg not_one_le_cut, late_one, E'.a₁, Steps.smul_const]
  · rw [Plot.conc, if_neg not_one_le_cut, late_one, E'.b₁, Steps.smul_const]

theorem Ends.back (E : Ends a b e) : Ends (back a e) (back b e) e⁻¹ := by
  have ce := continuous_rev
  refine ⟨Steps.continuous_smul' (IsLocallyConstant.const _) (E.ca.comp ce),
    Steps.continuous_smul' (IsLocallyConstant.const _) (E.cb.comp ce), ?_, ?_, ?_, ?_⟩
  · rw [Plot.back, rev_zero, E.a₁, Steps.smul_const, inv_mul_cancel]
  · rw [Plot.back, rev_zero, E.b₁, Steps.smul_const, inv_mul_cancel]
  · rw [Plot.back, rev_one, E.a₀, Steps.smul_const, mul_one]
  · rw [Plot.back, rev_one, E.b₀, Steps.smul_const, mul_one]

end

/-! ## The square of a cell -/

/-- A point of the line that depends on two parameters.  It covers the line once. -/
noncomputable def lineTurn (r s : I) : Line :=
  ⟨(turnAt r s default).1, (turnAt r s default).2, by
    change (1 * (cap r s * C (cap r s).leadingCoeff⁻¹)).natDegree ≤ 1
    rw [one_mul]
    refine (natDegree_mul_C_le _ _).trans ?_
    rw [cap, add_comm]
    exact natDegree_linear_le⟩

theorem lineTurn_side {r s : I} (h : r = 0 ∨ r = 1 ∨ s = 0 ∨ s = 1) : lineTurn r s = default :=
  Subtype.ext (congrArg (fun x : Proj => x.1) (turnAt_side r s default h))

open Classical in
/-- The square between two paths that covers the line once at each place in `t`. -/
noncomputable def cellAt (t : Set K) (a b : I → Steps H) (r s : I) : Cover H K :=
  ⟨Steps.mix r (a s) (b s), fun k => if k ∈ t then lineTurn r s else default⟩

variable {a b : I → Steps H} {e : H} {t : Set K}

omit [MulAction H K] in
theorem cellAt_pl (E : Ends a b e) : Cover.Pl fun z : I × I => cellAt t a b z.1 z.2 := by
  have ca := E.ca
  have cb := E.cb
  refine ⟨Steps.continuous_mix (by fun_prop) (by fun_prop) (by fun_prop), fun k => ?_⟩
  by_cases h : k ∈ t
  · simp only [cellAt, if_pos h]
    exact (closed_turnAt).pl
  · simp only [cellAt, if_neg h]
    exact projSpace.const (default : Line).proj

omit [Group H] [MulAction H K] in
theorem cellAt_side {r s : I} (h : r = 0 ∨ r = 1 ∨ s = 0 ∨ s = 1) :
    cellAt t a b r s = Cover.flat (Steps.mix r (a s) (b s)) :=
  Cover.ext rfl (funext fun _ => by simp only [cellAt, lineTurn_side h, ite_self]; rfl)

open Classical in
theorem count_cellAt (E : Ends a b e) : Count (fun r s => orb (cellAt t a b r s)) a b
    fun k => if k ∈ t then 2 * Real.pi * Complex.I else 0 := by
  refine ⟨_, cellAt_pl E, fun _ _ => rfl, fun s => ?_, fun s => ?_, fun r => ?_, fun r => ?_,
    fun k => ?_⟩
  · change cellAt t a b 0 s = _
    rw [cellAt_side (by simp), Steps.mix_zero]
  · change cellAt t a b 1 s = _
    rw [cellAt_side (by simp), Steps.mix_one]
  · change cellAt t a b r 0 = _
    rw [cellAt_side (by simp), E.a₀, E.b₀, Steps.mix_self]
  · change cellAt t a b r 1 = _
    rw [cellAt_side (by simp), E.a₁, E.b₁, Steps.mix_self]
  · by_cases h : k ∈ t
    · simp only [cellAt, if_pos h]
      exact deg_turnAt
    · simp only [cellAt, if_neg h]
      exact deg_const

end ComputationalPaths.DependentPath.Plot
