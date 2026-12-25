/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotRules

/-!
# A model with spaces: explicit values of paths and squares

`Plot.sTrans_eq`, `Plot.sSymm_eq` and `Plot.sMap_eq'` say what the path operations do, for any type:
they change the times, and carry the values along a constant path.  For paths in a space, and for
squares between loops, the rest is again a change of the times (`Plot.line_trans`,
`Plot.sheet_trans`, `Plot.sheet_map`).

* `Plot.line`, `Plot.sheet`: a path and a square in a space, as values.
* `Plot.sheet_of`: every value in the type of paths between two loops is a square.
* `Plot.cube_of`: a path between two such values is a continuous family of squares.
-/

namespace ComputationalPaths.DependentPath.Plot

open unitInterval

universe w

/-! ## Times -/

/-- The time at which the second of two paths starts. -/
noncomputable def cut : I := ⟨2 / 3, by norm_num, by norm_num⟩

/-- How far the first of two paths has come. -/
noncomputable def early (τ : I) : I := cl (3 * τ - 1)

/-- How far a path that is followed backwards still has to go. -/
noncomputable def rev (τ : I) : I := cl (1 - 3 * τ)

theorem le_cut {τ : I} : τ ≤ cut ↔ (τ : ℝ) ≤ 2 / 3 := Iff.rfl

theorem continuous_early : Continuous early := continuous_cl.comp (by fun_prop)

theorem continuous_rev : Continuous rev := continuous_cl.comp (by fun_prop)

@[simp] theorem early_zero : early 0 = 0 := cl_zero (by rw [Set.Icc.coe_zero]; norm_num)
@[simp] theorem early_one : early 1 = 1 := cl_one (by rw [Set.Icc.coe_one]; norm_num)
@[simp] theorem rev_zero : rev 0 = 1 := cl_one (by rw [Set.Icc.coe_zero]; norm_num)
@[simp] theorem rev_one : rev 1 = 0 := cl_zero (by rw [Set.Icc.coe_one]; norm_num)
@[simp] theorem early_cut : early cut = 1 := cl_one (by norm_num [cut])
@[simp] theorem late_cut : late cut = 0 := cl_zero (by norm_num [cut])

theorem early_eq {τ : I} (h : ¬ τ ≤ cut) : early τ = 1 :=
  cl_one (by rw [le_cut] at h; linarith)

theorem late_eq {τ : I} (h : τ ≤ cut) : late τ = 0 :=
  cl_zero (by rw [le_cut] at h; linarith)

theorem not_one_le_cut : ¬ (1 : I) ≤ cut := fun h => by
  rw [le_cut, Set.Icc.coe_one] at h; norm_num at h

theorem zero_le_cut : (0 : I) ≤ cut := cut.2.1

theorem rev_eq (τ : I) : rev τ = σ (cl (3 * τ)) := by
  rcases le_total (3 * (τ : ℝ)) 1 with h | h
  · have := τ.2.1
    have e : ((cl (3 * τ) : I) : ℝ) = 3 * τ :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by linarith, h⟩)
    exact cl_eq (by rw [unitInterval.coe_symm_eq, e])
  · rw [cl_one h, rev, cl_zero (by linarith), symm_one]

theorem mid_third (τ : I) : mid (1 / 3) τ = early τ := congrArg cl (by ring)

theorem mid_before {d : ℝ} (hd : d ≤ 1 / 3) {τ : I} (h : (τ : ℝ) ≤ d) : mid d τ = 0 :=
  cl_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem mid_after {d : ℝ} (hd : d ≤ 1 / 3) {τ : I} (h : 1 - d ≤ (τ : ℝ)) : mid d τ = 1 :=
  cl_one ((le_div_iff₀ (by linarith)).2 (by linarith))

/-! ## The values of the path operations -/

variable {X : Type w} [Inhabited X] {A : STy X} {a p q : STm X} {ρ : Env X}

/-- The value of `Tm.trans`. -/
theorem sTrans_eq (ha : (p ρ).at 0 = a ρ) : sTrans A a p q ρ = .path A.sh fun τ =>
    if τ ≤ cut then A.T (fun _ => ρ) (dip τ) 1 ((p ρ).at (early τ))
      else A.T (fun _ => ρ) (dip τ) 1 ((q ρ).at (late τ)) := by
  refine congrArg (V.path A.sh) (funext fun τ => ?_)
  unfold STy.idT
  rw [side_zero_one]
  split_ifs with h₁ h₂ h₂ h₂ h₂
  · rw [toward_dip h₁, show early τ = 0 from cl_zero (by linarith), ha]; rfl
  · rw [le_cut] at h₂; linarith
  · rw [dip_eq_zero (by linarith) h₂, mid_third]; rfl
  · rw [le_cut] at h₂; linarith
  · rw [le_cut] at h₂; linarith
  · have e : dip τ = late τ := congrArg cl (max_eq_right (by linarith))
    rw [toward_symm (by linarith), ← e]; rfl

/-- The value of `Tm.symm`. -/
theorem sSymm_eq (ha : (p ρ).at 0 = a ρ) : sSymm A a p ρ = .path A.sh fun τ =>
    A.T (fun _ => ρ) (dip τ) 1 ((p ρ).at (rev τ)) := by
  refine congrArg (V.path A.sh) (funext fun τ => ?_)
  unfold STy.idT
  rw [side_zero_one]
  split_ifs with h₁ h₂
  · have e : dip τ = rev τ := congrArg cl (max_eq_left (by linarith))
    rw [toward_dip h₁, ← e]; rfl
  · rw [dip_eq_zero (by linarith) (by linarith), show rev τ = 0 from cl_zero (by linarith), ha]; rfl
  · rw [toward_symm (by linarith), show rev τ = 0 from cl_zero (by linarith), ha]; rfl

/-! ## Paths and squares in a space -/

variable (𝕏 : PlotSpace X) {f f' : I → X} {g g' : I → I → X} {z : X} {u : STm X}

/-- A path in the space, as a value. -/
noncomputable def line (f : I → X) : V X := .path .dots fun s => .dot (f s)

/-- A square in the space, as a value. -/
noncomputable def sheet (g : I → I → X) : V X := .path (.path .dots) fun r => line (g r)

theorem line_at (f : I → X) (s : I) : (line f).at s = .dot (f s) := V.at_path rfl

theorem sheet_at (g : I → I → X) (r : I) : (sheet g).at r = line (g r) := V.at_path rfl

theorem line_dot (z : X) : line (fun _ => z) = (V.dot z).refl :=
  congrArg (Sigma.mk _) (funext fun _ => V.to_mk _ _)

/-- Loops at the point `z`. -/
noncomputable def loopS (z : X) : STy X := (STy.base 𝕏).id (fun _ => .dot z) fun _ => .dot z

/-- How a time of a loop changes when the loop is carried from the time `r`. -/
noncomputable def slow (r s : I) : I := mid (side r 1) s

theorem continuous_slow : Continuous fun z : I × I => slow z.1 z.2 :=
  continuous_mid (continuous_side continuous_fst continuous_const) continuous_snd fun _ =>
    side_le _ _

@[simp] theorem slow_zero (r : I) : slow r 0 = 0 :=
  mid_before (side_le _ _) (side_nonneg _ _)
@[simp] theorem slow_one (r : I) : slow r 1 = 1 := mid_after (side_le _ _) (by
  have := side_nonneg r 1; rw [Set.Icc.coe_one]; linarith)
@[simp] theorem one_slow (s : I) : slow 1 s = s := by rw [slow, side_self, mid_zero]

theorem loopS_T (h₀ : f 0 = z) (h₁ : f 1 = z) (γ : I → Env X) (r : I) :
    (loopS 𝕏 z).T γ r 1 (line f) = line fun s => f (slow r s) := by
  refine congrArg (V.path .dots) (funext fun s => ?_)
  unfold STy.idT
  split_ifs with k₁ k₂
  · change _ = V.dot (f (slow r s))
    rw [show slow r s = 0 from mid_before (side_le _ _) k₁, h₀]; rfl
  · exact line_at _ _
  · change _ = V.dot (f (slow r s))
    rw [show slow r s = 1 from mid_after (side_le _ _) (not_le.1 k₂).le, h₁]; rfl

theorem line_symm (hp : p ρ = line f) (ha : a ρ = .dot (f 0)) :
    sSymm (.base 𝕏) a p ρ = line fun s => f (rev s) := by
  rw [sSymm_eq (by rw [hp, ha, line_at]), hp]
  exact congrArg (V.path .dots) (funext fun s => line_at _ _)

theorem line_trans (hp : p ρ = line f) (hq : q ρ = line f') (ha : a ρ = .dot (f 0)) :
    sTrans (.base 𝕏) a p q ρ = line fun s => if s ≤ cut then f (early s) else f' (late s) := by
  rw [sTrans_eq (by rw [hp, ha, line_at]), hp, hq]
  refine congrArg (V.path .dots) (funext fun s => ?_)
  by_cases h : s ≤ cut
  · simp only [if_pos h]; exact line_at _ _
  · simp only [if_neg h]; exact line_at _ _

/-- A square all of whose paths are loops at `z`. -/
def Loops (z : X) (g : I → I → X) : Prop := ∀ r, g r 0 = z ∧ g r 1 = z

theorem sheet_symm (h : Loops z g) (hp : p ρ = sheet g) (ha : a ρ = line (g 0)) :
    sSymm (loopS 𝕏 z) a p ρ = sheet fun r s => g (rev r) (slow (dip r) s) := by
  rw [sSymm_eq (by rw [hp, ha, sheet_at]), hp]
  refine congrArg (V.path (.path .dots)) (funext fun s => ?_)
  rw [sheet_at]
  exact loopS_T 𝕏 (h _).1 (h _).2 _ _

theorem sheet_trans (h : Loops z g) (h' : Loops z g') (hp : p ρ = sheet g) (hq : q ρ = sheet g')
    (ha : a ρ = line (g 0)) : sTrans (loopS 𝕏 z) a p q ρ =
      sheet fun r s => if r ≤ cut then g (early r) (slow (dip r) s)
        else g' (late r) (slow (dip r) s) := by
  rw [sTrans_eq (by rw [hp, ha, sheet_at]), hp, hq]
  refine congrArg (V.path (.path .dots)) (funext fun s => ?_)
  rw [sheet_at, sheet_at]
  by_cases k : s ≤ cut
  · simp only [if_pos k]; exact loopS_T 𝕏 (h _).1 (h _).2 _ _
  · simp only [if_neg k]; exact loopS_T 𝕏 (h' _).1 (h' _).2 _ _

theorem sheet_map (h' : Loops z g') (hp : p ρ = sheet g) (ha : a ρ = line (g 0))
    (hu : ∀ r x, u (cons x (cons (line (g r)) ρ)) = line (g' r)) :
    sMap (loopS 𝕏 z) u a p ρ = sheet fun r s => g' (late r) (slow (dip r) s) := by
  rw [sMap_eq' (s := .path .dots) (by rw [hp]; rfl) (by rw [hp, ha, sheet_at])]
  refine congrArg (V.path (.path .dots)) (funext fun s => ?_)
  rw [hp, sheet_at, hu]
  exact loopS_T 𝕏 (h' _).1 (h' _).2 _ _

/-- The points of a square. -/
noncomputable def squareOf (w : V X) (r s : I) : X := ((w.at r).at s).pt

@[simp] theorem squareOf_sheet (g : I → I → X) : squareOf (sheet g) = g := by
  funext r s
  rw [squareOf, sheet_at, line_at, V.pt_dot]

theorem line_injective : Function.Injective (line : (I → X) → V X) := fun f f' h => by
  funext s
  have := congrArg (fun v : V X => (v.at s).pt) h
  simpa only [line_at, V.pt_dot] using this

/-- A value in the type of paths between two loops is a square. -/
theorem sheet_of {P Q : STm X} {w : V X} (h : ((loopS 𝕏 z).id P Q).Mem ρ w) :
    w = sheet (squareOf w) ∧ Loops z (squareOf w) ∧ P ρ = line (squareOf w 0) ∧
      Q ρ = line (squareOf w 1) := by
  have hd : ∀ r s, (w.at r).at s = .dot (squareOf w r s) := fun r s =>
    (V.dot_pt (h.2.1.2.1.1 (((), r), s))).symm
  have hl : ∀ r, w.at r = line (squareOf w r) := fun r =>
    V.path_ext (s := .dots) (h.2.1.1 ((), r)) rfl fun s => (hd r s).trans (line_at _ _).symm
  refine ⟨V.path_ext (s := .path .dots) (h.1 ()) rfl fun r => (hl r).trans (sheet_at _ _).symm,
    fun r => ?_, ((h.2.2 ()).1).symm.trans (hl 0), ((h.2.2 ()).2).symm.trans (hl 1)⟩
  have k := h.2.1.2.2 ((), r)
  exact ⟨(congrArg V.pt k.1).trans (V.pt_dot z), (congrArg V.pt k.2).trans (V.pt_dot z)⟩

theorem sheet_of_pl {P Q : STm X} {w : V X} (h : ((loopS 𝕏 z).id P Q).Mem ρ w) :
    𝕏.Pl fun y : I × I => squareOf w y.1 y.2 :=
  𝕏.comp h.2.1.2.1.2 (g := fun y : I × I => (((), y.1), y.2)) (by fun_prop)

/-- Squares are values of the type of paths between loops. -/
theorem sheet_ok {K : SCtx X} {P Q : STm X} (hg : 𝕏.Pl fun y : I × I => g y.1 y.2)
    (h : Loops z g) (hP : ∀ ρ, P ρ = line (g 0)) (hQ : ∀ ρ, Q ρ = line (g 1)) :
    TmOk K (fun _ => sheet g) ((loopS 𝕏 z).id P Q) := by
  have e : ∀ r s, ((sheet g).at r).at s = .dot (g r s) := fun r s => by rw [sheet_at, line_at]
  refine ⟨fun {T _ ρ} _ => ⟨fun _ => rfl, ⟨fun y => congrArg Sigma.fst (sheet_at g y.2),
    ⟨fun y => congrArg Sigma.fst (e y.1.2 y.2), ?_⟩, fun y => ⟨?_, ?_⟩⟩, fun p =>
      ⟨(sheet_at _ _).trans (hP _).symm, (sheet_at _ _).trans (hQ _).symm⟩⟩⟩
  · refine Eq.mp (congrArg _ (funext fun y => ?_))
      (𝕏.comp hg (g := fun y : (T × I) × I => (y.1.2, y.2)) (by fun_prop))
    exact (V.pt_dot _).symm.trans (congrArg V.pt (e _ _)).symm
  · exact (e _ _).trans (congrArg V.dot (h _).1)
  · exact (e _ _).trans (congrArg V.dot (h _).2)

/-- A path between two squares is a continuous family of squares. -/
theorem cube_of {P Q F F' : STm X} {w : V X} (h : (((loopS 𝕏 z).id P Q).id F F').Mem ρ w) :
    𝕏.Pl (fun y : I × I × I => squareOf (w.at y.1) y.2.1 y.2.2) ∧ w.at 0 = F ρ ∧ w.at 1 = F' ρ ∧
      ∀ u, ((loopS 𝕏 z).id P Q).Mem ρ (w.at u) :=
  ⟨𝕏.comp h.2.1.2.1.2.1.2 (g := fun y : I × I × I => ((((), y.1), y.2.1), y.2.2)) (by fun_prop),
    (h.2.2 ()).1, (h.2.2 ()).2, fun u => STy.Ok.mem ((STy.Ok.base.id _ _).id P Q) h.2.1 ((), u)⟩

end ComputationalPaths.DependentPath.Plot
