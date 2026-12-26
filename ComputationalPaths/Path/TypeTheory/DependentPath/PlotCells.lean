/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotCount
import ComputationalPaths.Path.TypeTheory.DependentPath.PlotLoops

/-!
# A model with spaces for a 2-complex

The interpretation `Plot.cellInterp t` of the calculus over a 2-complex `X`, seen from a vertex `v`.
The base is `Plot.orbitSpace`, for the group of loops at `v` and the places of the cells of `X`.
All vertices are one point, and a base path is the loop that it gives with chosen arrows to its ends
(`Plot.eval_quote_cell`).  A relation is a square that covers the line at the places in `t`.

* `Plot.cellInterp_good`: all rules hold in this interpretation (`Plot.sound`).
* `Plot.HasCount`: the count of a closed path between two base paths.  It exists
  (`Plot.exists_hasCount`), connected paths have the same (`Plot.HasCount.eq_of_same`), and it
  follows the operations on derivations.
-/

namespace ComputationalPaths.DependentPath

open unitInterval TypedPath Judgement TwoComplex

universe u

namespace Plot

variable {X : TwoComplex.{u}} {v : X.graph.Vertex} {a b c : X.graph.Vertex}

/-! ## The interpretation -/

/-- Loops at `v` move the places. -/
instance {J : X.graph.Vertex → X.graph.Vertex → Type u} : MulAction (X.Arrow v v) (X.At J v) where
  smul g s := s.move g
  one_smul _ := congrArg (At.mk _ _ _) (arrow_refl_trans _)
  mul_smul _ _ _ := congrArg (At.mk _ _ _) (arrow_assoc _ _ _)

theorem smul_eq_move {J : X.graph.Vertex → X.graph.Vertex → Type u} (g : X.Arrow v v)
    (s : X.At J v) : g • s = s.move g := rfl

theorem shift_apply' {J : X.graph.Vertex → X.graph.Vertex → Type u} (g : X.Arrow v v)
    (n : X.Chain J v) (k : X.At J v) : shift g n k = n (g⁻¹ • k) := by
  have h : k = At.move g (g⁻¹ • k) := (smul_inv_smul g k).symm
  conv_lhs => rw [h]
  exact Finsupp.mapDomain_apply (MulAction.injective g) _ _

variable (X v) in
/-- The space of the interpretation. -/
abbrev Cells : Type u := Orbit (X.Arrow v v) (X.At X.Cell v)

noncomputable instance : Inhabited (Cells X v) := ⟨orb (.flat (Steps.const 1))⟩

variable (v) in
/-- The loop of a base path. -/
noncomputable abbrev hol (p : BasePath X.graph a b) : X.Arrow v v := loopOf (arr p)

variable (v) in
/-- The lift of a base path. -/
noncomputable def pathLift : {a b : X.graph.Vertex} → BasePath X.graph a b → I →
    Steps (X.Arrow v v)
  | _, _, .edge e, s => Steps.mix s (Steps.const 1) (Steps.const (hol v (.edge e)))
  | _, _, .refl _, _ => Steps.const 1
  | _, _, .symm p, s => back (pathLift p) (hol v p) s
  | _, _, .trans p q, s => conc (pathLift p) (hol v p) (pathLift q) s

theorem hol_symm (p : BasePath X.graph a b) : hol v p.symm = (hol v p)⁻¹ := loopOf_symm (arr p)

theorem hol_trans (p : BasePath X.graph a b) (q : BasePath X.graph b c) :
    hol v (p.trans q) = hol v p * hol v q :=
  loopOf_trans (arr p) (arr q)

theorem ends_pathLift (p : BasePath X.graph a b) :
    Ends (pathLift v p) (pathLift v p) (hol v p) := by
  induction p with
  | edge e =>
      have h : Continuous (pathLift v (.edge e)) :=
        Steps.continuous_mix continuous_id continuous_const continuous_const
      exact ⟨h, h, Steps.mix_zero _ _, Steps.mix_zero _ _, Steps.mix_one _ _, Steps.mix_one _ _⟩
  | refl a =>
      have h : Steps.const 1 = Steps.const (hol v (.refl a)) :=
        congrArg _ (loopOf_refl (v := v) a).symm
      exact ⟨continuous_const, continuous_const, rfl, rfl, h, h⟩
  | symm p ih => rw [hol_symm]; exact ih.back
  | trans p q ih ih' => rw [hol_trans]; exact ih.conc ih'

theorem ends_of_eq {p q : BasePath X.graph a b} (h : arr p = arr q) :
    Ends (pathLift v p) (pathLift v q) (hol v p) :=
  have P := ends_pathLift (v := v) p
  have Q := ends_pathLift (v := v) q
  ⟨P.ca, Q.ca, P.a₀, Q.a₀, P.a₁, Q.a₁.trans (congrArg (fun g => Steps.const (loopOf g)) h.symm)⟩

variable (X v) in
/-- Which places a relation covers. -/
abbrev Turns := ∀ {a b : X.graph.Vertex}, BasePath X.graph a b → BasePath X.graph a b →
  Set (X.At X.Cell v)

/-- The path of points of a base path. -/
noncomputable def pathPts (p : BasePath X.graph a b) (s : I) : Cells X v :=
  orb (.flat (pathLift v p s))

/-- **The interpretation.**  All vertices are one point, and a relation covers the line at the
places in `t`. -/
noncomputable def cellInterp (t : Turns X v) : Interp X.graph (Cells X v) where
  space := orbitSpace _ _
  vertex _ := default
  edge e := pathPts (.edge e)
  rel p q r s := orb (cellAt (t p q) (pathLift v p) (pathLift v q) r s)
  twP _ _ x := x
  twF _ _ x := x

variable {S : Families.{u} X.graph} (t : Turns X v)

theorem orb_const (g : X.Arrow v v) :
    (orb (.flat (Steps.const g)) : Cells X v) = default :=
  orb_eq_iff.2 ⟨g⁻¹, by rw [Cover.smul_flat, Steps.smul_const, inv_mul_cancel]⟩

theorem pathPts_zero (p : BasePath X.graph a b) : pathPts (v := v) p 0 = default := by
  rw [pathPts, (ends_pathLift p).a₀, orb_const]

theorem pathPts_one (p : BasePath X.graph a b) : pathPts (v := v) p 1 = default := by
  rw [pathPts, (ends_pathLift p).a₁, orb_const]

/-- The value of a base path. -/
theorem eval_quote_cell (p : BasePath X.graph a b) (ρ : Env (Cells X v)) :
    (eval (cellInterp t) (quote S p)).2 ρ = line (pathPts p) := by
  induction p with
  | edge e => rfl
  | refl a => exact (line_dot _).symm
  | symm p ih =>
      rw [quote, eval_symm]
      refine (line_symm _ ih (congrArg V.dot (pathPts_zero p).symm)).trans
        (congrArg line (funext fun s => ?_))
      exact (orb_smul (hol v p)⁻¹ _).symm
  | trans p q ih ih' =>
      rw [quote, eval_trans]
      refine (line_trans _ ih ih' (congrArg V.dot (pathPts_zero p).symm)).trans
        (congrArg line (funext fun s => ?_))
      change _ = orb (Cover.flat (if s ≤ cut then _ else _))
      split_ifs
      · rfl
      · exact (orb_smul (hol v p) _).symm

/-- The interpretation satisfies all conditions, for the cells as relations. -/
theorem cellInterp_good : (cellInterp t).Good S X.rel where
  edge_pl e := ⟨fun s => .flat (pathLift v (.edge e) s), .flat (ends_pathLift _).ca, fun _ => rfl⟩
  edge_zero e := pathPts_zero _
  edge_one e := pathPts_one _
  rel {a b p q} K hR := by
    have E := ends_of_eq (v := v) (arr_eq_iff.2 (.rel hR) : arr p = arr q)
    refine sheet_ok (orbitSpace _ _) (z := default) (g := fun r s =>
      orb (cellAt (t p q) (pathLift v p) (pathLift v q) r s)) ⟨_, cellAt_pl E, fun _ => rfl⟩
      (fun r => ⟨?_, ?_⟩) (fun ρ => ?_) fun ρ => ?_
    · change orb (cellAt _ _ _ r 0) = _
      rw [cellAt_side (by simp), E.a₀, E.b₀, Steps.mix_self, orb_const]
    · change orb (cellAt _ _ _ r 1) = _
      rw [cellAt_side (by simp), E.a₁, E.b₁, Steps.mix_self, orb_const]
    · refine (eval_quote_cell t p ρ).trans (congrArg line (funext fun s => ?_))
      rw [cellAt_side (by simp), Steps.mix_zero]; rfl
    · refine (eval_quote_cell t q ρ).trans (congrArg line (funext fun s => ?_))
      rw [cellAt_side (by simp), Steps.mix_one]; rfl
  twP_pl _ _ h := h
  twP_side _ _ _ _ := rfl
  twF_pl _ _ h := h
  twF_side _ _ _ _ := rfl
  twP_eq _ _ _ _ := rfl
  twF_eq _ _ _ _ := rfl

/-! ## The count of a closed path between paths -/

variable (X v) in
/-- Some environment.  Closed terms do not depend on it. -/
def env₀ : Env (Cells X v) := fun _ => .star

/-- The term `s` is a square with the count `n`. -/
def HasCount (p q : BasePath X.graph a b) (s : Tm S) (n : X.At X.Cell v → ℂ) : Prop :=
  ∃ g, (eval (cellInterp t) s).2 (env₀ X v) = sheet g ∧ Count g (pathLift v p) (pathLift v q) n

theorem Count.loops {p q : BasePath X.graph a b} {g : I → I → Cells X v} {n : X.At X.Cell v → ℂ}
    (h : Count g (pathLift v p) (pathLift v q) n) : Loops default g := by
  obtain ⟨x, -, ex, -, -, x₂, x₃, -⟩ := h
  refine fun r => ⟨?_, ?_⟩
  · rw [ex, x₂]; exact pathPts_zero p
  · rw [ex, x₃]; exact pathPts_one p

theorem Count.start {H K : Type u} [Group H] [MulAction H K] {g : I → I → Orbit H K}
    {a b : I → Steps H} {n : K → ℂ} (h : Count g a b n) : g 0 = fun s => orb (.flat (a s)) := by
  obtain ⟨x, -, ex, x₀, -, -, -, -⟩ := h
  exact funext fun s => (ex _ _).trans (congrArg orb (x₀ s))

/-- Carrying a square does not change its count. -/
theorem Count.slow {H K : Type u} [Group H] [MulAction H K] {g : I → I → Orbit H K}
    {a b : I → Steps H} {n : K → ℂ} (h : Count g a b n) {ψ : I → I} (hψ : Continuous ψ)
    (h₀ : ψ 0 = 0) (h₁ : ψ 1 = 1) : Count (fun r s => g (ψ r) (slow (dip r) s)) a b n := by
  have cs := continuous_slow
  have cd := continuous_dip
  refine h.param (ψ := fun r _ => ψ r) (χ := fun r s => Plot.slow (dip r) s)
    ⟨by fun_prop, cs.comp (f := fun z : I × I => (dip z.1, z.2)) (by fun_prop), fun _ => h₀,
      fun _ => h₁, fun _ => slow_zero _, fun _ => slow_one _⟩ (fun s => ?_) fun s => ?_
  · simp only [dip_zero, one_slow]
  · simp only [dip_one, one_slow]

variable {t} {p q r : BasePath X.graph a b} {s s' : Tm S} {n n' : X.At X.Cell v → ℂ}

theorem Count.quote_start {g : I → I → Cells X v} (h : Count g (pathLift v p) (pathLift v q) n)
    (ρ : Env (Cells X v)) : (eval (cellInterp t) (quote S p)).2 ρ = line (g 0) :=
  (eval_quote_cell t p ρ).trans (congrArg line h.start.symm)

theorem HasCount.symm (h : HasCount t p q s n) (E : arr p = arr q) :
    HasCount t q p (.symm (Coef.pathTy S a b) (quote S p) (quote S q) s) fun k => - n k := by
  obtain ⟨g, hg, c⟩ := h
  exact ⟨_, (congrFun (eval_symm _ _ _ _ _) _).trans
    (sheet_symm (orbitSpace _ _) c.loops hg (c.quote_start _)),
    (c.symm (ends_of_eq E)).slow continuous_id rfl rfl⟩

theorem HasCount.trans (h : HasCount t p q s n) (h' : HasCount t q r s' n') (E : arr p = arr q) :
    HasCount t p r (.trans (Coef.pathTy S a b) (quote S p) (quote S q) (quote S r) s s')
      fun k => n k + n' k := by
  obtain ⟨g, hg, c⟩ := h
  obtain ⟨g', hg', c'⟩ := h'
  exact ⟨_, (congrFun (eval_trans _ _ _ _ _ _ _) _).trans
    (sheet_trans (orbitSpace _ _) c.loops c'.loops hg hg' (c.quote_start _)),
    (c.trans (ends_of_eq E) c').slow continuous_id rfl rfl⟩

theorem HasCount.right (h : HasCount t p q s n) (E : arr p = arr q) (r : BasePath X.graph b c) :
    HasCount t (p.trans r) (q.trans r) (.map (Coef.pathTy S a c)
      (.trans .base (.vertex a) (.vertex b) (.vertex c) (.var 1) (quote S r))
      (quote S p) (quote S q) s) n := by
  obtain ⟨g, hg, k⟩ := h
  have R := ends_pathLift (v := v) r
  have e : conc (pathLift v q) (hol v p) (pathLift v r) = pathLift v (q.trans r) := by
    change _ = conc _ (loopOf (arr q)) _
    rw [← E]
  have k' : Count _ (pathLift v (p.trans r)) (pathLift v (q.trans r)) n :=
    e ▸ k.right (ends_of_eq E) R.ca R.a₀
  refine ⟨_, (congrFun (eval_map _ _ _ _ _ _) _).trans (sheet_map (orbitSpace _ _) k'.loops hg
    (k.quote_start _) fun u x => ?_), k'.slow continuous_late late_zero late_one⟩
  rw [eval_trans]
  exact line_trans (orbitSpace _ _) rfl (eval_quote_cell t r _) (congrArg V.dot (k.loops u).1.symm)

theorem HasCount.left {p q : BasePath X.graph b c} (h : HasCount t p q s n) (E : arr p = arr q)
    (r : BasePath X.graph a b) :
    HasCount t (r.trans p) (r.trans q) (.map (Coef.pathTy S a c)
      (.trans .base (.vertex a) (.vertex b) (.vertex c) (quote S r) (.var 1))
      (quote S p) (quote S q) s) fun k => n ((hol v r)⁻¹ • k) := by
  obtain ⟨g, hg, k⟩ := h
  have R := ends_pathLift (v := v) r
  have k' : Count _ (pathLift v (r.trans p)) (pathLift v (r.trans q))
      fun k => n ((hol v r)⁻¹ • k) :=
    k.left (ends_of_eq E) R.ca R.a₁
  refine ⟨_, (congrFun (eval_map _ _ _ _ _ _) _).trans (sheet_map (orbitSpace _ _) k'.loops hg
    (k.quote_start _) fun u x => ?_), k'.slow continuous_late late_zero late_one⟩
  rw [eval_trans]
  exact line_trans (orbitSpace _ _) (eval_quote_cell t r _) rfl
    (congrArg V.dot (pathPts_zero r).symm)

theorem HasCount.inv (h : HasCount t p q s n) (E : arr p = arr q) :
    HasCount t p.symm q.symm (.map (Coef.pathTy S b a)
      (.symm .base (.vertex a) (.vertex b) (.var 1)) (quote S p) (quote S q) s)
      fun k => - n (hol v p • k) := by
  obtain ⟨g, hg, k⟩ := h
  have e : back (pathLift v q) (hol v p) = pathLift v q.symm := by
    change _ = back _ (loopOf (arr q))
    rw [← E]
  have k' : Count _ (pathLift v p.symm) (pathLift v q.symm) fun k => - n (hol v p • k) :=
    e ▸ k.inv (e := hol v p)
  refine ⟨_, (congrFun (eval_map _ _ _ _ _ _) _).trans (sheet_map (orbitSpace _ _) k'.loops hg
    (k.quote_start _) fun u x => ?_), k'.slow continuous_late late_zero late_one⟩
  rw [eval_symm]
  exact line_symm (orbitSpace _ _) rfl (congrArg V.dot (k.loops u).1.symm)

open Classical in
theorem hasCount_rel (E : arr p = arr q) : HasCount t p q (.rel p q : Tm S)
    fun k => if k ∈ t p q then 2 * Real.pi * Complex.I else 0 :=
  ⟨_, rfl, count_cellAt (ends_of_eq E)⟩

/-! ### Closed terms -/

theorem sheet_injective {Y : Type u} [Inhabited Y] :
    Function.Injective (sheet : (I → I → Y) → V Y) := fun g g' h => by
  rw [← squareOf_sheet g, ← squareOf_sheet g', h]

section Closed

variable (hU : ¬ S.Universe) (hs : ¬ S.Sets) (hA : ¬ S.TriangleAll) (hN : ¬ S.Numbers)
  (hη : S.Functions → S.ExtBeta → ¬ S.ExtEta)
include hU hs hA hN hη

/-- Every closed path between base paths has a count, and connected ones have the same. -/
theorem exists_count (E : arr p = arr q)
    (h : Same₂ X.rel (.vertex a) (.vertex b) (quote S p) (quote S q) s s') (ρ : Env (Cells X v)) :
    ∃ g g' n, (eval (cellInterp t) s).2 ρ = sheet g ∧ (eval (cellInterp t) s').2 ρ = sheet g' ∧
      Count g (pathLift v p) (pathLift v q) n ∧ Count g' (pathLift v p) (pathLift v q) n := by
  obtain ⟨w, hw⟩ := joined_of_connected (cellInterp_good t) hU hs hA hN hη h
  have hw := hw.pl (ρ := fun _ : Unit => ρ) trivial
  obtain ⟨hW, h₀, h₁, hu⟩ := cube_of (orbitSpace _ _) hw
  have k := fun u => sheet_of (orbitSpace _ _) (hu u)
  have eP := eval_quote_cell (S := S) t p ρ
  have eQ := eval_quote_cell (S := S) t q ρ
  obtain ⟨n, hn⟩ := Count.family (ends_of_eq E) hW
    (fun u s => congrFun (line_injective ((k u).2.2.1.symm.trans eP)) s)
    (fun u s => congrFun (line_injective ((k u).2.2.2.symm.trans eQ)) s)
    (fun u r => ((k u).2.1 r).1.trans (pathPts_zero p).symm)
    (fun u r => ((k u).2.1 r).2.trans (pathPts_one p).symm)
  exact ⟨_, _, n, h₀.symm.trans (k 0).1, h₁.symm.trans (k 1).1, hn 0, hn 1⟩

theorem HasCount.eq_of_same (h : HasCount t p q s n) (h' : HasCount t p q s' n')
    (E : arr p = arr q)
    (e : Same₂ X.rel (.vertex a) (.vertex b) (quote S p) (quote S q) s s') : n = n' := by
  obtain ⟨g, g', m, hg, hg', c, c'⟩ := exists_count hU hs hA hN hη (t := t) E e (env₀ X v)
  obtain ⟨f, hf, d⟩ := h
  obtain ⟨f', hf', d'⟩ := h'
  obtain rfl := sheet_injective (hg.symm.trans hf)
  obtain rfl := sheet_injective (hg'.symm.trans hf')
  exact (d.unique c).trans (c'.unique d')

theorem exists_hasCount (E : arr p = arr q)
    (h : IsPath₂ X.rel (.vertex a) (.vertex b) (quote S p) (quote S q) s) :
    ∃ n, HasCount t p q s n := by
  obtain ⟨g, -, n, hg, -, c, -⟩ :=
    exists_count hU hs hA hN hη (t := t) E ⟨_, .refl h.regular.2 h⟩ (env₀ X v)
  exact ⟨n, g, hg, c⟩

end Closed

end Plot

end ComputationalPaths.DependentPath
