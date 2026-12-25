/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.GeneratedPaths
import ComputationalPaths.Path.TypeTheory.DependentPath.NewLoops
import ComputationalPaths.Path.TypeTheory.DependentPath.TriangleLoops

/-!
# Without the triangle rule the cells do not generate all paths between paths

Without the triangle rule for pairs there is a new loop `Tm.etaLoop x` at every point `x` of the
base (`NewLoops.lean`).  Since it is there for every point, it is natural: each path `p` from `x`
to `y` gives a path from `etaLoop x ⬝ p` to `p ⬝ etaLoop y`.  Now take for `p` the loop `etaLoop v`
itself.  Both sides are `etaLoop v ⬝ etaLoop v`, and naturality gives a closed path from this term
to itself (`crossing`).  It exchanges the two copies of the loop.  This file shows that no
relation gives it:

* `exists_crossing`: for each integer `n` there is a closed path from `refl v` to itself that
  exchanges two copies of the loop `n` times.
* `infinite_twoPath_of_not_triangle`: so there are infinitely many closed paths from `refl v` to
  itself, for every presentation, also for one without relations.
* `cells_generate_iff`: for a calculus without functions, universe and the rule for sets, over a
  2-complex with a vertex, every closed path between two base paths comes from a derivation if and
  only if the calculus has the triangle rule and does not have a triangle of its own for every term.
  So without functions the assumptions of `exists_connected_derivTerm` are the weakest possible
  ones.  `PlotExact.lean` has the condition with functions.

The proof uses two weights of `ChainModel.lean` for the eta step: a constant one, `Weight.eta`, and
one for the way the step changes along a path, `Weight.slide`.  The exchange has the weight
`slide eta`.  In the language of homotopy theory the new loop is an element of degree one, and the
exchange is its product with itself.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement TwoComplex World Chain

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {K : Type u} [AddCommGroup K]
variable (W : Chain.Weight S K)

/-! ## Values of terms -/

namespace Chain

/-- The value of the image of a path. -/
theorem eval_map_eq (X : Ty S) (u a b p : Tm S) (γ : Env K) :
    eval W (Tm.map X u a b p) γ = eval W u (push 0 (push (eval W p γ) 0)) := by
  rw [Tm.map, eval_J, eval_id, eval_wk_tm, eval_wk_tm, pop_push, pop_push, eval_refl,
    ← Prod.zero_eq_mk, map_zero]
  rw [map_zero, sub_zero, sub_zero]
  exact zero_add _

theorem eval_ap (X : Ty S) (k u v q : Tm S) (γ : Env K) :
    eval W (Tm.ap X k u v q) γ = eval W k (push (eval W q γ) 0) := by
  rw [Tm.ap, eval_map_eq, eval_wk_tm]; rfl

theorem eval_compR (A : Ty S) (a b c q p p' s : Tm S) (γ : Env K) :
    eval W (Tm.compR A a b c q p p' s) γ = eval W s γ := by
  rw [Tm.compR, eval_ap, Tm.onR, eval_trans, eval_wk_tm, pop_push, map_zero, add_zero]; rfl

theorem eval_compL (A : Ty S) (a b c p q q' s : Tm S) (γ : Env K) :
    eval W (Tm.compL A a b c p q q' s) γ = eval W s γ := by
  rw [Tm.compL, eval_ap, Tm.onL, eval_trans, eval_wk_tm, pop_push, map_zero, zero_add]; rfl

theorem eval_runit (A : Ty S) (a b p : Tm S) (γ : Env K) : eval W (Tm.runit A a b p) γ = 0 := rfl

/-- The value of a path between paths that path induction gives, if it is `0` at `refl`. -/
theorem eval_J_path {T : Ty S} {a b e p u v : Tm S} {γ : Env K} (he : eval W e γ = 0) :
    eval W (.J (.id T u v) a e b p) γ =
      eval W v (push 0 (push (eval W p γ) 0)) - eval W u (push 0 (push (eval W p γ) 0)) := by
  rw [eval_J, he, zero_add, eval_id, ← Prod.zero_eq_mk, map_zero, sub_zero]

theorem eval_lunit (A : Ty S) (a b p : Tm S) (γ : Env K) : eval W (Tm.lunit A a b p) γ = 0 := by
  rw [Tm.lunit, eval_J_path W (eval_runit W _ _ _ _ γ), eval_trans]
  exact (congrArg (0 - ·) (zero_add _)).trans (sub_zero _)

/-- The value of the new loop at a point `x`. -/
theorem eval_etaLoop (x : Tm S) (γ : Env K) (f : Nat → Bool) :
    eval W x.etaLoop γ f = γ.1 • W.eta + W.slide (eval W x γ f) := by
  have k : eval W (Tm.fstEta .base .base x.diag) γ =
      fst (eval W (.pairEta .base .base x.diag) γ) := by
    rw [Tm.fstEta, Tm.mapFst, eval_J_path W (by rfl)]
    change fst (eval W (.pairEta .base .base x.diag) γ) -
      fst (eval W (Exp.wk (Exp.wk (Tm.eta .base x.diag))) _) = _
    rw [eval_wk_tm, eval_wk_tm]
    exact (congrArg (_ - fst ·) (map_zero _)).trans (sub_zero _)
  have h : eval W x.etaLoop γ = fst (eval W (.pairEta .base .base x.diag) γ) := by
    rw [Tm.etaLoop, eval_trans, eval_trans, Tm.etaTurn, eval_trans, eval_symm, eval_symm, k]
    change -0 + (-0 + _ + 0) = _
    rw [neg_zero, zero_add, zero_add, add_zero]
  rw [h]; rfl

theorem eval_compI (A : Ty S) (a b p p' s : Tm S) {γ : Env K} (h : eval W s γ = 0) :
    eval W (Tm.compI A a b p p' s) γ = 0 := eval_map W h

theorem eval_assoc (A : Ty S) (a b c d p q r : Tm S) (γ : Env K) :
    eval W (Tm.assoc A a b c d p q r) γ = 0 := by
  have h : eval W (Tm.assocRefl A a b c p q) γ = 0 := by
    rw [Tm.assocRefl, eval_trans, eval_symm, eval_compL, eval_runit, eval_runit, neg_zero, add_zero]
  rw [Tm.assoc, eval_J_path W h]
  rw [eval_trans, eval_trans, eval_trans, eval_trans, add_assoc]
  exact sub_self _

theorem eval_rinv (A : Ty S) (a b p : Tm S) (γ : Env K) : eval W (Tm.rinv A a b p) γ = 0 := by
  have h : eval W (Tm.rinvRefl A a) γ = 0 := by
    rw [Tm.rinvRefl, eval_trans, eval_compL, eval_runit, add_zero]; rfl
  rw [Tm.rinv, eval_J_path W h, eval_trans, eval_symm, add_neg_cancel]
  exact sub_zero _

theorem eval_linv (A : Ty S) (a b p : Tm S) (γ : Env K) : eval W (Tm.linv A a b p) γ = 0 := by
  have h : eval W (Tm.linvRefl A a) γ = 0 := by
    rw [Tm.linvRefl, eval_trans, eval_runit, zero_add]; rfl
  rw [Tm.linv, eval_J_path W h, eval_trans, eval_symm, neg_add_cancel]
  exact sub_zero _

/-- A use of the groupoid laws has the value `0`. -/
theorem eval_lawTerm {a b : G.Vertex} {p q : BasePath G a b} (s : Law p q) (γ : Env K) :
    eval W (lawTerm S s) γ = 0 := by
  induction s with
  | rfl p => rfl
  | sym _ ih => rw [lawTerm, eval_symm, ih, neg_zero]
  | tr _ _ ih ih' => rw [lawTerm, eval_trans, ih, ih', add_zero]
  | symm_congr _ ih => exact eval_compI W _ _ _ _ _ _ ih
  | trans_congr _ _ ih ih' => rw [lawTerm, eval_trans, eval_compR, eval_compL, ih, ih', add_zero]
  | assoc => exact eval_assoc W _ _ _ _ _ _ _ _ γ
  | refl_trans => exact eval_lunit W _ _ _ _ γ
  | trans_refl => exact eval_runit W _ _ _ _ γ
  | trans_symm => exact eval_rinv W _ _ _ _ γ
  | symm_trans => exact eval_linv W _ _ _ _ γ

/-- If no relation has a weight, then the term of a derivation has the value `0`. -/
theorem eval_derivTerm {X : TwoComplex.{u}} {S : Families.{u} X.graph} (W : Chain.Weight S K)
    (hW : ∀ v w p q, W.rel v w p q = 0) {a b : X.graph.Vertex} {p q : BasePath X.graph a b}
    (d : Deriv X p q) (γ : Env K) : eval W (derivTerm S d) γ = 0 := by
  induction d with
  | law k => exact eval_lawTerm W _ γ
  | cell c => exact funext fun _ => (congrArg (γ.1 • ·) (hW _ _ _ _)).trans (zsmul_zero _)
  | symm d ih => rw [derivTerm, eval_symm, ih, neg_zero]
  | trans d d' ih ih' => rw [derivTerm, eval_trans, ih, ih', add_zero]
  | hcomp d d' ih ih' =>
      rw [derivTerm, eval_trans, eval_map W ih, eval_map W ih', add_zero]
  | inv d ih => exact eval_map W ih

end Chain

/-! ## The exchange -/

theorem Tm.etaLoop_subst (x : Tm S) (σ : Nat → Tm S) :
    x.etaLoop.subst σ = Tm.etaLoop (x.subst σ) := by
  simp only [Tm.etaLoop, Tm.trans_subst, Tm.symm_subst, Tm.mapFst, Exp.subst, wk_subst_lift,
    lift_succ, lift_zero]
  rfl

/-- **The exchange of two copies of the new loop at `v`**: naturality of the loop at itself. -/
def crossing (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  .J (.id (.id .base (.vertex v) (.var 1))
      (Tm.trans .base (.vertex v) (.vertex v) (.var 1) (etaLoop S v) (.var 0))
      (Tm.trans .base (.vertex v) (.var 1) (.var 1) (.var 0) (Tm.etaLoop (.var 1))))
    (.vertex v)
    (Tm.trans (.id .base (.vertex v) (.vertex v))
      (Tm.trans .base (.vertex v) (.vertex v) (.vertex v) (etaLoop S v) (.refl (.vertex v)))
      (etaLoop S v)
      (Tm.trans .base (.vertex v) (.vertex v) (.vertex v) (.refl (.vertex v)) (etaLoop S v))
      (Tm.runit .base (.vertex v) (.vertex v) (etaLoop S v))
      (Tm.symm (.id .base (.vertex v) (.vertex v))
        (Tm.trans .base (.vertex v) (.vertex v) (.vertex v) (.refl (.vertex v)) (etaLoop S v))
        (etaLoop S v) (Tm.lunit .base (.vertex v) (.vertex v) (etaLoop S v))))
    (.vertex v) (etaLoop S v)

/-- The loop twice. -/
abbrev etaTwice (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.trans .base (.vertex v) (.vertex v) (.vertex v) (etaLoop S v) (etaLoop S v)

theorem etaLoop_ok (Δ : World S R) (v : G.Vertex) :
    Δ.Has (etaLoop S v) (.id .base (.vertex v) (.vertex v)) := .etaLoop Δ.ok v

theorem crossing_ok (Δ : World S R) (v : G.Vertex) : Δ.Has (crossing S v)
    (.id (.id .base (.vertex v) (.vertex v)) (etaTwice S v) (etaTwice S v)) := by
  have ha : Δ.Has (.vertex v) .base := .vertex v Δ.ok
  have h₂ := Hom.path_ok ha
  have hl := etaLoop_ok Δ v
  have e : ∀ σ, (etaLoop S v).subst σ = etaLoop S v := fun σ => Tm.etaLoop_subst _ σ
  have := (World.exists_J ha ((etaLoop_ok (Δ.path ha) v).trans₂ h₂)
    (h₂.trans₂ (.etaLoopAt (Δ.path ha).ok (Hom.end_ok ha)))
    (by
      simp only [Tm.trans_subst, Exp.subst, Tm.etaLoop_subst, e]
      exact hl.runit.trans₂ hl.lunit.symm₂)).1 hl
  simp only [Tm.trans_subst, Exp.subst, Tm.etaLoop_subst, e] at this
  exact this

/-- The exchange has the weight `slide eta`. -/
theorem weight_crossing (v : G.Vertex) : weight W (crossing S v) = W.slide W.eta := by
  have he : ∀ γ : Chain.Env K, Chain.eval W (Tm.trans (.id .base (.vertex v) (.vertex v))
      (Tm.trans .base (.vertex v) (.vertex v) (.vertex v) (etaLoop S v) (.refl (.vertex v)))
      (etaLoop S v)
      (Tm.trans .base (.vertex v) (.vertex v) (.vertex v) (.refl (.vertex v)) (etaLoop S v))
      (Tm.runit .base (.vertex v) (.vertex v) (etaLoop S v))
      (Tm.symm (.id .base (.vertex v) (.vertex v))
        (Tm.trans .base (.vertex v) (.vertex v) (.vertex v) (.refl (.vertex v)) (etaLoop S v))
        (etaLoop S v) (Tm.lunit .base (.vertex v) (.vertex v) (etaLoop S v)))) γ = 0 := fun γ => by
    rw [eval_trans, eval_runit, eval_symm, eval_lunit, neg_zero, add_zero]
  let γ : Chain.Env K := push 0 (push (Chain.eval W (etaLoop S v) (1, 0)) 0)
  have h : Chain.eval W (crossing S v) (1, 0) =
      (0 + Chain.eval W (Tm.etaLoop (.var 1)) γ) - (Chain.eval W (etaLoop S v) γ + 0) := by
    rw [crossing, eval_J_path W (he _), eval_trans, eval_trans]; rfl
  have h₀ : ∀ (γ : Chain.Env K) f, Chain.eval W (etaLoop S v) γ f = γ.1 • W.eta := fun γ f => by
    rw [etaLoop, eval_etaLoop]
    exact (congrArg (_ + ·) (map_zero W.slide)).trans (add_zero _)
  rw [weight, h, zero_add, add_zero]
  change Chain.eval W (Tm.etaLoop (.var 1)) γ _ - Chain.eval W (etaLoop S v) γ _ = _
  rw [eval_etaLoop, h₀]
  change (0 : ℤ) • W.eta + W.slide (Chain.eval W (etaLoop S v) (1, 0) _) - (0 : ℤ) • W.eta = _
  rw [h₀, zero_zsmul, zero_add, sub_zero, one_zsmul]

theorem weight_compR (A : Ty S) (a b c q p p' s : Tm S) :
    weight W (Tm.compR A a b c q p p' s) = weight W s :=
  congrFun (eval_compR W A a b c q p p' s _) _

/-- For each integer `n` there is a closed path from `refl v` to itself that exchanges two copies
of the new loop `n` times. -/
theorem exists_crossing (R : Relations G) (v : G.Vertex) (n : ℤ) : ∃ t : Tm S,
    IsPath₂ R (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v)) t ∧
      ∀ {K : Type u} [AddCommGroup K] (W : Chain.Weight S K),
        weight W t = n • W.slide W.eta := by
  let Δ := World.empty S R
  have hl := etaLoop_ok Δ v
  have h₂ := hl.trans₂ hl
  have hr := h₂.rinv
  have ht := hr.symm₂.trans₂ ((h₂.symm₂.compR (crossing_ok Δ v)).trans₂ hr)
  obtain ⟨s, hs, e⟩ := exists_zpow ht n
  refine ⟨s, hs, fun W => ?_⟩
  rw [e, weight_trans, weight_trans, weight_symm, weight_compR, weight_crossing,
    add_comm (W.slide W.eta), neg_add_cancel_left]

/-- The new loop weighs `(1, 0)` and the exchange weighs `(0, 1)`.  Relations weigh nothing. -/
def crossWeight (S : Families.{u} G) (hS : ¬ S.Triangle) :
    Chain.Weight S (ULift.{u} Int × ULift.{u} Int) where
  rel := fun _ _ _ _ => 0
  over := fun _ _ _ => 0
  triangle := 0
  eta := (⟨1⟩, 0)
  slide := (AddMonoidHom.inr _ _).comp (AddMonoidHom.fst _ _)
  eta_eq := fun h => absurd h hS

/-- **Without the triangle rule there are infinitely many closed paths from `refl v` to itself**,
for all relations.  They are different up to connection. -/
theorem infinite_twoPath_of_not_triangle (hS : S.Basic) (hT : ¬ S.Triangle) (R : Relations G)
    (v : G.Vertex) : Infinite (TwoPath S R (.refl v) (.refl v)) := by
  refine Infinite.of_surjective (fun t => (t.weight hS (crossWeight S hT)).2.down) fun n => ?_
  obtain ⟨t, ht, e⟩ := exists_crossing (S := S) R v n
  refine ⟨.mk t ht, ?_⟩
  change (weight (crossWeight S hT) t).2.down = n
  rw [e]
  change (n • (⟨1⟩ : ULift.{u} Int)).down = n
  simp

/-! ## The exact condition -/

/-- **When the cells generate all paths between paths.**  Take a 2-complex with a vertex, and a
calculus without functions, universe and the rule for sets.  Every closed path between two base
paths is connected to the term of a derivation if and only if the calculus has the triangle rule
for pairs, and the rule does not have a term of its own for every term `h`. -/
theorem cells_generate_iff {X : TwoComplex.{u}} {S : Families.{u} X.graph} (hS : S.Basic)
    (v₀ : X.graph.Vertex) :
    (∀ {v w : X.graph.Vertex} {p q : BasePath X.graph v w} {t : Tm S},
      IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t → ∃ d : Deriv X p q,
        Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d) t) ↔
      S.Triangle ∧ ¬ S.TriangleAll := by
  refine ⟨fun h => ?_, fun h t => exists_connected_derivTerm
    (Families.PairsOnly.cellular ⟨hS, h.1⟩ h.2)⟩
  have hT : S.Triangle := by
    by_contra hT
    obtain ⟨t, ht, e⟩ := exists_crossing (S := S) X.rel v₀ 1
    obtain ⟨d, hd⟩ := h ht
    have k := hd.weight_eq hS (crossWeight S hT)
    rw [e, one_zsmul] at k
    have := (congrFun (eval_derivTerm (crossWeight S hT) (fun _ _ _ _ => rfl) d (1, 0))
      _).symm.trans k
    exact zero_ne_one (congrArg (fun x => (Prod.snd x).down) this)
  refine ⟨hT, fun hA => ?_⟩
  obtain ⟨t, ht, e⟩ := exists_extraLoop hT hA X.rel v₀ 1
  obtain ⟨d, hd⟩ := h ht
  have k := hd.weight_eq hS (triangleWeight S)
  rw [e, one_zsmul] at k
  have := (congrFun (eval_derivTerm (triangleWeight S) (fun _ _ _ _ => rfl) d (1, 0))
    _).symm.trans k
  exact zero_ne_one (congrArg ULift.down this)

end ComputationalPaths.DependentPath
