/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.NoTriangle
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseLoops

/-!
# The triangle rule for pairs is needed with a universe too

`NoTriangle.lean` shows that without the triangle rule for pairs the cells do not generate all paths
between paths.  The new loop `etaLoop S v` can be moved along itself, and this exchanges two copies
of it (`crossing S v`).  The model of that file has no universe.  This file computes the same
weights in the model of `ShapeModel.lean`, which allows a universe.  So a universe, with its
triangle rule or without, does not help.

* `Shaped.weight_crossing`: the exchange has the weight `slide eta`.
* `not_cells_generate_of_not_triangle`: so without the triangle rule some closed path from `refl v`
  to itself is not the term of a derivation, in every calculus without functions and without the
  rule for sets.
* `not_cells_generate_of_triangleAll`: the same if the calculus has a triangle for every term.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement TwoComplex World
open Chain (Val push)

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {K : Type u} [AddCommGroup K]

namespace Shaped

variable (w : Weight S K)

/-! ## Values of terms -/

theorem val_runit (A : Ty S) (a b p : Tm S) (σ : Shapes K) (γ : Chain.Env K) :
    val w (Tm.runit A a b p) σ γ = 0 := rfl

theorem val_ap (X : Ty S) (k u v q : Tm S) (σ : Shapes K) (γ : Chain.Env K) :
    val w (Tm.ap X k u v q) σ γ = val w k (cons (shape w v σ) σ) (push (val w q σ γ) 0) := by
  rw [Tm.ap, val_map_eq, val_wk]; rfl

theorem val_compR (A : Ty S) (a b c q p p' s : Tm S) (σ : Shapes K) (γ : Chain.Env K) :
    val w (Tm.compR A a b c q p p' s) σ γ = val w s σ γ := by
  rw [Tm.compR, val_ap, Tm.onR, val_trans, val_wk, Chain.pop_push, map_zero, add_zero]; rfl

/-- The value of a path between paths that path induction gives, if it is `0` at `refl`. -/
theorem val_J_path {T : Ty S} {a b e p u v : Tm S} {σ : Shapes K} {γ : Chain.Env K}
    (he : val w e σ γ = 0) : val w (.J (.id T u v) a e b p) σ γ =
      val w v (cons 0 (cons (shape w b σ) σ)) (push 0 (push (val w p σ γ) 0)) -
        val w u (cons 0 (cons (shape w b σ) σ)) (push 0 (push (val w p σ γ) 0)) := by
  rw [val_J, he, zero_add, eval_id, ← Prod.zero_eq_mk, map_zero, sub_zero]

theorem val_lunit (A : Ty S) (a b p : Tm S) (σ : Shapes K) (γ : Chain.Env K) :
    val w (Tm.lunit A a b p) σ γ = 0 := by
  rw [Tm.lunit, val_J_path w (val_runit w _ _ _ _ σ γ), val_trans]
  exact (congrArg (0 - ·) (zero_add _)).trans (sub_zero _)

/-- The value of the new loop at a point `x`. -/
theorem val_etaLoop (x : Tm S) (σ : Shapes K) (γ : Chain.Env K) (f : Nat → Bool) :
    val w x.etaLoop σ γ f = γ.1 • w.eta + w.slide (val w x σ γ f) := by
  have k : val w (Tm.fstEta .base .base x.diag) σ γ =
      Chain.fst (val w (.pairEta .base .base x.diag) σ γ) := by
    rw [Tm.fstEta, Tm.mapFst, val_J_path w (by rfl)]
    change Chain.fst (val w (.pairEta .base .base x.diag) σ γ) -
      Chain.fst (val w (Exp.wk (Exp.wk (Tm.eta .base x.diag))) _ _) = _
    rw [val_wk, val_wk]
    exact (congrArg (_ - Chain.fst ·) (map_zero _)).trans (sub_zero _)
  have h : val w x.etaLoop σ γ = Chain.fst (val w (.pairEta .base .base x.diag) σ γ) := by
    rw [Tm.etaLoop, val_trans, val_trans, Tm.etaTurn, val_trans, val_symm, val_symm, k]
    change -0 + (-0 + _ + 0) = _
    rw [neg_zero, zero_add, zero_add, add_zero]
  rw [h]; rfl

theorem val_rinv (A : Ty S) (a b p : Tm S) (σ : Shapes K) (γ : Chain.Env K) :
    val w (Tm.rinv A a b p) σ γ = 0 := by
  have h : val w (Tm.rinvRefl A a) σ γ = 0 := by
    rw [Tm.rinvRefl, val_trans]
    exact (congrArg₂ _ (val_map_zero w rfl) rfl).trans (add_zero _)
  rw [Tm.rinv, val_J_path w h, val_trans, val_symm, add_neg_cancel]
  exact sub_zero _

/-! ## Weights -/

/-- The exchange has the weight `slide eta`. -/
theorem weight_crossing (v : G.Vertex) : weight w (crossing S v) = w.slide w.eta := by
  let γ : Chain.Env K := push 0 (push (val w (etaLoop S v) 0 (1, 0)) 0)
  let σ : Shapes K := cons 0 (cons 0 0)
  have h : val w (crossing S v) 0 (1, 0) =
      (0 + val w (Tm.etaLoop (.var 1)) σ γ) - (val w (etaLoop S v) σ γ + 0) := by
    rw [crossing, val_J_path w, val_trans, val_trans]
    · rfl
    · rw [val_trans, val_runit, val_symm, val_lunit, neg_zero, add_zero]
  have h₀ : ∀ σ (γ : Chain.Env K) f, val w (etaLoop S v) σ γ f = γ.1 • w.eta := fun σ γ f => by
    rw [etaLoop, val_etaLoop]
    exact (congrArg (_ + ·) (map_zero w.slide)).trans (add_zero _)
  rw [weight, h, zero_add, add_zero]
  change val w (Tm.etaLoop (.var 1)) σ γ _ - val w (etaLoop S v) σ γ _ = _
  rw [val_etaLoop, h₀]
  change (0 : ℤ) • w.eta + w.slide (val w (etaLoop S v) 0 (1, 0) _) - (0 : ℤ) • w.eta = _
  rw [h₀, zero_zsmul, zero_add, sub_zero, one_zsmul]

theorem weight_compR (A : Ty S) (a b c q p p' s : Tm S) :
    weight w (Tm.compR A a b c q p p' s) = weight w s :=
  congrFun (val_compR w A a b c q p p' s _ _) _

/-- The new loop weighs `(1, 0)` and the exchange weighs `(0, 1)`. -/
def crossWeight (S : Families.{u} G) (hS : ¬ S.Triangle) :
    Weight S (ULift.{u} Int × ULift.{u} Int) where
  eta := (⟨1⟩, 0)
  slide := (AddMonoidHom.inr _ _).comp (AddMonoidHom.fst _ _)
  eta_eq := fun h => absurd h hS

end Shaped

/-! ## Conclusions -/

/-- There is a closed path from `refl v` to itself with the weight of the exchange. -/
theorem exists_crossing_shaped (R : Relations G) (v : G.Vertex) : ∃ t : Tm S,
    IsPath₂ R (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v)) t ∧
      ∀ {K : Type u} [AddCommGroup K] (w : Shaped.Weight S K),
        Shaped.weight w t = w.slide w.eta := by
  let Δ := World.empty S R
  have hl := etaLoop_ok Δ v
  have h₂ := hl.trans₂ hl
  have hr := h₂.rinv
  refine ⟨_, hr.symm₂.trans₂ ((h₂.symm₂.compR (crossing_ok Δ v)).trans₂ hr), fun w => ?_⟩
  rw [Shaped.weight_trans, Shaped.weight_trans, Shaped.weight_symm, Shaped.weight_compR,
    Shaped.weight_crossing, add_comm (w.slide w.eta), neg_add_cancel_left]

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph}

/-- A closed path with a weight is not the term of a derivation. -/
theorem not_derivTerm_of_weight (hF : ¬ S.Functions) (hT : ¬ S.Sets) (hN : ¬ S.Numbers)
    {K : Type u} [AddCommGroup K]
    (w : Shaped.Weight S K) {v : X.graph.Vertex} {t : Tm S} (e : Shaped.weight w t ≠ 0)
    (d : Deriv X (.refl v) (.refl v)) :
    ¬ Same₂ X.rel (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v))
      (derivTerm S d) t := fun h =>
  e ((Shaped.weight_eq w hF hT hN h).symm.trans (congrFun (Shaped.val_derivTerm w d _ _) _))

/-- **Without the triangle rule for pairs the cells do not generate all paths between paths**, also
if the calculus has a universe. -/
theorem not_cells_generate_of_not_triangle (hF : ¬ S.Functions) (hT : ¬ S.Sets)
    (hN : ¬ S.Numbers) (hS : ¬ S.Triangle) (v : X.graph.Vertex) : ∃ t : Tm S,
      IsPath₂ X.rel (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v)) t ∧
        ∀ d : Deriv X (.refl v) (.refl v), ¬ Same₂ X.rel (.vertex v) (.vertex v)
          (quote S (.refl v)) (quote S (.refl v)) (derivTerm S d) t := by
  obtain ⟨t, ht, e⟩ := exists_crossing_shaped (S := S) X.rel v
  refine ⟨t, ht, not_derivTerm_of_weight hF hT hN (Shaped.crossWeight S hS) ?_⟩
  rw [e]
  exact fun h => one_ne_zero (congrArg (fun x => (Prod.snd x).down) h)

/-- **With a triangle for every term they do not either.** -/
theorem not_cells_generate_of_triangleAll (hF : ¬ S.Functions) (hT : ¬ S.Sets)
    (hN : ¬ S.Numbers) (hS : S.Triangle) (hA : S.TriangleAll) (v : X.graph.Vertex) : ∃ t : Tm S,
      IsPath₂ X.rel (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v)) t ∧
        ∀ d : Deriv X (.refl v) (.refl v), ¬ Same₂ X.rel (.vertex v) (.vertex v)
          (quote S (.refl v)) (quote S (.refl v)) (derivTerm S d) t := by
  obtain ⟨t, ht, e⟩ := exists_extraLoop_shaped hS hA X.rel v
  refine ⟨t, ht, not_derivTerm_of_weight hF hT hN { triangle := (⟨1⟩ : ULift.{u} ℤ) } ?_⟩
  rw [e]
  exact fun h => one_ne_zero (congrArg ULift.down h)

end ComputationalPaths.DependentPath
