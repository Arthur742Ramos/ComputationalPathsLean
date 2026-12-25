/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.DerivationsApart
import ComputationalPaths.Path.TypeTheory.DependentPath.ShapeModel

/-!
# With a universe the cells do not generate all paths between paths

In a calculus with a universe, `pack` and `unpack` go between the points of a type `A` and the
elements of its code, and both round trips have a step.  So `unpack (pack (unpack x))` computes to
`unpack x` in two ways: by `unpackPack` at `unpack x`, and by `packUnpack` at `x` below `unpack`.
No rule says that the two agree, and for paths between points of the base they don't.

* `Tm.packTurn A x`: the closed path from `unpack x` to itself that goes back by the first way and
  forth by the second.  `packLoop S v`: the same for the element `pack (refl v)`, moved to `refl v`.
* `Shaped.weight`: the value of a closed term in the model of `ShapeModel.lean`.
* `infinite_twoPath_of_universe`: **a calculus with a universe has infinitely many closed paths
  from `refl v` to itself**, for all relations.
* `not_cells_generate_of_universe`: over a 2-complex no derivation from the cells gives the path
  `packLoop S v`.

All this is for calculi without functions and without the rule that types with a code are sets.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement TwoComplex World

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-! ## The new path -/

section Terms

variable {A : Ty S} {x a : Tm S}

/-- The step `packUnpack` at `x`, below `unpack`: a path from `unpack (pack (unpack x))` to
`unpack x`. -/
def Tm.unpackEta (A : Ty S) (x : Tm S) : Tm S :=
  Tm.map A (.unpack A.wk.wk (.var 1)) (.pack A (.unpack A x)) x (.packUnpack A x)

/-- Back by the step `unpackPack` at `unpack x`, and forth by `packUnpack` at `x`. -/
def Tm.packTurn (A : Ty S) (x : Tm S) : Tm S :=
  let y := .unpack A x
  let z := .unpack A (.pack A y)
  Tm.trans A y z y (Tm.symm A z y (.unpackPack A y)) (Tm.unpackEta A x)

/-- The same loop at a point `a` of `A`, for the element `pack a`. -/
def Tm.packLoop (A : Ty S) (a : Tm S) : Tm S :=
  let y := .unpack A (.pack A a)
  Tm.trans A a y a (Tm.symm A y a (.unpackPack A a))
    (Tm.trans A y y a (Tm.packTurn A (.pack A a)) (.unpackPack A a))

variable {Δ : World S R} (hU : S.Universe) (hc : A.HasCode) (hA : Derivable R (ty Δ.ctx A))
include hU hc hA

theorem World.Has.unpackEta (hx : Δ.Has x (.el (.code A))) : Δ.Has (Tm.unpackEta A x)
    (.id A (.unpack A (.pack A (.unpack A x))) (.unpack A x)) := by
  have hE : Derivable R (ty Δ.ctx (.el (.code A))) := .el hU (.code hU hc hA)
  have hΔ := Δ.ok.cons hE
  have := World.Has.ap₁ (hY := hE) hA (k := .unpack A.wk (.var 0))
    (.unpack hU (hc.ren _) (hA.wk_ty hΔ) (.var hΔ .zero)) (Derivable.packUnpack hU hc hA hx)
  simp only [Exp.subst, Exp.wk_inst, cons_zero] at this
  exact this

theorem World.Has.packTurn (hx : Δ.Has x (.el (.code A))) :
    Δ.Has (Tm.packTurn A x) (.id A (.unpack A x) (.unpack A x)) := by
  have hu : Δ.Has (.unpack A x) A := .unpack hU hc hA hx
  have k : Δ.Has (.unpackPack A (.unpack A x)) _ := .unpackPack hU hc hA hu
  exact k.symm₂.trans₂ (.unpackEta hU hc hA hx)

theorem World.Has.packLoop (ha : Δ.Has a A) : Δ.Has (Tm.packLoop A a) (.id A a a) := by
  have k : Δ.Has (.unpackPack A a) _ := .unpackPack hU hc hA ha
  exact k.symm₂.trans₂ ((World.Has.packTurn hU hc hA (.pack hU hc hA ha)).trans₂ k)

end Terms

/-- **The new path from `refl v` to itself.** -/
abbrev packLoop (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.packLoop (Coef.pathTy S v v) (.refl (.vertex v))

theorem packLoop_ok (hU : S.Universe) (v : G.Vertex) :
    IsPath₂ R (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v)) (packLoop S v) := by
  have hb := Derivable.base (R := R) (S := S) .nil
  have hv := Derivable.vertex (R := R) (S := S) v .nil
  exact World.Has.packLoop (Δ := .empty S R) hU (A := Coef.pathTy S v v) trivial
    (.id hb hv hv) (.refl hb hv)

/-! ## Values in the model with shapes -/

namespace Shaped

variable {K : Type u} [AddCommGroup K] (w : K)

/-- The weight of a closed term, if the step `packUnpack` weighs `w`. -/
def weight (t : Tm S) : K := val w t 0 (1, 0) fun _ => false

theorem val_map_eq (X : Ty S) (t a b p : Tm S) (σ : Shapes K) (γ : Chain.Env K) :
    val w (Tm.map X t a b p) σ γ = val w t (cons 0 (cons (shape w b σ) σ))
      (Chain.push 0 (Chain.push (val w p σ γ) 0)) := by
  rw [Tm.map, val_J, eval_id, val_wk, val_wk]
  change 0 + (_ - val w _ _ 0 - eval w X.wk.wk _ _ 0) = _
  rw [map_zero, map_zero, sub_zero, sub_zero, zero_add]

/-- The new path has the weight `w`. -/
theorem weight_packLoop (v : G.Vertex) : weight w (packLoop S v) = w := by
  have h : val w (packLoop S v) 0 (1, 0) = val w (Tm.unpackEta (Coef.pathTy S v v)
      (.pack (Coef.pathTy S v v) (.refl (.vertex v)))) 0 (1, 0) := by
    rw [packLoop, Tm.packLoop, val_trans, val_symm, val_trans, Tm.packTurn, val_trans, val_symm]
    change -0 + (-0 + _ + 0) = _
    simp only [neg_zero, zero_add, add_zero]
  rw [weight, h, Tm.unpackEta, val_map_eq]
  exact one_zsmul w

theorem weight_trans (A : Ty S) (a b c p q : Tm S) :
    weight w (Tm.trans A a b c p q) = weight w p + weight w q :=
  congrFun (val_trans A a b c p q _ _) _

theorem weight_symm (A : Ty S) (a b p : Tm S) : weight w (Tm.symm A a b p) = - weight w p :=
  congrFun (val_symm A a b p _ _) _

/-- **Connected paths between paths have the same weight.** -/
theorem weight_eq (hF : ¬ S.Functions) (hT : ¬ S.Sets) {a b p q s t : Tm S}
    (h : Same₂ R a b p q s t) : weight w s = weight w t := by
  obtain ⟨r, hr⟩ := h
  have e := ((hr.shaped hF hT w).2 (σ := 0) trivial).2 (1, 0)
  rw [eval_id, eval_id, eval_id] at e
  change _ - _ - (val w q 0 0 - val w p 0 0 - (val w b 0 0 - val w a 0 0 - 0)) = val w r 0 0 at e
  simp only [map_zero, sub_zero] at e
  exact (sub_eq_zero.1 (congrFun e fun _ => false)).symm

/-- A term applied to a path with the value zero has the value zero. -/
theorem val_map_zero {X : Ty S} {t a b p : Tm S} {σ : Shapes K} {γ : Chain.Env K}
    (h : val w p σ γ = 0) : val w (Tm.map X t a b p) σ γ = 0 := by
  rw [val_map_eq, h, Chain.push_zero, Chain.push_zero, map_zero]

/-- The terms of the groupoid laws have the value zero. -/
theorem val_lawTerm {a b : G.Vertex} {p q : BasePath G a b} (s : Law p q) (σ : Shapes K)
    (γ : Chain.Env K) : val w (lawTerm S s) σ γ = 0 := by
  induction s with
  | rfl p => rfl
  | sym _ ih => rw [lawTerm, val_symm, ih, neg_zero]
  | tr _ _ ih ih' => rw [lawTerm, val_trans, ih, ih', add_zero]
  | symm_congr _ ih => exact val_map_zero w ih
  | trans_congr _ _ ih ih' =>
      rw [lawTerm, val_trans]
      exact (congrArg₂ _ (val_map_zero w ih) (val_map_zero w ih')).trans (add_zero _)
  | assoc p q r =>
      refine (val_J_zero (val_quote r σ γ)).trans ?_
      rw [Tm.assocRefl, val_trans, val_symm]
      rw [Tm.compL, Tm.ap, val_map_zero w (show val w (Tm.runit _ _ _ _) σ γ = 0 from rfl),
        neg_zero]
      exact add_zero _
  | refl_trans p => exact val_J_zero (val_quote p σ γ)
  | trans_refl p => rfl
  | trans_symm p =>
      refine (val_J_zero (val_quote p σ γ)).trans ?_
      rw [Tm.rinvRefl, val_trans]
      exact (congrArg₂ _ (val_map_zero w rfl) rfl).trans (add_zero _)
  | symm_trans p =>
      refine (val_J_zero (val_quote p σ γ)).trans ?_
      rw [Tm.linvRefl, val_trans]
      exact add_zero _

/-- So do the terms of derivations. -/
theorem val_derivTerm {X : TwoComplex.{u}} {S : Families.{u} X.graph} {a b : X.graph.Vertex}
    {p q : BasePath X.graph a b} (d : Deriv X p q) (σ : Shapes K) (γ : Chain.Env K) :
    val w (derivTerm S d) σ γ = 0 := by
  induction d with
  | law s => exact val_lawTerm w _ _ _
  | cell c => rfl
  | symm d ih => rw [derivTerm, val_symm, ih, neg_zero]
  | trans d d' ih ih' => rw [derivTerm, val_trans, ih, ih', add_zero]
  | hcomp d d' ih ih' =>
      rw [derivTerm, val_trans, val_map_zero w ih, val_map_zero w ih', add_zero]
  | inv d ih => exact val_map_zero w ih

end Shaped

/-! ## Conclusions -/

/-- For each integer `n` there is a closed path from `refl v` to itself with the weight `n • w`. -/
theorem exists_packLoop (hU : S.Universe) (R : Relations G) (v : G.Vertex) (n : ℤ) : ∃ t : Tm S,
    IsPath₂ R (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v)) t ∧
      ∀ {K : Type u} [AddCommGroup K] (w : K), Shaped.weight w t = n • w := by
  have hp := packLoop_ok (R := R) hU v
  have hr : Derivable R (tm [] (.refl (.vertex v)) (Coef.pathTy S v v)) := hp.regular.2.id_inv.2.1
  have hL := hr.regular.2
  induction n with
  | zero => exact ⟨.refl _, .refl hL hr, fun w => (zero_zsmul _).symm⟩
  | succ n ih =>
      obtain ⟨s, hs, e⟩ := ih
      exact ⟨_, .trans .nil hL hr hr hr hs hp, fun w => by
        rw [Shaped.weight_trans, e, Shaped.weight_packLoop, add_zsmul, one_zsmul]⟩
  | pred n ih =>
      obtain ⟨s, hs, e⟩ := ih
      exact ⟨_, .trans .nil hL hr hr hr hs (.symm .nil hL hr hr hp), fun w => by
        rw [Shaped.weight_trans, e, Shaped.weight_symm, Shaped.weight_packLoop, sub_zsmul,
          one_zsmul]⟩

/-- **With a universe there are infinitely many closed paths from `refl v` to itself**, for all
relations, also when there are none.  They are different up to connection. -/
theorem infinite_twoPath_of_universe (hU : S.Universe) (hF : ¬ S.Functions) (hT : ¬ S.Sets)
    (R : Relations G) (v : G.Vertex) : Infinite (TwoPath S R (.refl v) (.refl v)) := by
  let f : TwoPath S R (.refl v) (.refl v) → ULift.{u} ℤ :=
    Quotient.lift (fun t => Shaped.weight ⟨1⟩ t.1) fun _ _ h => Shaped.weight_eq _ hF hT h
  refine Infinite.of_surjective (fun t => (f t).down) fun n => ?_
  obtain ⟨t, ht, e⟩ := exists_packLoop hU R v n
  refine ⟨.mk t ht, ?_⟩
  change (Shaped.weight (⟨1⟩ : ULift.{u} ℤ) t).down = n
  rw [e]
  change (n • (⟨1⟩ : ULift.{u} ℤ)).down = n
  simp

/-- **With a universe the cells do not generate all paths between paths.**  No derivation from the
cells gives the path `packLoop S v` from `refl v` to itself. -/
theorem not_cells_generate_of_universe {X : TwoComplex.{u}} {S : Families.{u} X.graph}
    (hF : ¬ S.Functions) (hT : ¬ S.Sets) (v : X.graph.Vertex) (d : Deriv X (.refl v) (.refl v)) :
    ¬ Same₂ X.rel (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v))
      (derivTerm S d) (packLoop S v) := fun h => by
  have e₁ := Shaped.weight_eq (⟨1⟩ : ULift.{u} ℤ) hF hT h
  rw [Shaped.weight_packLoop] at e₁
  have e₀ : Shaped.weight (⟨1⟩ : ULift.{u} ℤ) (derivTerm S d) = 0 :=
    congrFun (Shaped.val_derivTerm _ d _ _) _
  exact one_ne_zero (congrArg ULift.down (e₁.symm.trans e₀))

end ComputationalPaths.DependentPath
