/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Conservative

/-!
# The calculus has new loops

`Conservative.lean` proves that the calculus merges no base paths.  This file
answers the converse question, and the answer is no: not every closed path between
two vertices is connected to a base path.

The term `fst (pair (fst s) (snd s))` computes to `fst s` in two ways.  The first
is the step `fstBeta B (fst s) (snd s)`.  The second applies `fst` to the step
`pairEta A B s`, from the pair of the projections of `s` to `s`.  No rule relates the
two, so together they are a loop at `fst s`.  For a pair of vertices this gives a
closed loop at a vertex.

* `etaLoop v`: this loop at the vertex `v`, and `Derivable.etaLoop` for its type.
* `Model.twist`: every model has a twisted version, where the base has one more
  loop at each point.  The new loops commute with everything, and the eta step for
  pairs of base points is read as a power of the generating one.  So is extensionality,
  which `Functions.lean` uses.
* `etaLoop_not_connected`: `etaLoop v` is not connected to any base path.  This
  holds for every graph, relations and families, also with no edges at all.
* `triangle_not_connected`: the two computations are not connected.

`TypedPath` has the rule `pair_triangle` for this, and `Independence.lean` shows
there that it does not follow from the other rules.  Here the rule is
`Derivable.triangle`, for families with `Triangle`, so the results of this file are
about families without it.  `NoNewLoops.lean` proves that with this rule, and without
dependent functions, every closed path between vertices is a base path.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-! ## The loop -/

/-- The first projection of a path `p` from `s` to `t` in `Σ A B`, by path
induction. -/
def Tm.mapFst (A : Ty S) (s t p : Tm S) : Tm S :=
  .J (.id A.wk.wk (.fst s.wk.wk) (.fst (.var 1))) s (.refl (.fst s)) t p

theorem Derivable.mapFst {Γ : Ctx S} {A B : Ty S} {s t p : Tm S} (hΓ : Derivable R (ctx Γ))
    (hA : Derivable R (ty Γ A)) (hB : Derivable R (ty (A :: Γ) B))
    (hs : Derivable R (tm Γ s (.sig A B))) (ht : Derivable R (tm Γ t (.sig A B)))
    (hp : Derivable R (tm Γ p (.id (.sig A B) s t))) :
    Derivable R (tm Γ (Tm.mapFst A s t p) (.id A (.fst s) (.fst t))) := by
  have hS := Derivable.sig hA hB
  have hA' := Derivable.wk₂_ty hΓ hS hs hA
  have hB' := Derivable.wkUnder (.pathCtx hΓ hS hs) (hA.wk_ty (hΓ.cons hS))
    (.wkUnder (hΓ.cons hS) hA hB)
  have := Derivable.J hS hs ht hp
    (.id hA' (.fst hA' hB' (.wk₂_tm hΓ hS hs hs)) (.fst hA' hB' (.endVar hΓ hS hs)))
    (d := .refl (.fst s)) (by simpa [Exp.subst] using .refl hA (.fst hA hB hs))
  simpa [Exp.subst, Tm.mapFst] using this

/-- The first way to compute `fst (eta s)`, by the eta step of `s`. -/
abbrev Tm.fstEta (A B : Ty S) (s : Tm S) : Tm S := Tm.mapFst A (Tm.eta B s) s (.pairEta A B s)

/-- The pair of a point with itself. -/
abbrev Tm.diag (x : Tm S) : Tm S := .pair .base x x

/-- The loop at `fst (diag x)` that goes back by one computation and forward by the
other. -/
abbrev Tm.etaTurn (x : Tm S) : Tm S :=
  Tm.trans .base (.fst x.diag) (.fst (Tm.eta .base x.diag)) (.fst x.diag)
    (Tm.symm .base (.fst (Tm.eta .base x.diag)) (.fst x.diag)
      (.fstBeta .base (.fst x.diag) (.snd x.diag)))
    (Tm.fstEta .base .base x.diag)

/-- The same loop, moved to the point `x` along the step from `fst (diag x)`. -/
def Tm.etaLoop (x : Tm S) : Tm S :=
  Tm.trans .base x (.fst x.diag) x
    (Tm.symm .base (.fst x.diag) x (.fstBeta .base x x))
    (Tm.trans .base (.fst x.diag) (.fst x.diag) x x.etaTurn (.fstBeta .base x x))

/-- The pair of a vertex with itself. -/
abbrev diag (S : Families.{u} G) (v : G.Vertex) : Tm S := .diag (.vertex v)

/-- The loop at a vertex that goes back by one computation and forward by the other. -/
def etaLoop (S : Families.{u} G) (v : G.Vertex) : Tm S := .etaLoop (.vertex v)

section Typing

variable {Γ : Ctx S} (hΓ : Derivable R (ctx Γ)) {x : Tm S} (hx : Derivable R (tm Γ x .base))
include hΓ

private theorem base_wk : Derivable R (ty (.base :: Γ) .base) := .base (hΓ.cons (.base hΓ))

include hx

private theorem diag_typed : Derivable R (tm Γ x.diag (.sig .base .base)) :=
  .pair (.base hΓ) (base_wk hΓ) hx hx

private theorem fst_diag_typed : Derivable R (tm Γ (.fst x.diag) .base) :=
  .fst (.base hΓ) (base_wk hΓ) (diag_typed hΓ hx)

private theorem snd_diag_typed : Derivable R (tm Γ (.snd x.diag) .base) :=
  .snd (.base hΓ) (base_wk hΓ) (diag_typed hΓ hx)

private theorem eta_diag_typed : Derivable R (tm Γ (Tm.eta .base x.diag) (.sig .base .base)) :=
  .pair (.base hΓ) (base_wk hΓ) (fst_diag_typed hΓ hx) (snd_diag_typed hΓ hx)

private theorem beta_eta_typed :
    Derivable R (tm Γ (.fstBeta .base (.fst x.diag) (.snd x.diag))
    (.id .base (.fst (Tm.eta .base x.diag)) (.fst x.diag))) :=
  .fstBeta (.base hΓ) (base_wk hΓ) (fst_diag_typed hΓ hx) (snd_diag_typed hΓ hx)

private theorem fstEta_typed : Derivable R (tm Γ (Tm.fstEta .base .base x.diag)
    (.id .base (.fst (Tm.eta .base x.diag)) (.fst x.diag))) :=
  .mapFst hΓ (.base hΓ) (base_wk hΓ) (eta_diag_typed hΓ hx) (diag_typed hΓ hx)
    (.pairEta (.base hΓ) (base_wk hΓ) (diag_typed hΓ hx))

/-- `Tm.etaLoop x` is a loop at `x`, for every point `x` of the base. -/
theorem Derivable.etaLoopAt : Derivable R (tm Γ x.etaLoop (.id .base x x)) := by
  have hb := Derivable.base (S := S) hΓ
  have hf := fst_diag_typed hΓ hx
  have he := Derivable.fst hb (base_wk hΓ) (eta_diag_typed hΓ hx)
  have hk := Derivable.fstBeta hb (base_wk hΓ) hx hx
  exact .trans hΓ hb hx hf hx (.symm hΓ hb hf hx hk) (.trans hΓ hb hf hf hx
    (.trans hΓ hb hf he hf (.symm hΓ hb he hf (beta_eta_typed hΓ hx)) (fstEta_typed hΓ hx)) hk)

omit hx in
/-- `etaLoop v` is a loop at `v`, in every context. -/
theorem Derivable.etaLoop (v : G.Vertex) :
    Derivable R (tm Γ (etaLoop S v) (.id .base (.vertex v) (.vertex v))) :=
  .etaLoopAt hΓ (.vertex v hΓ)

end Typing

/-! ## The twisted model -/

/-- A groupoid with a new loop at each point.  The new loops commute with every
arrow, and an integer counts them. -/
def twistGpd (B : Gpd.{u}) : Gpd.{u} where
  Ob := B.Ob
  Ar := B.Ar × Int
  src p := B.src p.1
  tgt p := B.tgt p.1
  one x := (B.one x, 0)
  inv p := (B.inv p.1, -p.2)
  mul p q h := (B.mul p.1 q.1 h, p.2 + q.2)
  src_one := B.src_one
  tgt_one := B.tgt_one
  src_inv p := B.src_inv p.1
  tgt_inv p := B.tgt_inv p.1
  src_mul p q := B.src_mul p.1 q.1
  tgt_mul p q := B.tgt_mul p.1 q.1
  one_mul x p h := Prod.ext (B.one_mul x p.1 h) (Int.zero_add _)
  mul_one p x h := Prod.ext (B.mul_one p.1 x h) (Int.add_zero _)
  mul_inv p h := Prod.ext (B.mul_inv p.1 h) (Int.add_right_neg _)
  inv_mul p h := Prod.ext (B.inv_mul p.1 h) (Int.add_left_neg _)
  assoc p q r h h' k k' := Prod.ext (B.assoc p.1 q.1 r.1 h h' k k') (Int.add_assoc _ _ _)

/-- The twisted version of a model.  The new loops act trivially on families.  The
eta step for pairs of base points turns `m` times, which has to be zero if the calculus
has the triangle rule.  Extensionality adds `n` turns to each path in the base, which has
to be zero if the values of its paths compute. -/
def Model.twist (M : Model S) (m n : Int) (hm : S.Triangle → m = 0)
    (hn : S.ExtBeta ∨ S.ExtRefl → n = 0) : Model S where
  B := twistGpd M.B
  vertex := M.vertex
  edge e := (M.edge e, 0)
  src_edge := M.src_edge
  tgt_edge := M.tgt_edge
  El := M.El
  Fib := M.Fib
  act p := M.act p.1
  act_fib := M.act_fib
  act_one := M.act_one
  act_mul := M.act_mul
  pt := M.pt
  pt_fib := M.pt_fib
  act_pt := M.act_pt
  turn v := (M.B.one v, m)
  src_turn := M.B.src_one
  tgt_turn := M.B.tgt_one
  turn_natural _ := Prod.ext ((M.B.one_mul _ _ _).trans (M.B.mul_one _ _ _).symm)
    (Int.add_comm _ _)
  turn_eq h v := congrArg (Prod.mk (M.B.one v)) (hm h)
  bend v := (M.B.one v, n)
  src_bend := M.B.src_one
  tgt_bend := M.B.tgt_one
  bend_natural _ := Prod.ext ((M.B.one_mul _ _ _).trans (M.B.mul_one _ _ _).symm)
    (Int.add_comm _ _)
  bend_eq h v := congrArg (Prod.mk (M.B.one v)) (hn h)

section Twist

variable (M : Model S) {m n : Int} (hm : S.Triangle → m = 0)
  (hn : S.ExtBeta ∨ S.ExtRefl → n = 0)

/-- Base paths have no new loops. -/
theorem Model.twist_arrow {v w : G.Vertex} (p : BasePath G v w) :
    (M.twist m n hm hn).arrow p = (M.arrow p, 0) := by
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => exact congrArg (twistGpd M.B).inv ih
  | trans p q ih ih' =>
      exact Gpd.mul_congr (twistGpd M.B) ih ih' _
        ((M.tgt_arrow p).trans (M.src_arrow q).symm)

variable {M} in
theorem Model.Validates.twist (h : M.Validates R) : (M.twist m n hm hn).Validates R :=
  fun v w p q r => by rw [M.twist_arrow, M.twist_arrow, h v w p q r]

/-- The `k`-fold new loop at the point `x`. -/
abbrev Model.turns (x : M.B.Ob) (k : Int) : (M.twist m n hm hn).B.Ar := (M.B.one x, k)

variable {x : M.B.Ob} {a b c p q : Tm S}

theorem eval_symm_turns (ha : eval (M.twist m n hm hn) a = .const (.ob x))
    (hb : eval (M.twist m n hm hn) b = .const (.ob x))
    (hp : eval (M.twist m n hm hn) p = .arrow (M.turns hm hn x 0)) :
    eval (M.twist m n hm hn) (Tm.symm .base a b p) = .arrow (M.turns hm hn x 0) := by
  have hs : (M.twist m n hm hn).B.src (M.turns hm hn x 0) = x := M.B.src_one x
  have ht : (M.twist m n hm hn).B.tgt (M.turns hm hn x 0) = x := M.B.tgt_one x
  refine (eval_symm_base (ha.trans (by rw [hs])) (hb.trans (by rw [ht])) hp).trans
    (congrArg SemTm.arrow ?_)
  exact (Gpd.eq_inv_of_mul _ (x := x) (ht.trans hs.symm)
    ((M.twist m n hm hn).B.one_mul _ _ (ht.trans hs.symm))).symm

/-- Composition adds the numbers of turns. -/
theorem eval_trans_turns {k l : Int} (ha : eval (M.twist m n hm hn) a = .const (.ob x))
    (hb : eval (M.twist m n hm hn) b = .const (.ob x))
    (hc : eval (M.twist m n hm hn) c = .const (.ob x))
    (hp : eval (M.twist m n hm hn) p = .arrow (M.turns hm hn x k))
    (hq : eval (M.twist m n hm hn) q = .arrow (M.turns hm hn x l)) :
    eval (M.twist m n hm hn) (Tm.trans .base a b c p q) = .arrow (M.turns hm hn x (k + l)) := by
  have hs : ∀ k, (M.twist m n hm hn).B.src (M.turns hm hn x k) = x := fun _ => M.B.src_one x
  have ht : ∀ k, (M.twist m n hm hn).B.tgt (M.turns hm hn x k) = x := fun _ => M.B.tgt_one x
  exact (eval_trans_base ((ht k).trans (hs l).symm) (ha.trans (by rw [hs])) (hb.trans (by rw [hs]))
    (hc.trans (by rw [ht])) hp hq).trans
      (congrArg SemTm.arrow (Prod.ext (M.B.one_mul _ _ _) rfl))

variable {M} in
/-- Loops that are connected turn the same number of times. -/
theorem Connected.turns_eq (hM : M.Validates R) {v : G.Vertex}
    (ha : eval (M.twist m n hm hn) a = .const (.ob (M.vertex v)))
    (hb : eval (M.twist m n hm hn) b = .const (.ob (M.vertex v)))
    {r s : (M.twist m n hm hn).B.Ar} (hp : eval (M.twist m n hm hn) p = .arrow r)
    (hq : eval (M.twist m n hm hn) q = .arrow s) (h : Connected R [] (.id .base a b) p q) :
    r = s := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨z, _, e⟩ := ht.closed_point (hM.twist hm hn)
  have ga : GoodTm (.nil _) (.base _) (eval (M.twist m n hm hn) a) := by rw [ha]; exact .vertex v
  have gb : GoodTm (.nil _) (.base _) (eval (M.twist m n hm hn) b) := by rw [hb]; exact .vertex v
  have e := GoodTy.path_eq .nil .base ga gb _root_.rfl e
  exact Ar.ar_inj (Ar.toPt_inj ((congrArg (fun t : SemTm _ => t.obj (.nil _)) hp).symm.trans
    (e.trans (congrArg (fun t : SemTm _ => t.obj (.nil _)) hq))))

end Twist

/-! ## The loop is new -/

section Value

variable (M : Model S) (hS : S.Triangle → (1 : Int) = 0)
  (hE : S.ExtBeta ∨ S.ExtRefl → (0 : Int) = 0)

/-- The step `fstBeta` denotes no turn, and the first projection of the eta step
denotes one. -/
private theorem eval_fstEta (v : G.Vertex) :
    eval (M.twist 1 0 hS hE) (Tm.fstEta .base .base (diag S v)) =
      .arrow (M.turns hS hE (M.vertex v) 1) := by
  let x := M.vertex v
  have hs := (M.twist 1 0 hS hE).B.src_one x
  have ht := (M.twist 1 0 hS hE).B.tgt_one x
  have k := Arrow.base_one (M := M.twist 1 0 hS hE) x
  change SemTm.J (.id (.base _) (.fst (eval (M.twist 1 0 hS hE) (Tm.eta .base (diag S v)).wk.wk))
    (.fst (.var _ 1))) _ _ _ _ = _
  rw [eval_wk_tm, eval_wk_tm]
  refine J_base (q := M.turns hS hE x 0) (q' := M.turns hS hE x 1) (s := M.turns hS hE x 0)
    (fun γ => k.symm) (fun γ => ?_) (fun γ => rfl) rfl (ht.trans hs.symm) (ht.trans hs.symm) rfl
    rfl (fun g => ?_) fun g => ?_
  · exact Arrow.ext (congrArg Pt.ob hs).symm (congrArg Pt.ob ht).symm rfl
  · exact congrArg (fun x => Arrow.one (Pt.ob x)) hs.symm
  · exact congrArg (fun x => Arrow.one (Pt.ob x)) ht.symm

private theorem eval_etaLoop (v : G.Vertex) :
    eval (M.twist 1 0 hS hE) (etaLoop S v) = .arrow (M.turns hS hE (M.vertex v) 1) :=
  eval_trans_turns M hS hE (k := 0) (l := 1) rfl rfl rfl (eval_symm_turns M hS hE rfl rfl rfl)
    (eval_trans_turns M hS hE (k := 1) (l := 0) rfl rfl rfl
      (eval_trans_turns M hS hE (k := 0) (l := 1) rfl rfl rfl (eval_symm_turns M hS hE rfl rfl rfl)
        (eval_fstEta M hS hE v)) rfl)

end Value

/-- **There are new loops.**  At every vertex `v` the closed loop `etaLoop v` is not
connected to any base path.  There is no other condition on the graph, the relations
or the families. -/
theorem etaLoop_not_connected (hS : ¬ S.Triangle) (v : G.Vertex) (p : BasePath G v v) :
    ¬ Connected R [] (.id .base (.vertex v) (.vertex v)) (etaLoop S v) (quote S p) := by
  intro h
  have e := h.turns_eq (absurd · hS) (fun _ => rfl) (M := presentedModel S R)
    presentedModel_validates rfl rfl
    (eval_etaLoop _ _ _ v) (eval_quote p)
  rw [Model.twist_arrow] at e
  exact Int.one_ne_zero (congrArg Prod.snd e)

/-- So the statement "every closed path between vertices is connected to a base
path" fails over every graph with a vertex. -/
theorem exists_new_loop (hS : ¬ S.Triangle) (v : G.Vertex) : ∃ t : Tm S,
    Derivable R (tm [] t (.id .base (.vertex v) (.vertex v))) ∧
      ∀ p : BasePath G v v, ¬ Connected R [] (.id .base (.vertex v) (.vertex v)) t (quote S p) :=
  ⟨etaLoop S v, .etaLoop .nil v, etaLoop_not_connected hS v⟩

/-- **The triangle for pairs is not derivable.**  The two computations of
`fst (eta s)` to `fst s` are not connected, for `s` a pair of vertices. -/
theorem triangle_not_connected (hS : ¬ S.Triangle) (v : G.Vertex) :
    ¬ Connected R [] (.id .base (.fst (Tm.eta .base (diag S v))) (.fst (diag S v)))
      (Tm.fstEta .base .base (diag S v)) (.fstBeta .base (.fst (diag S v)) (.snd (diag S v))) := by
  intro h
  have e := h.turns_eq (absurd · hS) (fun _ => rfl) (M := presentedModel S R)
    presentedModel_validates rfl rfl
    (eval_fstEta _ _ _ v) (s := (presentedModel S R).turns _ _ v 0) rfl
  exact Int.one_ne_zero (congrArg Prod.snd e)

end ComputationalPaths.DependentPath
