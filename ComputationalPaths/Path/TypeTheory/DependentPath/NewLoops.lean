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
is the step `fstBeta (fst s) (snd s)`.  The second applies `fst` to the step
`pairEta s`, from the pair of the projections of `s` to `s`.  No rule relates the
two, so together they are a loop at `fst s`.  For a pair of vertices this gives a
closed loop at a vertex.

* `etaLoop v`: this loop at the vertex `v`, and `Derivable.etaLoop` for its type.
* `Model.twist`: every model has a twisted version, where the base has one more
  loop at each point.  The new loops commute with everything, and the eta step for
  pairs of base points is read as the generating one.
* `etaLoop_not_connected`: `etaLoop v` is not connected to any base path.  This
  holds for every graph, relations and families, also with no edges at all.
* `triangle_not_connected`: the two computations are not connected.

`TypedPath` has the rule `pair_triangle` for this, and `Independence.lean` shows
there that it does not follow from the other rules.  Here the rule is
`Derivable.triangle`, for families with `Triangle`, so the results of this file are
about families without it.  `NoNewLoops.lean` proves that with this rule every closed
path between vertices is a base path.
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
abbrev Tm.fstEta (A B : Ty S) (s : Tm S) : Tm S := Tm.mapFst A (Tm.eta B s) s (.pairEta s)

/-- The pair of a vertex with itself. -/
abbrev diag (S : Families.{u} G) (v : G.Vertex) : Tm S := .pair .base (.vertex v) (.vertex v)

/-- The loop at `fst (diag v)` that goes back by one computation and forward by the
other. -/
abbrev etaTurn (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.trans .base (.fst (diag S v)) (.fst (Tm.eta .base (diag S v))) (.fst (diag S v))
    (Tm.symm .base (.fst (Tm.eta .base (diag S v))) (.fst (diag S v))
      (.fstBeta (.fst (diag S v)) (.snd (diag S v))))
    (Tm.fstEta .base .base (diag S v))

/-- The same loop, moved to the vertex `v` along the step from `fst (diag v)`. -/
def etaLoop (S : Families.{u} G) (v : G.Vertex) : Tm S :=
  Tm.trans .base (.vertex v) (.fst (diag S v)) (.vertex v)
    (Tm.symm .base (.fst (diag S v)) (.vertex v) (.fstBeta (.vertex v) (.vertex v)))
    (Tm.trans .base (.fst (diag S v)) (.fst (diag S v)) (.vertex v) (etaTurn S v)
      (.fstBeta (.vertex v) (.vertex v)))

section Typing

variable {Γ : Ctx S} (hΓ : Derivable R (ctx Γ)) (v : G.Vertex)
include hΓ

private theorem base_wk : Derivable R (ty (.base :: Γ) .base) := .base (hΓ.cons (.base hΓ))

private theorem diag_typed : Derivable R (tm Γ (diag S v) (.sig .base .base)) :=
  .pair (.base hΓ) (base_wk hΓ) (.vertex v hΓ) (.vertex v hΓ)

private theorem fst_diag_typed : Derivable R (tm Γ (.fst (diag S v)) .base) :=
  .fst (.base hΓ) (base_wk hΓ) (diag_typed hΓ v)

private theorem snd_diag_typed : Derivable R (tm Γ (.snd (diag S v)) .base) :=
  .snd (.base hΓ) (base_wk hΓ) (diag_typed hΓ v)

private theorem eta_diag_typed : Derivable R (tm Γ (Tm.eta .base (diag S v)) (.sig .base .base)) :=
  .pair (.base hΓ) (base_wk hΓ) (fst_diag_typed hΓ v) (snd_diag_typed hΓ v)

private theorem beta_eta_typed : Derivable R (tm Γ (.fstBeta (.fst (diag S v)) (.snd (diag S v)))
    (.id .base (.fst (Tm.eta .base (diag S v))) (.fst (diag S v)))) :=
  .fstBeta (.base hΓ) (base_wk hΓ) (fst_diag_typed hΓ v) (snd_diag_typed hΓ v)

private theorem fstEta_typed : Derivable R (tm Γ (Tm.fstEta .base .base (diag S v))
    (.id .base (.fst (Tm.eta .base (diag S v))) (.fst (diag S v)))) :=
  .mapFst hΓ (.base hΓ) (base_wk hΓ) (eta_diag_typed hΓ v) (diag_typed hΓ v)
    (.pairEta (.base hΓ) (base_wk hΓ) (diag_typed hΓ v))

/-- `etaLoop v` is a loop at `v`, in every context. -/
theorem Derivable.etaLoop :
    Derivable R (tm Γ (etaLoop S v) (.id .base (.vertex v) (.vertex v))) := by
  have hb := Derivable.base (S := S) hΓ
  have hf := fst_diag_typed hΓ v
  have he := Derivable.fst hb (base_wk hΓ) (eta_diag_typed hΓ v)
  have hv := Derivable.vertex v hΓ
  have hk := Derivable.fstBeta hb (base_wk hΓ) hv hv
  exact .trans hΓ hb hv hf hv (.symm hΓ hb hf hv hk) (.trans hΓ hb hf hf hv
    (.trans hΓ hb hf he hf (.symm hΓ hb he hf (beta_eta_typed hΓ v)) (fstEta_typed hΓ v)) hk)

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

/-- The twisted version of a model.  The new loops act trivially on families, and
the eta step for pairs of base points turns once. -/
def Model.twist (M : Model S) (hS : ¬ S.Triangle) : Model S where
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
  turn v := (M.B.one v, 1)
  src_turn := M.B.src_one
  tgt_turn := M.B.tgt_one
  turn_natural _ := Prod.ext ((M.B.one_mul _ _ _).trans (M.B.mul_one _ _ _).symm)
    (Int.add_comm _ _)
  turn_eq h := absurd h hS

/-- Base paths have no new loops. -/
theorem Model.twist_arrow (M : Model S) (hS : ¬ S.Triangle) {v w : G.Vertex} (p : BasePath G v w) :
    (M.twist hS).arrow p = (M.arrow p, 0) := by
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => exact congrArg (twistGpd M.B).inv ih
  | trans p q ih ih' =>
      exact Gpd.mul_congr (twistGpd M.B) ih ih' _
        ((M.tgt_arrow p).trans (M.src_arrow q).symm)

theorem Model.Validates.twist {M : Model S} (h : M.Validates R) (hS : ¬ S.Triangle) :
    (M.twist hS).Validates R :=
  fun v w p q r => by rw [M.twist_arrow hS, M.twist_arrow hS, h v w p q r]

/-! ## The loop is new -/

section Value

variable (M : Model S) (hS : ¬ S.Triangle)

/-- The `n`-fold new loop at the point `x`. -/
private abbrev turns (x : M.B.Ob) (n : Int) : Val (M.twist hS) := .ar (M.B.one x, n)

private theorem turns_mul (x : M.B.Ob) (m n : Int) :
    (turns M hS x m).mul (turns M hS x n) = turns M hS x (m + n) :=
  (Val.mul_ar (M := M.twist hS) (p := (M.B.one x, m)) (q := (M.B.one x, n))
    ((M.B.tgt_one x).trans (M.B.src_one x).symm)).trans
    (congrArg Val.ar (Prod.ext (M.B.one_mul _ _ _) rfl))

private theorem turns_inv (x : M.B.Ob) (n : Int) : (turns M hS x n).inv = turns M hS x (-n) := by
  have h := Val.inv_one (M := M) (.ob x)
  injection h with h
  exact congrArg Val.ar (Prod.ext h rfl)

/-- The step `fstBeta` denotes no turn, and the first projection of the eta step
denotes one. -/
private theorem eval_fstEta (v : G.Vertex) (γ : Env (M.twist hS)) :
    (eval (M.twist hS) (Tm.fstEta .base .base (diag S v)) γ).obj = turns M hS (M.vertex v) 1 := by
  change (turns M hS (M.vertex v) 0).inv.mul
    ((turns M hS (M.vertex v) 0).mul (turns M hS (M.vertex v) 1)) = _
  simp only [turns_inv, turns_mul]; rfl

private theorem eval_etaLoop (v : G.Vertex) (γ : Env (M.twist hS)) :
    (eval (M.twist hS) (etaLoop S v) γ).obj = turns M hS (M.vertex v) 1 := by
  have h := eval_fstEta M hS v γ
  let O := turns M hS (M.vertex v) 0
  change O.inv.mul ((O.inv.mul (O.mul O)).mul (O.inv.mul ((O.inv.mul ((O.inv.mul (O.mul O)).mul
    (eval (M.twist hS) (Tm.fstEta .base .base (diag S v)) γ).obj)).mul O))) = _
  rw [h]
  simp only [O, turns_inv, turns_mul]; rfl

end Value

/-- **There are new loops.**  At every vertex `v` the closed loop `etaLoop v` is not
connected to any base path.  There is no other condition on the graph, the relations
or the families. -/
theorem etaLoop_not_connected (hS : ¬ S.Triangle) (v : G.Vertex) (p : BasePath G v v) :
    ¬ Connected R [] (.id .base (.vertex v) (.vertex v)) (etaLoop S v) (quote S p) := by
  rintro ⟨t, ht⟩
  let M := presentedModel S R
  obtain ⟨x, _, e, _⟩ := ht.closed_point (M := M.twist hS) (presentedModel_validates.twist hS)
  rw [eval_etaLoop, eval_quote, M.twist_arrow hS] at e
  injection e with e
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
      (Tm.fstEta .base .base (diag S v)) (.fstBeta (.fst (diag S v)) (.snd (diag S v))) := by
  rintro ⟨t, ht⟩
  let M := presentedModel S R
  obtain ⟨x, _, e, _⟩ := ht.closed_point (M := M.twist hS) (presentedModel_validates.twist hS)
  rw [eval_fstEta] at e
  have e : turns M hS v 1 = turns M hS v 0 := e
  injection e with e
  exact Int.one_ne_zero (congrArg Prod.snd e)

end ComputationalPaths.DependentPath
