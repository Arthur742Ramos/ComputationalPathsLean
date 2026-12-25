/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.TwoComplex.Surfaces
import ComputationalPaths.Path.TypeTheory.DependentPath.CoefficientSound
import ComputationalPaths.Path.TypeTheory.DependentPath.PathsBetweenPaths
import Mathlib.Algebra.GroupWithZero.Action.Prod

/-!
# The calculus keeps derivations apart

A 2-complex `X` presents a base type for the dependent calculus: its cells are the relations.  A
closed path between two base paths `p` and `q` in the calculus is compared here with the
derivations of `p = q` from `X`, up to the laws of a 2-groupoid.

* `TwoPath.uses`: how often a closed path between paths uses each cell at each place.
* `TwoPath.boundary_uses`: the boundary of this count is `edges p - edges q`.
* `TwoPath.toHom₂`: so every closed path between paths has a derivation, which is the only one
  with this count.
* `derivTerm`: the term of a derivation.  Cells become relations of the calculus.
* `TwoPath.toHom₂_surjective`: every derivation occurs, if no two cells have the same sides.
* `derivEq_of_connected`: so if the terms of two derivations are connected, the derivations are
  equal.

For the projective plane this gives closed paths between paths for every integer
(`projectivePlane_surjective`).

The calculus has a relation only as a proposition about its two sides, so it cannot tell two cells
with the same sides apart.  The theorems are for calculi without functions, universe and the rule
for sets (`Families.Basic`).  With the rule for sets any two closed paths between `p` and `q` are
connected, so there nothing like this holds.

It is not proved here that `toHom₂` is injective, that is, that the cells generate all closed
paths between paths.  This would be false for `Families.TriangleAll` (`TriangleLoops.lean`).
In particular it is not proved that equal derivations have connected terms.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement TwoComplex

universe u

/-! ## Coefficients at places -/

section Coefficients

variable (X : TwoComplex.{u}) (v : X.graph.Vertex)

/-- Counts of cells and counts of edges, at places seen from `v`. -/
abbrev Counts : Type u := X.Chain X.Cell v × X.Chain X.graph.Edge v

variable {X v} {a b c : X.graph.Vertex}

/-- Loops at `v` move the places. -/
noncomputable instance {I : X.graph.Vertex → X.graph.Vertex → Type u} :
    DistribMulAction (X.Arrow v v) (X.Chain I v) where
  smul g c := shift g c
  one_smul := shift_refl
  mul_smul g h c := (shift_shift g h c).symm
  smul_zero g := map_zero (shift g)
  smul_add g := map_add (shift g)

theorem smul_eq_shift {I : X.graph.Vertex → X.graph.Vertex → Type u} (g : X.Arrow v v)
    (c : X.Chain I v) : g • c = shift g c := rfl

/-- A chosen arrow from `v`. -/
noncomputable def conn (h : Nonempty (X.Arrow v a)) : X.Arrow v a := h.some

theorem Nonempty.next (h : Nonempty (X.Arrow v a)) (g : X.Arrow a b) : Nonempty (X.Arrow v b) :=
  h.elim fun f => ⟨f.trans g⟩

open Classical in
/-- The loop at `v` of an arrow, by the chosen arrows to its ends.  Arrows that are not connected
to `v` have the trivial loop. -/
noncomputable def loopOf (g : X.Arrow a b) : X.Arrow v v :=
  if h : Nonempty (X.Arrow v a) then (conn h).trans (g.trans (conn (Nonempty.next h g)).symm)
  else 1

theorem loopOf_eq (h : Nonempty (X.Arrow v a)) (g : X.Arrow a b) (h' : Nonempty (X.Arrow v b)) :
    loopOf g = (conn h).trans (g.trans (conn h').symm) := dif_pos h

theorem loopOf_refl (a : X.graph.Vertex) : loopOf (v := v) (arr (.refl a)) = 1 := by
  by_cases h : Nonempty (X.Arrow v a)
  · rw [loopOf_eq h _ h]
    obtain ⟨p, hp⟩ := Quotient.exists_rep (conn h)
    rw [← hp]
    exact arr_law (by base_law)
  · exact dif_neg h

theorem loopOf_trans (f : X.Arrow a b) (g : X.Arrow b c) :
    loopOf (v := v) (f.trans g) = loopOf f * loopOf g := by
  by_cases h : Nonempty (X.Arrow v a)
  · have h' := Nonempty.next h f
    have h'' := Nonempty.next h' g
    rw [loopOf_eq h _ h'', loopOf_eq h _ h', loopOf_eq h' _ h'']
    obtain ⟨p, hp⟩ := Quotient.exists_rep (conn h)
    obtain ⟨q, hq⟩ := Quotient.exists_rep (conn h')
    obtain ⟨r, hr⟩ := Quotient.exists_rep (conn h'')
    rw [← hp, ← hq, ← hr]
    induction f using Quotient.ind
    induction g using Quotient.ind
    exact arr_law (by base_law)
  · have h' : ¬ Nonempty (X.Arrow v b) := fun k => h (Nonempty.next k f.symm)
    rw [loopOf, dif_neg h, loopOf, dif_neg h, loopOf, dif_neg h', one_mul]

theorem loopOf_symm (f : X.Arrow a b) : loopOf (v := v) f.symm = (loopOf f)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← loopOf_trans, ← loopOf_refl b]
  induction f using Quotient.ind
  exact congrArg _ (arr_law (.symm_trans _))

/-- Moving a count by the loop of an arrow. -/
theorem shift_loopOf {I : X.graph.Vertex → X.graph.Vertex → Type u} (h : Nonempty (X.Arrow v a))
    (g : X.Arrow a b) (h' : Nonempty (X.Arrow v b)) (c : X.Chain I b) :
    shift (loopOf g) (shift (conn h') c) = shift (conn h) (shift g c) := by
  rw [loopOf_eq h g h', shift_shift, shift_shift]
  refine congrArg (fun f => shift f c) ?_
  obtain ⟨p, hp⟩ := Quotient.exists_rep (conn h)
  obtain ⟨q, hq⟩ := Quotient.exists_rep (conn h')
  rw [← hp, ← hq]
  induction g using Quotient.ind with | _ g =>
  exact arr_law (p := (p.trans (g.trans q.symm)).trans q) (q := p.trans g) (by base_law)

variable (X v) in
open Classical in
/-- The data of the model: each edge and each relation counts at its place. -/
noncomputable def placeData : Coef.Data X.graph (X.Arrow v v) (Counts X v) where
  hol e := loopOf (arr (.edge e))
  d := (AddMonoidHom.inr _ _).comp (boundary.comp (AddMonoidHom.fst _ _))
  edge {a _} e := if h : Nonempty (X.Arrow v a) then (0, shift (conn h) (edges (.edge e))) else 0
  rel {a b} p q :=
    if h : Nonempty (X.Arrow v a) ∧ ∃ c : X.Cell a b, X.left c = p ∧ X.right c = q then
      (shift (conn h.1) (Finsupp.single ⟨a, b, h.2.choose, arr (.refl _)⟩ 1), 0) else 0
  d_smul g c := Prod.ext (map_zero (shift g)).symm (boundary_shift g c.1)
  d_d _ := Prod.ext rfl (map_zero boundary)
  d_edge {a _} e := by
    split
    · exact Prod.ext rfl (map_zero boundary)
    · exact map_zero _

theorem placeData_edge_fst (e : X.graph.Edge a b) : ((placeData X v).edge e).1 = 0 := by
  classical
  change (dite _ _ _ : Counts X v).1 = 0
  split <;> rfl

theorem placeData_d (c : Counts X v) : (placeData X v).d c = (0, boundary c.1) := rfl

open Classical in
theorem placeData_rel {a b : X.graph.Vertex} {p q : BasePath X.graph a b}
    (h : Nonempty (X.Arrow v a) ∧ ∃ c : X.Cell a b, X.left c = p ∧ X.right c = q) :
    (placeData X v).rel p q =
      (shift (conn h.1) (Finsupp.single ⟨a, b, h.2.choose, arr (.refl _)⟩ 1), 0) := dif_pos h

theorem placeData_hol {a b : X.graph.Vertex} (p : BasePath X.graph a b) :
    (placeData X v).holPath p = loopOf (arr p) := by
  induction p with
  | edge e => rfl
  | refl a => exact (loopOf_refl a).symm
  | symm p ih => rw [Coef.Data.holPath, ih]; exact (loopOf_symm _).symm
  | trans p q ih ih' => rw [Coef.Data.holPath, ih, ih']; exact (loopOf_trans _ _).symm

theorem placeData_edges {a b : X.graph.Vertex} (p : BasePath X.graph a b)
    (h : Nonempty (X.Arrow v a)) :
    (placeData X v).edges p = (0, shift (conn h) (edges p)) := by
  induction p with
  | edge e => exact dif_pos h
  | refl a => exact Prod.ext rfl (map_zero _).symm
  | @symm a b p ih =>
      have h' := Nonempty.next h (arr p.symm)
      rw [Coef.Data.edges, ih h', placeData_hol, ← loopOf_symm]
      rw [Prod.smul_mk, smul_zero, Prod.neg_mk, neg_zero, smul_eq_shift]
      refine congrArg (Prod.mk _) ?_
      rw [show Relations.Class.symm (arr p) = arr p.symm from rfl, shift_loopOf h, edges, map_neg]
  | @trans a b c p q ih ih' =>
      have h' := Nonempty.next h (arr p)
      rw [Coef.Data.edges, ih h, ih' h', placeData_hol]
      rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, zero_add, smul_eq_shift, shift_loopOf h, edges,
        map_add]

theorem placeData_edges_of_not {a b : X.graph.Vertex} (p : BasePath X.graph a b)
    (h : ¬ Nonempty (X.Arrow v a)) : (placeData X v).edges p = 0 := by
  induction p with
  | edge e => exact dif_neg h
  | refl a => rfl
  | @symm a b p ih =>
      rw [Coef.Data.edges, ih fun k => h (Nonempty.next k (arr p)), smul_zero, neg_zero]
  | @trans a b c p q ih ih' =>
      rw [Coef.Data.edges, ih h, ih' fun k => h (Nonempty.next k (arr p).symm), smul_zero,
        add_zero]

theorem placeData_respects : (placeData X v).Respects X.rel := by
  classical
  intro a b p q hR
  refine ⟨by rw [placeData_hol, placeData_hol, arr_eq_iff.2 (.rel hR)], ?_⟩
  by_cases h : Nonempty (X.Arrow v a)
  · have k : Nonempty (X.Arrow v a) ∧ ∃ c : X.Cell a b, X.left c = p ∧ X.right c = q := ⟨h, hR⟩
    rw [placeData_edges p h, placeData_edges q h, placeData_d]
    rw [placeData_rel k, Prod.mk_sub_mk, sub_zero, ← map_sub, boundary_shift, boundary_single,
      one_zsmul, shift_refl, cellBoundary, k.2.choose_spec.1, k.2.choose_spec.2]
  · rw [placeData_edges_of_not p h, placeData_edges_of_not q h, sub_zero]
    refine (congrArg _ (dif_neg fun k => h k.1)).trans (map_zero _)

end Coefficients

/-! ## The count of a closed path between paths -/

namespace Coef

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {H K : Type u} [Group H] [AddCommGroup K] [DistribMulAction H K]

/-- The weight of a closed term. -/
def weight (W : Data G H K) (t : Tm S) : K := (eval W t).ch 1 (1, 0) fun _ => false

variable {W : Data G H K} {v w : G.Vertex} {p q : BasePath G v w} {s t : Tm S}

/-- The differential of the weight of a path from `p` to `q` is the difference of the weights. -/
theorem d_weight (hS : S.Basic) (hW : W.Respects R)
    (h : IsPath₂ R (.vertex v) (.vertex w) (quote S p) (quote S q) t) :
    W.d (weight W t) = W.edges p - W.edges q := by
  have e := (h.coef hS hW).2.bd (γ := 1) trivial (1, 0)
  have e : (1 : Chain.Val H) • (eval W (quote S q)).ch 1 (1, 0) - (eval W (quote S p)).ch 1 (1, 0) -
      ((_ : Chain.Val H) • (0 : Chain.Val K) - 0 - fun f => W.d ((eval W t).ch 1 (1, 0) f)) =
        (eval W t).ch 1 0 := e
  rw [eval_quote, eval_quote, map_zero, one_smul, smul_zero, sub_zero, zero_sub] at e
  have e : (1 : ℤ) • W.edges q - (1 : ℤ) • W.edges p - - W.d (weight W t) = 0 :=
    congrFun e fun _ => false
  rw [one_zsmul, one_zsmul] at e
  rw [sub_neg_eq_add, add_eq_zero_iff_neg_eq] at e
  rw [← e, neg_sub]

/-- The weights of connected paths differ by a differential. -/
theorem weight_eq (hS : S.Basic) (hW : W.Respects R)
    (h : Same₂ R (.vertex v) (.vertex w) (quote S p) (quote S q) s t) :
    ∃ k, weight W t = weight W s + W.d k := by
  obtain ⟨u, hu⟩ := h
  refine ⟨weight W u, ?_⟩
  have e := (hu.coef hS hW).2.bd (γ := 1) trivial (1, 0)
  have e : (1 : Chain.Val H) • (eval W t).ch 1 (1, 0) - (eval W s).ch 1 (1, 0) -
      ((1 : Chain.Val H) • (eval W (quote S q)).ch 1 0 - (eval W (quote S p)).ch 1 0 -
        ((_ : Chain.Val H) • (0 : Chain.Val K) - 0 - fun f => W.d ((eval W u).ch 1 (1, 0) f))) =
          (eval W u).ch 1 0 := e
  rw [map_zero, map_zero, map_zero, one_smul, one_smul, smul_zero, sub_zero, zero_sub, zero_sub,
    neg_neg] at e
  have e : weight W t - weight W s - W.d (weight W u) = 0 := congrFun e fun _ => false
  rwa [sub_sub, sub_eq_zero] at e

/-! ### The weights of the path operations -/

/-- The type of the paths between two vertices. -/
abbrev pathTy (S : Families.{u} G) (v w : G.Vertex) : Ty S := .id .base (.vertex v) (.vertex w)

private theorem wk_wk_zero (a : Tm S) (γ : Pts H) (x y : Chain.Val K) :
    (eval W a.wk.wk).ch γ (Chain.push x (Chain.push y 0)) = 0 :=
  ((wk_tm W a.wk).ch _ _).trans (((wk_tm W a).ch _ _).trans (map_zero _))

/-- The weight of an inverse. -/
theorem weight_symm (a b t : Tm S) :
    weight W (Tm.symm (pathTy S v w) a b t) = - weight W t := by
  have e : (eval W (Tm.symm (pathTy S v w) a b t)).ch 1 (1, 0) =
    (1 : Chain.Val H)⁻¹ • ((0 : Chain.Val K) + ((1 : Chain.Val H) • (eval W a.wk.wk).ch _
      (edgeEnv ((eval W t).ch 1 (1, 0))) - (eval W t).ch 1 (1, 0) -
        ((_ : Chain.Val H) • (0 : Chain.Val K) - 0 - fun _ => W.d 0))) := rfl
  rw [wk_wk_zero, inv_one, one_smul, smul_zero, smul_zero, map_zero, zero_add, zero_sub] at e
  refine (congrFun e _).trans ?_
  change - weight W t - (0 - 0 - 0) = _
  simp only [sub_zero]

/-- The weight of a composite. -/
theorem weight_trans (a b c s t : Tm S) :
    weight W (Tm.trans (pathTy S v w) a b c s t) = weight W s + weight W t := by
  have e : (eval W (Tm.trans (pathTy S v w) a b c s t)).ch 1 (1, 0) =
    (1 : Chain.Val H)⁻¹ • ((eval W s).ch 1 (1, 0) + ((1 : Chain.Val H) •
      (eval W t).ch 1 (1, 0) - (eval W a.wk.wk).ch _ (edgeEnv ((eval W t).ch 1 (1, 0))) -
        ((_ : Chain.Val H) • (0 : Chain.Val K) - 0 - fun _ => W.d 0))) := rfl
  rw [wk_wk_zero, inv_one, one_smul, one_smul, smul_zero, map_zero, sub_zero] at e
  refine (congrFun e _).trans ?_
  change weight W s + (weight W t - (0 - 0 - 0)) = _
  simp only [sub_zero]

/-- The weight of a term `u` applied to a path. -/
theorem weight_map (u a b t : Tm S) : weight W (Tm.map (pathTy S v w) u a b t) =
    (eval W u).ch (start ((eval W a).ob 1) 1) (edgeEnv ((eval W t).ch 1 (1, 0)))
      fun _ => false := by
  have e : (eval W (Tm.map (pathTy S v w) u a b t)).ch 1 (1, 0) =
    (1 : Chain.Val H)⁻¹ • ((0 : Chain.Val K) + ((1 : Chain.Val H) •
      (eval W u).ch (start ((eval W a).ob 1) 1) (edgeEnv ((eval W t).ch 1 (1, 0))) -
        (eval W (u.subst (inst₂ a (.refl a))).wk.wk).ch _ (edgeEnv ((eval W t).ch 1 (1, 0))) -
          ((_ : Chain.Val H) • (0 : Chain.Val K) - 0 - fun _ => W.d 0))) := rfl
  rw [wk_wk_zero, inv_one, one_smul, one_smul, smul_zero, map_zero, sub_zero, zero_add] at e
  refine (congrFun e _).trans ?_
  change (eval W u).ch _ _ _ - (0 - 0 - 0) = _
  simp only [sub_zero]

/-- A path between paths, followed by a base path. -/
theorem weight_right {x : G.Vertex} (r : BasePath G w x) (a b t : Tm S) :
    weight W (Tm.map (pathTy S v x) (Tm.trans .base (.vertex v) (.vertex w) (.vertex x) (.var 1)
      (quote S r)) a b t) = weight W t := by
  rw [weight_map]
  change ((1 : H)⁻¹ • (weight W t + ((_ : H) • (eval W (quote S r)).ch _
    (edgeEnv ((eval W t).ch 1 (1, 0))) _ - 0 - W.d 0))) = _
  rw [eval_quote]
  change ((1 : H)⁻¹ • (weight W t + (_ • ((0 : ℤ) • W.edges r) - 0 - W.d 0))) = _
  rw [zero_zsmul, smul_zero, map_zero, sub_zero, sub_zero, add_zero, inv_one, one_smul]

/-- A path between paths, after a base path. -/
theorem weight_left {x : G.Vertex} (r : BasePath G v w) (a b t : Tm S) :
    weight W (Tm.map (pathTy S v x) (Tm.trans .base (.vertex v) (.vertex w) (.vertex x)
      (quote S r) (.var 1)) a b t) = W.holPath r • weight W t := by
  rw [weight_map]
  change ((1 : H)⁻¹ • ((eval W (quote S r)).ch _ (edgeEnv ((eval W t).ch 1 (1, 0))) _ +
    ((eval W (quote S r)).ob _ _ • weight W t - 0 - W.d 0))) = _
  rw [eval_quote]
  change ((1 : H)⁻¹ • ((0 : ℤ) • W.edges r + (W.holPath r • weight W t - 0 - W.d 0))) = _
  rw [zero_zsmul, map_zero, sub_zero, sub_zero, zero_add, inv_one, one_smul]

/-- A path between paths, under an inverse. -/
theorem weight_inv (r : BasePath G v w) (b t : Tm S) :
    weight W (Tm.map (pathTy S w v) (Tm.symm .base (.vertex v) (.vertex w) (.var 1))
      (quote S r) b t) = - ((W.holPath r)⁻¹ • weight W t) := by
  rw [weight_map]
  change (((eval W (quote S r)).ob 1 fun _ => false)⁻¹ •
    ((0 : K) + ((1 : H) • (0 : K) - weight W t - W.d 0))) = _
  rw [eval_quote, map_zero, smul_zero, sub_zero, zero_add, zero_sub, smul_neg]
  rfl

/-! ### Terms with values in a subgroup -/

section Small

variable (N : AddSubgroup K)

/-- All entries are in the subgroup. -/
def SmallVal (x : Chain.Val K) : Prop := ∀ f, x f ∈ N

/-- What `Derivable.small` says about each judgement. -/
def Small (W : Data G H K) (N : AddSubgroup K) : Judgement S → Prop
  | ctx _ => True
  | ty _ A => ∀ γ a e x, (∀ i, SmallVal N (e.2 i)) → SmallVal N x →
      SmallVal N ((eval W A).D γ a (e, x))
  | tm _ t _ => ∀ γ e, (∀ i, SmallVal N (e.2 i)) → SmallVal N ((eval W t).ch γ e)

variable {N}

private theorem small_zero : SmallVal N (0 : Chain.Val K) := fun _ => N.zero_mem

private theorem small_push {x : Chain.Val K} {e : Chain.Env K} (hx : SmallVal N x)
    (he : ∀ i, SmallVal N (e.2 i)) : ∀ i, SmallVal N ((Chain.push x e).2 i)
  | 0 => hx
  | i + 1 => he i

private theorem small_pair {x y : Chain.Val K} (hx : SmallVal N x) (hy : SmallVal N y) :
    SmallVal N (Chain.pair x y) := fun f => by
  unfold Chain.pair
  cases f 0
  · exact hx _
  · exact hy _

/-- If the weights are in a subgroup, then so is the value of each derivable term. -/
theorem _root_.ComputationalPaths.DependentPath.Derivable.small
    (hN : ∀ (h : H), ∀ k ∈ N, h • k ∈ N) (hd : ∀ k ∈ N, W.d k ∈ N)
    (he : ∀ {v w : G.Vertex} (e : G.Edge v w), W.edge e ∈ N)
    (hR : ∀ ⦃v w⦄ ⦃p q : BasePath G v w⦄, R v w p q → W.rel p q ∈ N)
    {j : Judgement S} (h : Derivable R j) : Small W N j := by
  have sm {h : Chain.Val H} {x : Chain.Val K} (hx : SmallVal N x) : SmallVal N (h • x) :=
    fun f => hN _ _ (hx f)
  induction h with
  | nil => trivial
  | cons => trivial
  | sig _ _ iA iB =>
      exact fun γ a e x he hx => small_pair (iA _ _ _ _ he fun f => hx _)
        (iB _ _ _ _ (small_push (fun f => hx _) he) fun f => hx _)
  | id _ _ _ iA ia ib =>
      exact fun γ a e x he hx f => N.sub_mem (N.sub_mem (sm (ib γ e he) f) (ia γ e he f))
        (iA _ _ 0 x (fun _ => small_zero) hx f)
  | var => exact fun _ _ he => he _
  | edge e => exact fun _ _ _ _ => N.zsmul_mem (he e) _
  | rel _ r => exact fun _ _ _ _ => N.zsmul_mem (hR r) _
  | pair _ _ _ _ _ _ ia ib => exact fun γ e he => small_pair (ia γ e he) (ib γ e he)
  | fst _ _ _ _ _ is => exact fun γ e he f => is γ e he _
  | snd _ _ _ _ _ is => exact fun γ e he f => is γ e he _
  | J _ _ _ _ _ _ _ _ _ ip iC id =>
      exact fun γ e he => sm fun f => N.add_mem (id γ e he f) (iC _ _ _ _
        (small_push small_zero (small_push (ip γ e he) fun _ => small_zero)) small_zero f)
  | base => exact fun _ _ _ _ _ hx f => hd _ (hx f)
  | fam => exact fun _ _ _ _ _ hx f => hd _ (hx f)
  | pi => exact fun _ _ _ _ _ hx f => hd _ (hx f)
  | univ => exact fun _ _ _ _ _ hx f => hd _ (hx f)
  | el => exact fun _ _ _ _ _ hx f => hd _ (hx f)
  | _ => exact fun _ _ _ => small_zero

end Small

end Coef

/-- More relations derive more. -/
theorem Derivable.mono {G : Graph.{u}} {S : Families.{u} G} {R R' : Relations G}
    (hR : ∀ ⦃v w⦄ ⦃p q : BasePath G v w⦄, R v w p q → R' v w p q) {j : Judgement S}
    (h : Derivable R j) : Derivable R' j := by
  induction h with
  | rel _ r ih => exact .rel ih (hR r)
  | triangle t o _ _ _ _ _ _ _ a b c d e f g => exact .triangle t o a b c d e f g
  | _ => constructor <;> assumption

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {v w : X.graph.Vertex}
  {p q : BasePath X.graph v w} {s t : Tm S}

/-- `v` is connected to itself. -/
theorem connected_self (v : X.graph.Vertex) : Nonempty (X.Arrow v v) := ⟨arr (.refl v)⟩

variable (v) in
/-- How often a closed term uses each cell at each place, seen from `v`. -/
noncomputable def cellUses (t : Tm S) : X.Chain X.Cell v :=
  shift (conn (connected_self v)).symm (Coef.weight (placeData X v) t).1

theorem shift_conn_symm {I : X.graph.Vertex → X.graph.Vertex → Type u} (g : X.Arrow v w)
    (c : X.Chain I w) : shift g.symm (shift g c) = c := by
  rw [shift_shift]
  induction g using Quotient.ind
  exact shift_eq_self (.symm_trans _) c

theorem boundary_cellUses (hS : S.Basic)
    (h : IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t) :
    boundary (cellUses v t) = edges p - edges q := by
  have e := Coef.d_weight hS (placeData_respects (v := v)) h
  rw [placeData_edges p (connected_self v), placeData_edges q (connected_self v)] at e
  have e : boundary (Coef.weight (placeData X v) t).1 = shift (conn (connected_self v)) (edges p) -
    shift (conn (connected_self v)) (edges q) := congrArg Prod.snd e
  rw [cellUses, boundary_shift, e, ← map_sub, shift_conn_symm]

theorem Connected.cellUses_eq (hS : S.Basic)
    (h : Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) s t) :
    cellUses v s = cellUses v t := by
  obtain ⟨k, e⟩ := Coef.weight_eq hS (placeData_respects (v := v)) h
  have e : (Coef.weight (placeData X v) t).1 = (Coef.weight (placeData X v) s).1 + 0 :=
    congrArg Prod.fst e
  rw [cellUses, cellUses, e, add_zero]

namespace TwoPath

/-- How often a closed path between paths uses each cell at each place. -/
noncomputable def uses (hS : S.Basic) : TwoPath S X.rel p q → X.Chain X.Cell v :=
  Quotient.lift (fun t => cellUses v t.1) fun _ _ h => Connected.cellUses_eq hS h

theorem boundary_uses (hS : S.Basic) (t : TwoPath S X.rel p q) :
    boundary (t.uses hS) = edges p - edges q := by
  induction t using Quotient.ind with | _ t => exact boundary_cellUses hS t.2

/-- **The derivation of a closed path between paths.**  It is the only one that uses the same
cells at the same places. -/
noncomputable def toHom₂ (hS : S.Basic) (t : TwoPath S X.rel p q) : Hom₂ X p q :=
  (hom₂Equiv p q).symm ⟨t.uses hS, t.boundary_uses hS⟩

@[simp] theorem uses_toHom₂ (hS : S.Basic) (t : TwoPath S X.rel p q) :
    (t.toHom₂ hS).uses = t.uses hS :=
  congrArg Subtype.val ((hom₂Equiv p q).apply_symm_apply ⟨t.uses hS, t.boundary_uses hS⟩)

end TwoPath

/-! ## Every derivation occurs -/

/-- **The term of a derivation.**  A cell becomes a relation of the calculus, and the operations on
derivations become the path operations.  A use of a groupoid law becomes some path that the rules
of the calculus give without relations. -/
noncomputable def derivTerm (S : Families.{u} X.graph) :
    ∀ {a b : X.graph.Vertex} {p q : BasePath X.graph a b}, Deriv X p q → Tm S
  | _, _, _, _, .law k =>
      (connected_of_baseEqR (S := S) (R := .none X.graph) .nil (.law k)).choose
  | _, _, _, _, .cell c => .rel (X.left c) (X.right c)
  | a, b, p, q, .symm d => .symm (Coef.pathTy S a b) (quote S q) (quote S p) (derivTerm S d)
  | a, b, p, r, .trans (q := q) d d' =>
      .trans (Coef.pathTy S a b) (quote S p) (quote S q) (quote S r) (derivTerm S d)
        (derivTerm S d')
  | a, c, _, _, @Deriv.hcomp _ _ b _ p p' q q' d d' =>
      .trans (Coef.pathTy S a c) (quote S (p.trans q)) (quote S (p'.trans q))
        (quote S (p'.trans q'))
        (.map (Coef.pathTy S a c)
          (.trans .base (.vertex a) (.vertex b) (.vertex c) (.var 1) (quote S q))
          (quote S p) (quote S p') (derivTerm S d))
        (.map (Coef.pathTy S a c)
          (.trans .base (.vertex a) (.vertex b) (.vertex c) (quote S p') (.var 1))
          (quote S q) (quote S q') (derivTerm S d'))
  | _, _, _, _, @Deriv.inv _ a b p q d =>
      .map (Coef.pathTy S b a) (.symm .base (.vertex a) (.vertex b) (.var 1)) (quote S p)
        (quote S q) (derivTerm S d)

/-- The term of a derivation is a path between the two sides. -/
theorem derivTerm_isPath {a b : X.graph.Vertex} {p q : BasePath X.graph a b} (d : Deriv X p q) :
    IsPath₂ X.rel (.vertex a) (.vertex b) (quote S p) (quote S q) (derivTerm S d) := by
  have hb := Derivable.base (S := S) (R := X.rel) .nil
  have hv := fun a => Derivable.vertex (S := S) (R := X.rel) a .nil
  have hq {a b} (p : BasePath X.graph a b) := Derivable.quote (S := S) (R := X.rel) .nil p
  have hI (a b) := Derivable.id hb (hv a) (hv b)
  induction d with
  | law k =>
      exact (connected_of_baseEqR (S := S) (R := .none X.graph) .nil (.law k)).choose_spec.mono
        fun _ _ _ _ k => k.elim
  | cell c => exact .rel .nil ⟨c, rfl, rfl⟩
  | symm d ih => exact .symm .nil (hI _ _) (hq _) (hq _) ih
  | trans d d' ih ih' => exact .trans .nil (hI _ _) (hq _) (hq _) (hq _) ih ih'
  | @hcomp a b c p p' q q' d d' ih ih' =>
      have k := Derivable.pathCtx .nil (hI a b) (hq p)
      have k' := Derivable.pathCtx .nil (hI b c) (hq q)
      have s := Derivable.map .nil (hI a b) (hI a c) (hq p) (hq p') ih
        (u := .trans .base (.vertex a) (.vertex b) (.vertex c) (.var 1) (quote S q))
        (.trans k (.base k) (.vertex a k) (.vertex b k) (.vertex c k) (.var k (.succ .zero))
          (.quote k q))
      have s' := Derivable.map .nil (hI b c) (hI a c) (hq q) (hq q') ih'
        (u := .trans .base (.vertex a) (.vertex b) (.vertex c) (quote S p') (.var 1))
        (.trans k' (.base k') (.vertex a k') (.vertex b k') (.vertex c k') (.quote k' p')
          (.var k' (.succ .zero)))
      simp only [Tm.trans_subst, Exp.subst, quote_subst, cons_succ, cons_zero] at s s'
      exact .trans .nil (hI a c) (hq (p.trans q)) (hq (p'.trans q)) (hq (p'.trans q')) s s'
  | @inv a b p q d ih =>
      have k := Derivable.pathCtx .nil (hI a b) (hq p)
      have s := Derivable.map .nil (hI a b) (hI b a) (hq p) (hq q) ih
        (u := .symm .base (.vertex a) (.vertex b) (.var 1))
        (.symm k (.base k) (.vertex a k) (.vertex b k) (.var k (.succ .zero)))
      simp only [Tm.symm_subst, Exp.subst, cons_succ, cons_zero] at s
      exact s

/-- The term of a derivation uses the same cells at the same places, if no two cells have the same
sides. -/
theorem weight_derivTerm (hX : ∀ ⦃a b⦄ (c c' : X.Cell a b), X.left c = X.left c' →
    X.right c = X.right c' → c = c') {a b : X.graph.Vertex} {p q : BasePath X.graph a b}
    (d : Deriv X p q) (h : Nonempty (X.Arrow v a)) :
    (Coef.weight (placeData X v) (derivTerm S d)).1 = shift (conn h) (TwoComplex.uses d) := by
  induction d with
  | law k =>
      have := (connected_of_baseEqR (S := S) (R := .none X.graph) .nil (.law k)).choose_spec.small
        (W := placeData X v)
        (N := (AddMonoidHom.fst (X.Chain X.Cell v) (X.Chain X.graph.Edge v)).ker)
        (fun g k (hk : k.1 = 0) => show shift g k.1 = 0 by rw [hk, map_zero])
        (fun _ _ => show (0 : X.Chain X.Cell v) = 0 from rfl) (fun e => placeData_edge_fst e)
        (fun _ _ _ _ k => k.elim) 1 (1, 0) (fun _ _ => AddSubgroup.zero_mem _) fun _ => false
      exact this.trans (map_zero _).symm
  | @cell a b c =>
      have k : Nonempty (X.Arrow v a) ∧ ∃ c' : X.Cell a b,
        X.left c' = X.left c ∧ X.right c' = X.right c := ⟨h, c, rfl, rfl⟩
      change ((1 : ℤ) • (placeData X v).rel (X.left c) (X.right c)).1 = _
      rw [one_zsmul, placeData_rel k, hX _ c k.2.choose_spec.1 k.2.choose_spec.2]
      rfl
  | symm d ih =>
      rw [derivTerm, Coef.weight_symm, Prod.fst_neg, ih h, TwoComplex.uses, map_neg]
  | trans d d' ih ih' =>
      rw [derivTerm, Coef.weight_trans, Prod.fst_add, ih h, ih' h, TwoComplex.uses, map_add]
  | @hcomp a b c p p' q q' d d' ih ih' =>
      have h' := Nonempty.next h (arr p)
      rw [derivTerm, Coef.weight_trans, Prod.fst_add, Coef.weight_right, Coef.weight_left,
        Prod.smul_fst, ih h, ih' h', placeData_hol, smul_eq_shift, ← d.arr_eq, shift_loopOf h,
        TwoComplex.uses, map_add]
  | @inv a b p q d ih =>
      have h' := Nonempty.next h (arr p.symm)
      rw [derivTerm, Coef.weight_inv, Prod.fst_neg, Prod.smul_fst, ih h', placeData_hol,
        ← loopOf_symm, smul_eq_shift]
      rw [show Relations.Class.symm (arr p) = arr p.symm from rfl, shift_loopOf h,
        TwoComplex.uses, map_neg]

section Terms

variable (hX : ∀ ⦃a b⦄ (c c' : X.Cell a b), X.left c = X.left c' → X.right c = X.right c' → c = c')
include hX

theorem cellUses_derivTerm (d : Deriv X p q) :
    cellUses v (derivTerm S d) = TwoComplex.uses d := by
  rw [cellUses, weight_derivTerm hX d (connected_self v), shift_conn_symm]

/-- The derivation of the term of a derivation is the derivation itself. -/
theorem TwoPath.toHom₂_derivTerm (hS : S.Basic) (d : Deriv X p q) :
    TwoPath.toHom₂ hS (.mk (derivTerm S d) (derivTerm_isPath d)) = Hom₂.mk d := by
  refine Hom₂.uses_injective ?_
  rw [uses_toHom₂]
  exact cellUses_derivTerm hX d

/-- **Every derivation occurs in the calculus**, if no two cells have the same sides. -/
theorem TwoPath.toHom₂_surjective (hS : S.Basic) :
    Function.Surjective (TwoPath.toHom₂ hS : TwoPath S X.rel p q → Hom₂ X p q) := fun d => by
  induction d using Hom₂.ind with | _ d => exact ⟨_, TwoPath.toHom₂_derivTerm hX hS d⟩

/-- **The calculus keeps derivations apart.**  If the terms of two derivations are connected, then
the derivations are equal. -/
theorem derivEq_of_connected (hS : S.Basic) {d e : Deriv X p q}
    (h : Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d)
      (derivTerm S e)) : DerivEq d e :=
  derivEq_iff_uses.2 ((cellUses_derivTerm hX d).symm.trans
    ((Connected.cellUses_eq hS h).trans (cellUses_derivTerm hX e)))

end Terms

/-- The complex of the projective plane. -/
abbrev projectivePlane : TwoComplex.{0} := surface (.nonorientable 1 0)

/-- **The projective plane has closed paths between paths for every integer.**  They are paths from
the trivial loop to itself, and those for different integers are not connected. -/
theorem projectivePlane_surjective {S : Families.{0} projectivePlane.graph} (hS : S.Basic) :
    Function.Surjective fun t : TwoPath S projectivePlane.rel
      (.refl (G := projectivePlane.graph) ()) (.refl (G := projectivePlane.graph) ()) =>
        projectivePlanePiTwo (t.toHom₂ hS) :=
  projectivePlanePiTwo.surjective.comp (TwoPath.toHom₂_surjective (fun _ _ _ _ _ _ => rfl) hS)

end ComputationalPaths.DependentPath
