/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.DerivationsApart
import ComputationalPaths.Path.TypeTheory.DependentPath.ShapeModel

/-!
# A triangle for every term gives new paths between paths

The triangle rule for pairs says that two computations of a term `h`, at the components of a
pair, are connected.  It would seem natural to have this rule for every `h`, with a term
`.triangle A X B h s` for each.  This file shows what is wrong with that.  Take the constant term
`h = v`, for a vertex `v`.  Both of its computations are connected to `refl v`, so its triangle is
a loop at `refl v`.  Nothing says that this loop is trivial, and it is not:

* `exists_extraLoop`: with a triangle for every term there is, for each integer `n`, a closed path
  from `refl v` to itself that uses the triangle `n` times and no relation.
* `infinite_twoPath`: so there are infinitely many closed paths from `refl v` to itself, for every
  presentation, also for one without relations.
* `toHom₂_not_injective`: in particular they do not all come from derivations.

So in that calculus the relations do not generate all paths between paths.  For this reason the
rule has a term of its own only for `h = (x, y)`, unless `Families.TriangleAll` is set.  The
triangles for the other terms are then composed from this one (`Connected.triangle`).

The proof counts triangles with the weight `Weight.triangle` of `ChainModel.lean`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement TwoComplex

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {v : G.Vertex}

/-! ## Connections of weight zero -/

/-- There is a closed path from `s` to `t` that has the value `0` in the model of `ChainModel.lean`
and in that of `ShapeModel.lean`, for all weights. -/
private def Silent (R : Relations G) (A : Ty S) (s t : Tm S) : Prop :=
  ∃ u, Derivable R (tm [] u (.id A s t)) ∧
    (∀ {K : Type u} [AddCommGroup K] (W : Chain.Weight S K) γ, Chain.eval W u γ = 0) ∧
      ∀ {K : Type u} [AddCommGroup K] (w : Shaped.Weight S K) σ γ, Shaped.val w u σ γ = 0

/-- The type of the loops at `v`. -/
private abbrev Loops (S : Families.{u} G) (v : G.Vertex) : Ty S :=
  .id .base (.vertex v) (.vertex v)

private theorem loops_ok : Derivable R (ty [] (Loops S v)) :=
  .id (.base .nil) (.vertex v .nil) (.vertex v .nil)

namespace Silent

variable {A : Ty S} {a b p r s t x y : Tm S}

private theorem left (h : Silent R A s t) : Derivable R (tm [] s A) :=
  let ⟨_, h, _⟩ := h
  h.regular.2.id_inv.2.1

private theorem tr (h : Silent R A s t) (h' : Silent R A t r) : Silent R A s r := by
  obtain ⟨u, hu, e, k⟩ := h
  obtain ⟨u', hu', e', k'⟩ := h'
  obtain ⟨hA, hs, ht⟩ := hu.regular.2.id_inv
  exact ⟨_, .trans .nil hA hs ht hu'.regular.2.id_inv.2.2 hu hu', fun W γ => by
    rw [Chain.eval_trans, e, e', add_zero], fun w σ γ => by
    rw [Shaped.val_trans, k, k', add_zero]⟩

/-- The constant term `v` sends each path of value `0` to the trivial loop. -/
private theorem const (hp : Derivable R (tm [] p (.id A a b)))
    (e : ∀ {K : Type u} [AddCommGroup K] (W : Chain.Weight S K) γ, Chain.eval W p γ = 0)
    (k : ∀ {K : Type u} [AddCommGroup K] (w : Shaped.Weight S K) σ γ, Shaped.val w p σ γ = 0) :
    Silent R (Loops S v) (Tm.map .base (.vertex v) a b p) (.refl (.vertex v)) := by
  obtain ⟨hA, ha, hb⟩ := hp.regular.2.id_inv
  have hc := Derivable.pathCtx .nil hA ha
  have hv : Derivable R (tm _ (.vertex v) .base) := Derivable.vertex v hc
  have hL : Derivable R (ty _ (Loops S v)) := .id (.base hc) hv hv
  have hr : Derivable R (tm _ (.refl (.vertex v)) (Loops S v)) := .refl (.base hc) hv
  have hA' := Derivable.wk₂_ty .nil hA ha hA
  have hm : Derivable R (tm (DependentPath.pathCtx [] A a)
      (Tm.map .base (.vertex v) a.wk.wk (.var 1) (.var 0)) (Loops S v)) :=
    .map hc hA' (.base hc) (.wk₂_tm .nil hA ha ha) (.endVar .nil hA ha) (.pathVar .nil hA ha)
      (.vertex v (.pathCtx hc hA' (.wk₂_tm .nil hA ha ha)))
  have hb' : Derivable R (tm [] (.jBeta (Loops S v) a (.refl (.vertex v))) (.id (Loops S v)
      (Tm.map .base (.vertex v) a a (.refl a)) (.refl (.vertex v)))) :=
    .jBeta hA ha hL (.refl (.base .nil) (.vertex v .nil))
  have := Derivable.J (C := .id (Loops S v) (Tm.map .base (.vertex v) a.wk.wk (.var 1) (.var 0))
    (.refl (.vertex v))) hA ha hb hp (.id hL hm hr) (d := .jBeta (Loops S v) a (.refl (.vertex v)))
    (by simpa [Exp.subst] using hb')
  exact ⟨_, by simpa [Exp.subst] using this, fun W γ => Chain.eval_J_zero W (e W γ),
    fun w σ γ => Shaped.val_J_zero (k w σ γ)⟩

private theorem trans (hx : Derivable R (tm [] x (Loops S v)))
    (h : Silent R (Loops S v) x (.refl (.vertex v)))
    (h' : Silent R (Loops S v) y (.refl (.vertex v))) :
    Silent R (Loops S v) (Tm.trans .base (.vertex v) (.vertex v) (.vertex v) x y)
      (.refl (.vertex v)) := by
  refine tr (tr (t := Tm.trans .base (.vertex v) (.vertex v) (.vertex v) x
    (.refl (.vertex v))) ?_ ⟨.jBeta (.id .base (.vertex v) (.var 1)) (.vertex v) x, ?_,
      fun _ _ => rfl, fun _ _ _ => rfl⟩) h
  · obtain ⟨u, hu, e, k⟩ := h'
    obtain ⟨hL, hy, hr⟩ := hu.regular.2.id_inv
    have hc := Derivable.pathCtx .nil hL hy
    have hv : Derivable R (tm _ (.vertex v) .base) := Derivable.vertex v hc
    have := Derivable.map .nil hL hL hy hr hu
      (u := Tm.trans .base (.vertex v) (.vertex v) (.vertex v) x.wk.wk (.var 1))
      (.trans hc (.base hc) hv hv hv (.wk₂_tm .nil hL hy hx) (.endVar .nil hL hy))
    exact ⟨_, by simpa [Exp.subst] using this, fun W γ => Chain.eval_map W (e W γ),
      fun w σ γ => Shaped.val_map (k w σ γ)⟩
  · have hv : Derivable R (tm [] (.vertex v) (Exp.base (S := S))) := Derivable.vertex v .nil
    have hc := Derivable.pathCtx .nil (.base .nil) hv
    exact .jBeta (.base .nil) hv (.id (.base hc) (.vertex v hc) (.endVar .nil (.base .nil) hv)) hx

private theorem symm (h : Silent R (Loops S v) x (.refl (.vertex v))) :
    Silent R (Loops S v) (Tm.symm .base (.vertex v) (.vertex v) x) (.refl (.vertex v)) := by
  refine tr (t := Tm.symm .base (.vertex v) (.vertex v) (.refl (.vertex v))) ?_
    ⟨.jBeta (.id .base (.var 1) (.vertex v)) (.vertex v) (.refl (.vertex v)), ?_,
    fun _ _ => rfl, fun _ _ _ => rfl⟩
  · obtain ⟨u, hu, e, k⟩ := h
    obtain ⟨hL, hx, hr⟩ := hu.regular.2.id_inv
    have hc := Derivable.pathCtx .nil hL hx
    have hv : Derivable R (tm _ (.vertex v) .base) := Derivable.vertex v hc
    have := Derivable.map .nil hL hL hx hr hu
      (u := Tm.symm .base (.vertex v) (.vertex v) (.var 1))
      (.symm hc (.base hc) hv hv (.endVar .nil hL hx))
    exact ⟨_, by simpa [Exp.subst] using this, fun W γ => Chain.eval_map W (e W γ),
      fun w σ γ => Shaped.val_map (k w σ γ)⟩
  · have hv : Derivable R (tm [] (.vertex v) (Exp.base (S := S))) := Derivable.vertex v .nil
    have hc := Derivable.pathCtx .nil (.base .nil) hv
    exact .jBeta (.base .nil) hv (.id (.base hc) (.endVar .nil (.base .nil) hv) (.vertex v hc))
      (.refl (.base .nil) hv)

end Silent

/-! ## The loops -/

/-- The triangle of the constant term `v`, as a loop at `refl v`. -/
private theorem exists_one (hS : S.Triangle) (hS' : S.TriangleAll) (R : Relations G)
    (v : G.Vertex) : ∃ t : Tm S, IsPath₂ R (.vertex v) (.vertex v) (.refl (.vertex v))
      (.refl (.vertex v)) t ∧
        (∀ {K : Type u} [AddCommGroup K] (W : Chain.Weight S K), weight W t = W.triangle) ∧
          ∀ {K : Type u} [AddCommGroup K] (w : Shaped.Weight S K),
            Shaped.weight w t = w.triangle := by
  have hv : Derivable R (tm [] (.vertex v) (.base (S := S))) := Derivable.vertex v .nil
  have hB : Derivable R (ty [] (.base (S := S))) := .base .nil
  have hB' : Derivable R (ty [Exp.base] (.base (S := S))) := .base (.cons .nil hB)
  have hs : Derivable R (tm [] (.pair .base (.vertex v) (.vertex v))
      (.sig (.base (S := S)) .base)) :=
    .pair hB hB' hv hv
  have hh : Derivable R (tm [Exp.base, Exp.base] (.vertex v) (Exp.base (S := S)).wk.wk) :=
    .vertex v (.cons (.cons .nil hB) hB')
  have E := Derivable.obsEta .nil hB hB' hh hB hs
  have F := Derivable.obsBeta .nil hB hB' hh hB hs
  have T := Derivable.triangle hS (.inl hS') hB hB' hs hB hh E F
  have h₁ := Derivable.fst hB hB' hs
  have h₂ := Derivable.snd hB hB' hs
  have he := Derivable.pair hB hB' h₁ h₂
  have h₃ := Derivable.fst hB hB' he
  have h₄ := Derivable.snd hB hB' he
  have hη := Derivable.pairEta hB hB' hs
  have hβ := Derivable.fstBeta hB hB' h₁ h₂
  have hβ' := Derivable.sndBeta hB hB' h₁ h₂
  have hp : Silent R (Loops S v) (Tm.obsEta .base .base .base (.vertex v)
      (.pair .base (.vertex v) (.vertex v))) (.refl (.vertex v)) := .const hη (fun W γ =>
    DFunLike.congr_fun (Chain.eval_pairEta W hS _ _ _) γ) fun w => Shaped.val_pairEta w hS _ _ _
  have hr := Derivable.refl hB h₃
  have hz := Derivable.transport .nil hB hB' h₃ h₃ hr h₄
  have hj : Derivable R (tm [] (.jBeta (S := S) .base _ _) (.id .base _ _)) :=
    .jBeta hB h₃ (.base (.pathCtx .nil hB h₃)) h₄
  have m₁ := Silent.const (v := v) hj (fun _ _ => rfl) fun _ _ _ => rfl
  have m₂ := Silent.const (v := v) hβ (fun _ _ => rfl) fun _ _ _ => rfl
  have m₃ := Silent.const (v := v) hβ' (fun _ _ => rfl) fun _ _ _ => rfl
  have hq : Silent R (Loops S v) (Tm.obsBeta .base .base (.vertex v)
      (.pair .base (.vertex v) (.vertex v))) (.refl (.vertex v)) :=
    .trans m₁.symm.left m₁.symm (.trans m₂.left m₂ m₃)
  obtain ⟨u, hu, e, l⟩ := hp
  obtain ⟨u', hu', e', l'⟩ := hq
  have hr' := hu.regular.2.id_inv.2.2
  have k := Derivable.trans .nil loops_ok hr' E hr' (.symm .nil loops_ok E hr' hu)
    (.trans .nil loops_ok E F hr' T hu')
  refine ⟨_, k, fun W => ?_, fun w => ?_⟩
  · rw [weight_trans, weight_trans, weight_symm, show weight W u = 0 from congrFun (e W _) _,
      show weight W u' = 0 from congrFun (e' W _) _, neg_zero, zero_add, add_zero]
    exact one_zsmul _
  · rw [Shaped.weight_trans, Shaped.weight_trans, Shaped.weight_symm,
      show Shaped.weight w u = 0 from congrFun (l w _ _) _,
      show Shaped.weight w u' = 0 from congrFun (l' w _ _) _, neg_zero, zero_add, add_zero]
    exact one_zsmul _

/-- The integer powers of a closed path from `refl v` to itself. -/
theorem exists_zpow {t : Tm S} (ht : IsPath₂ R (.vertex v) (.vertex v) (quote S (.refl v))
    (quote S (.refl v)) t) (n : ℤ) : ∃ s : Tm S, IsPath₂ R (.vertex v) (.vertex v)
      (quote S (.refl v)) (quote S (.refl v)) s ∧
        ∀ {K : Type u} [AddCommGroup K] (W : Chain.Weight S K), weight W s = n • weight W t := by
  have hr : Derivable R (tm [] (.refl (.vertex v)) (Loops S v)) := ht.regular.2.id_inv.2.1
  induction n with
  | zero => exact ⟨.refl _, .refl loops_ok hr, fun W => (zero_zsmul _).symm⟩
  | succ n ih =>
      obtain ⟨s, hs, e'⟩ := ih
      exact ⟨_, .trans .nil loops_ok hr hr hr hs ht, fun W => by
        rw [weight_trans, e', add_zsmul, one_zsmul]⟩
  | pred n ih =>
      obtain ⟨s, hs, e'⟩ := ih
      exact ⟨_, .trans .nil loops_ok hr hr hr hs (.symm .nil loops_ok hr hr ht), fun W => by
        rw [weight_trans, weight_symm, e', sub_zsmul, one_zsmul]⟩

/-- **The extra loops.**  In a calculus with a triangle for every term there is, for each integer
`n`, a closed path from `refl v` to itself that uses the triangle `n` times.  The weights of
relations do not matter: the path uses none. -/
theorem exists_extraLoop (hS : S.Triangle) (hS' : S.TriangleAll) (R : Relations G) (v : G.Vertex)
    (n : ℤ) : ∃ t : Tm S, IsPath₂ R (.vertex v) (.vertex v) (quote S (.refl v))
      (quote S (.refl v)) t ∧
        ∀ {K : Type u} [AddCommGroup K] (W : Chain.Weight S K), weight W t = n • W.triangle := by
  obtain ⟨t, ht, e, _⟩ := exists_one hS hS' R v
  obtain ⟨s, hs, e'⟩ := exists_zpow ht n
  exact ⟨s, hs, fun W => by rw [e', e]⟩

/-- **There is an extra loop also if the calculus has a universe**: a closed path from `refl v` to
itself with the weight of the triangle in the model with shapes. -/
theorem exists_extraLoop_shaped (hS : S.Triangle) (hS' : S.TriangleAll) (R : Relations G)
    (v : G.Vertex) : ∃ t : Tm S, IsPath₂ R (.vertex v) (.vertex v) (quote S (.refl v))
      (quote S (.refl v)) t ∧
        ∀ {K : Type u} [AddCommGroup K] (w : Shaped.Weight S K), Shaped.weight w t = w.triangle :=
  let ⟨t, ht, _, e⟩ := exists_one hS hS' R v
  ⟨t, ht, e⟩

/-- One for each triangle for a term in the base, and nothing for relations. -/
abbrev triangleWeight (S : Families.{u} G) : Chain.Weight S (ULift.{u} Int) :=
  { rel := fun _ _ _ _ => 0, over := fun _ _ _ => 0, triangle := ⟨1⟩ }

/-- **With a triangle for every term there are infinitely many closed paths from `refl v` to
itself**, for all relations.  They are different up to connection. -/
theorem infinite_twoPath (hS : S.PairsOnly) (hS' : S.TriangleAll) (R : Relations G)
    (v : G.Vertex) : Infinite (TwoPath S R (.refl v) (.refl v)) := by
  refine Infinite.of_surjective (fun t => (t.weight hS.toBasic (triangleWeight S)).down) fun n => ?_
  obtain ⟨t, ht, e⟩ := exists_extraLoop hS.triangle hS' R v n
  refine ⟨.mk t ht, ?_⟩
  change (weight (triangleWeight S) t).down = n
  rw [e]
  change (n • (⟨1⟩ : ULift.{u} Int)).down = n
  simp

/-- **Then the relations do not generate all paths between paths.**  Take a 2-complex without
cells.  There is only one derivation from `refl v` to itself, but there are infinitely many closed
paths, so `TwoPath.toHom₂` is not injective. -/
theorem toHom₂_not_injective (X : TwoComplex.{u}) (hX : ∀ v w, IsEmpty (X.Cell v w))
    {S : Families.{u} X.graph} (hS : S.PairsOnly) (hS' : S.TriangleAll) (v : X.graph.Vertex) :
    ¬ Function.Injective
      (TwoPath.toHom₂ hS.toBasic : TwoPath S X.rel (.refl v) (.refl v) → Hom₂ X _ _) := by
  intro h
  have : Subsingleton (Hom₂ X (.refl v) (.refl v)) :=
    ⟨fun d e => Hom₂.uses_injective (Finsupp.ext fun i => (hX _ _).elim i.item)⟩
  have := infinite_twoPath hS hS' X.rel v
  exact not_finite_iff_infinite.2 this (Finite.of_injective _ h)

end ComputationalPaths.DependentPath
