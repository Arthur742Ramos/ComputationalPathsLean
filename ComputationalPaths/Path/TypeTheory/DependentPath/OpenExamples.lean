/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.OpenPaths

/-!
# What can be defined from points and paths

Consequences of `OpenPaths.lean`.  The calculus is `Coherent`, and `Generating` in the last part.

* `Families.Coherent.connected_var_or_vertex`: a map from the base to itself, given by a term, is
  the identity or constant.
* `Families.Coherent.loop_connected_refl`: every loop at a variable point is trivial, if the context
  assumes nothing else.
* `Families.Coherent.composition_unique`: from paths from `x` to `y` and from `y` to `z` only one
  path from `x` to `z` can be defined.  So composition of paths is unique.
* `Families.Generating.connected_of_no_cells`: without relations, any two paths between the same
  composites are connected.  So every diagram of associators, units and inverses commutes, in every
  context of generators.

That the operations on the paths of a type variable are unique up to higher paths is known, in all
dimensions, for ordinary type theory (van den Berg and Garner, Lumsdaine).  Here computation is
given by paths, and the base may have vertices, edges and relations.
-/

namespace ComputationalPaths.DependentPath

open TypedPath TwoComplex Judgement

universe u

/-! ## Parts of a graph where paths are unique -/

/-- Let `C a c` say that `c` is the chosen path from a fixed vertex to the vertex `a`.  If the edges
respect the chosen paths, then any two paths between the same vertices are equal, as soon as there
is a chosen path to the first one. -/
theorem baseEqR_of_rays {G : Graph.{u}} {R : Relations G} {x : G.Vertex}
    (C : ∀ a, BasePath G x a → Prop) (hC : ∀ {a b}, G.Edge a b → ((∃ c, C a c) ↔ ∃ c, C b c))
    (hc : ∀ {a b} (e : G.Edge a b) (c : BasePath G x a) (c' : BasePath G x b), C a c → C b c' →
      BaseEqR R (c.trans (.edge e)) c')
    (hu : ∀ {a} (c c' : BasePath G x a), C a c → C a c' → BaseEqR R c c')
    {a b : G.Vertex} (ha : ∃ c, C a c) (p q : BasePath G a b) : BaseEqR R p q := by
  have hCp : ∀ {a b : G.Vertex}, BasePath G a b → ((∃ c, C a c) ↔ ∃ c, C b c) := by
    intro a b p
    induction p with
    | edge e => exact hC e
    | refl _ => exact Iff.rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
  have key : ∀ {a b : G.Vertex} (p : BasePath G a b) (c : BasePath G x a) (c' : BasePath G x b),
      C a c → C b c' → BaseEqR R (c.trans p) c' := by
    intro a b p
    induction p with
    | edge e => exact hc e
    | refl _ => exact fun c c' h h' => (BaseEqR.law (.trans_refl _)).tr (hu c c' h h')
    | symm p ih =>
      intro c c' h h'
      exact ((ih c' c h' h).sym.trans_congr (.law (.rfl _))).tr <|
        (BaseEqR.law (.assoc _ _ _)).tr <|
        ((BaseEqR.law (.rfl _)).trans_congr (.law (.trans_symm _))).tr (.law (.trans_refl _))
    | trans p q ih ih' =>
      intro c c' h h'
      obtain ⟨m, hm⟩ := (hCp p).1 ⟨c, h⟩
      exact (BaseEqR.law (BaseEq.assoc _ _ _).sym).tr <|
        ((ih c m h hm).trans_congr (.law (.rfl _))).tr (ih' m c' hm h')
  obtain ⟨c, h⟩ := ha
  obtain ⟨c', h'⟩ := (hCp p).1 ⟨c, h⟩
  have cancel : ∀ p : BasePath G a b, BaseEqR R p (c.symm.trans c') := fun p =>
    (((BaseEqR.law (.rfl _)).trans_congr (key p c c' h h').sym).tr <|
      (BaseEqR.law (BaseEq.assoc _ _ _).sym).tr <|
      ((BaseEqR.law (.symm_trans _)).trans_congr (.law (.rfl _))).tr (.law (.refl_trans _))).sym
  exact (cancel p).tr (cancel q).sym

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-- Two terms for paths between points of such a part of a context are connected. -/
theorem Families.Coherent.connected_of_baseEqR (hS : S.Coherent) {Γ : Ctx S}
    (hΓ : Derivable R (ctx Γ)) (hg : Generated Γ) {a b : GenVertex Γ}
    (h : ∀ p q : BasePath (genGraph Γ) a b, BaseEqR (genRel R Γ) p q) {s t : Tm S}
    (hs : Derivable R (tm Γ s (.id .base a.tm b.tm)))
    (ht : Derivable R (tm Γ t (.id .base a.tm b.tm))) :
    Connected R Γ (.id .base a.tm b.tm) s t := by
  obtain ⟨p, hp⟩ := hS.exists_connected_ctxPath hΓ hg hs
  obtain ⟨q, hq⟩ := hS.exists_connected_ctxPath hΓ hg ht
  have hY := hs.regular.2
  have dp := Derivable.ctxPath hΓ p
  have dq := Derivable.ctxPath hΓ q
  exact (hp.tr hΓ hY hs dp dq ((connected_ctxPath_iff hΓ hg).2 (h p q))).tr hΓ hY hs dq ht
    (hq.sym hΓ hY ht dq)

/-! ## One point -/

theorem Derivable.pointCtx : Derivable R (ctx (S := S) [.base]) := .cons .nil (.base .nil)

theorem Generated.pointCtx : Generated (S := S) [.base] := Generated.nil.cons (.inl rfl)

/-- The only chosen path is `refl`. -/
inductive AtStart {G : Graph.{u}} (x : G.Vertex) : ∀ a, BasePath G x a → Prop
  | refl : AtStart x x (.refl x)

theorem AtStart.eq {G : Graph.{u}} {x a : G.Vertex} {c : BasePath G x a} (h : AtStart x a c) :
    a = x := by cases h; rfl

private theorem lookup_point {i : Nat} {A : Ty S} (l : Lookup [.base] i A) : i = 0 ∧ A = .base := by
  generalize hΓ : ([.base] : Ctx S) = Γ at l
  cases l with
  | zero => cases hΓ; exact ⟨rfl, rfl⟩
  | succ l => cases hΓ; nomatch l

/-- **A term for a map from the base to itself is the identity or constant**, up to a path. -/
theorem Families.Coherent.connected_var_or_vertex (hS : S.Coherent) {t : Tm S}
    (h : Derivable R (tm [.base] t .base)) :
    Connected R [.base] .base t (.var 0) ∨ ∃ v, Connected R [.base] .base t (.vertex v) := by
  obtain ⟨a, ha⟩ := hS.connected_genVertex .pointCtx .pointCtx h
  cases a with
  | old v => exact .inr ⟨v, ha⟩
  | var i l => cases (lookup_point l).1; exact .inl ha

/-- **Every loop that can be defined at a variable point is trivial.** -/
theorem Families.Coherent.loop_connected_refl (hS : S.Coherent) {t : Tm S}
    (h : Derivable R (tm [.base] t (.id .base (.var 0) (.var 0)))) :
    Connected R [.base] (.id .base (.var 0) (.var 0)) t (.refl (.var 0)) := by
  let x : GenVertex (S := S) [.base] := .var 0 .zero
  refine hS.connected_of_baseEqR .pointCtx .pointCtx (a := x) (b := x) ?_ h
    (.refl (.base .pointCtx) (.var .pointCtx .zero))
  have no : ∀ {a b : GenVertex (S := S) [.base]}, GenEdge _ a b →
      (a = x → False) ∧ (b = x → False) := by
    intro a b e
    cases e with
    | old e => exact ⟨nofun, nofun⟩
    | var i l => nomatch (lookup_point l).2
  refine baseEqR_of_rays (G := genGraph [.base]) (x := x) (AtStart (G := genGraph [.base]) x)
    ?_ ?_ ?_ ⟨_, AtStart.refl⟩
  · exact fun e => ⟨fun ⟨_, h⟩ => ((no e).1 h.eq).elim, fun ⟨_, h⟩ => ((no e).2 h.eq).elim⟩
  · exact fun e _ _ h => ((no e).1 h.eq).elim
  · rintro _ _ _ ⟨⟩ ⟨⟩; exact .law (.rfl _)

/-! ## Composition of two paths -/

/-- Points `x`, `y`, `z`, a path from `x` to `y` and a path from `y` to `z`.  The variables are, in
this order, `4`, `3`, `2`, `1` and `0`. -/
abbrev twoPathsCtx (S : Families.{u} G) : Ctx S :=
  [.id .base (.var 2) (.var 1), .id .base (.var 2) (.var 1), .base, .base, .base]

theorem Derivable.twoPathsCtx : Derivable R (ctx (twoPathsCtx S)) := by
  have h₁ : Derivable R (ctx (S := S) [.base, .base]) := .cons .pointCtx (.base .pointCtx)
  have h₂ : Derivable R (ctx (S := S) [.base, .base, .base]) := .cons h₁ (.base h₁)
  have h₃ : Derivable R (ctx (S := S) [.id .base (.var 2) (.var 1), .base, .base, .base]) :=
    .cons h₂ (.id (.base h₂) (.var h₂ (.succ (.succ .zero))) (.var h₂ (.succ .zero)))
  exact .cons h₃ (.id (.base h₃) (.var h₃ (.succ (.succ .zero))) (.var h₃ (.succ .zero)))

theorem Generated.twoPathsCtx : Generated (twoPathsCtx S) := by
  have h₂ : Generated (S := S) [.base, .base, .base] :=
    (Generated.pointCtx.cons (.inl rfl)).cons (.inl rfl)
  have h₃ : Generated (S := S) [.id .base (.var 2) (.var 1), .base, .base, .base] :=
    h₂.cons (.inr (.inl ⟨.var 2 (.succ (.succ .zero)), .var 1 (.succ .zero), rfl⟩))
  exact h₃.cons (.inr (.inl ⟨.var 2 (.succ (.succ .zero)), .var 1 (.succ .zero), rfl⟩))

namespace TwoPaths

/-- The starting point. -/
abbrev x (S : Families.{u} G) : GenVertex (twoPathsCtx S) :=
  .var 4 (.succ (.succ (.succ (.succ .zero))))

/-- The point in the middle. -/
abbrev y (S : Families.{u} G) : GenVertex (twoPathsCtx S) := .var 3 (.succ (.succ (.succ .zero)))

/-- The end point. -/
abbrev z (S : Families.{u} G) : GenVertex (twoPathsCtx S) := .var 2 (.succ (.succ .zero))

/-- The variable for the path from `x` to `y`. -/
abbrev p (S : Families.{u} G) : GenEdge (twoPathsCtx S) (x S) (y S) := .var 1 (.succ .zero)

/-- The variable for the path from `y` to `z`. -/
abbrev q (S : Families.{u} G) : GenEdge (twoPathsCtx S) (y S) (z S) := .var 0 .zero

private theorem lookup {i : Nat} {A : Ty S} (l : Lookup (twoPathsCtx S) i A) :
    (i = 0 ∧ A = .id .base (.var 3) (.var 2)) ∨ (i = 1 ∧ A = .id .base (.var 4) (.var 3)) ∨
      A = .base := by
  have key : ∀ {n : Nat} {Γ : Ctx S} {i : Nat} {A : Ty S}, Γ = List.replicate n .base →
      Lookup Γ i A → A = .base := by
    intro n Γ i A h l
    induction l generalizing n with
    | zero => cases n with
      | zero => cases h
      | succ n => cases h; rfl
    | succ _ ih => cases n with
      | zero => cases h
      | succ n => cases h; rw [ih rfl]; rfl
  generalize hΓ : twoPathsCtx S = Γ at l
  cases l with
  | zero => cases hΓ; exact .inl ⟨rfl, rfl⟩
  | succ l =>
    cases hΓ
    generalize hΓ : [_, _, _, _] = Γ at l
    cases l with
    | zero => cases hΓ; exact .inr (.inl ⟨rfl, rfl⟩)
    | succ l => cases hΓ; exact .inr (.inr (by rw [key (n := 3) rfl l]; rfl))

/-- The edges of the larger graph: the old ones and the two variables. -/
theorem edge_cases {P : ∀ a b : GenVertex (twoPathsCtx S), GenEdge _ a b → Prop}
    (h : ∀ {v w : G.Vertex} (e : G.Edge v w), P _ _ (.old e)) (hp : P _ _ (p S)) (hq : P _ _ (q S))
    {a b : GenVertex (twoPathsCtx S)} (e : GenEdge _ a b) : P a b e := by
  cases e with
  | old e => exact h e
  | var i l =>
    rcases lookup l with ⟨rfl, e⟩ | ⟨rfl, e⟩ | e
    · obtain rfl : a = y S := GenVertex.tm_injective (Exp.id.inj e).2.1
      obtain rfl : b = z S := GenVertex.tm_injective (Exp.id.inj e).2.2
      exact hq
    · obtain rfl : a = x S := GenVertex.tm_injective (Exp.id.inj e).2.1
      obtain rfl : b = y S := GenVertex.tm_injective (Exp.id.inj e).2.2
      exact hp
    · cases e

/-- The chosen paths from `x`: `refl`, `p`, and `p` followed by `q`. -/
inductive Ray (S : Families.{u} G) : ∀ a, BasePath (genGraph (twoPathsCtx S)) (x S) a → Prop
  | x : Ray S _ (.refl (G := genGraph (twoPathsCtx S)) (x S))
  | y : Ray S _ (.edge (p S))
  | z : Ray S _ (.trans (.edge (p S)) (.edge (q S)))

end TwoPaths

open TwoPaths in
/-- **Composition is the only way to get a path from `x` to `z`.**  Any two terms for such a path
are connected. -/
theorem Families.Coherent.composition_unique (hS : S.Coherent) {s t : Tm S}
    (hs : Derivable R (tm (twoPathsCtx S) s (.id .base (.var 4) (.var 2))))
    (ht : Derivable R (tm (twoPathsCtx S) t (.id .base (.var 4) (.var 2)))) :
    Connected R (twoPathsCtx S) (.id .base (.var 4) (.var 2)) s t := by
  refine hS.connected_of_baseEqR .twoPathsCtx .twoPathsCtx (a := x S) (b := z S) ?_ hs ht
  refine baseEqR_of_rays (G := genGraph (twoPathsCtx S)) (x := x S) (Ray S) ?_ ?_ ?_ ⟨_, .x⟩
  · intro a b e
    exact edge_cases (P := fun a b _ => (∃ c, Ray S a c) ↔ ∃ c, Ray S b c)
      (fun _ => ⟨nofun, nofun⟩) ⟨fun _ => ⟨_, .y⟩, fun _ => ⟨_, .x⟩⟩
      ⟨fun _ => ⟨_, .z⟩, fun _ => ⟨_, .y⟩⟩ e
  · intro a b e
    refine edge_cases (P := fun a b e => ∀ c c', Ray S a c → Ray S b c' →
      BaseEqR (genRel R (twoPathsCtx S)) (c.trans (.edge e)) c') ?_ ?_ ?_ e
    · exact fun _ _ _ h => nomatch h
    · rintro _ _ ⟨⟩ ⟨⟩; exact .law (.refl_trans _)
    · rintro _ _ ⟨⟩ ⟨⟩; exact .law (.rfl _)
  · rintro _ _ _ ⟨⟩ ⟨⟩ <;> exact .law (.rfl _)

/-! ## Diagrams of paths between paths -/

section Diagrams

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {Γ : Ctx S} {a b : GenVertex Γ}
  {p q : BasePath (genGraph Γ) a b} {s t : Tm S}

/-- Paths between composites are unique if the complex with the variables is aspherical. -/
theorem Families.Generating.connected_of_aspherical_ctx (hS : S.Generating)
    (hX : (genComplex Γ).Aspherical) (hΓ : Derivable X.rel (ctx Γ)) (hg : Generated Γ)
    (hs : Derivable X.rel (tm Γ s (.id (.id .base a.tm b.tm) (ctxPath Γ p) (ctxPath Γ q))))
    (ht : Derivable X.rel (tm Γ t (.id (.id .base a.tm b.tm) (ctxPath Γ p) (ctxPath Γ q)))) :
    Connected X.rel Γ (.id (.id .base a.tm b.tm) (ctxPath Γ p) (ctxPath Γ q)) s t := by
  obtain ⟨d, hd⟩ := hS.exists_ctxDeriv hΓ hg hs
  obtain ⟨e, he⟩ := hS.exists_ctxDeriv hΓ hg ht
  have hY := hs.regular.2
  have hd' := Derivable.ctxDeriv hΓ d
  have he' := Derivable.ctxDeriv hΓ e
  exact (hd.sym hΓ hY hd' hs).tr hΓ hY hs hd' ht
    ((connected_of_derivEq_ctx hΓ (hX _ _ d e)).tr hΓ hY hd' he' ht he)

/-- **Without relations every diagram commutes.**  Over a complex without cells, in every context of
generators, any two paths between the same composites are connected. -/
theorem Families.Generating.connected_of_no_cells (hS : S.Generating)
    (hX : ∀ v w, IsEmpty (X.Cell v w)) (hΓ : Derivable X.rel (ctx Γ)) (hg : Generated Γ)
    (hs : Derivable X.rel (tm Γ s (.id (.id .base a.tm b.tm) (ctxPath Γ p) (ctxPath Γ q))))
    (ht : Derivable X.rel (tm Γ t (.id (.id .base a.tm b.tm) (ctxPath Γ p) (ctxPath Γ q)))) :
    Connected X.rel Γ (.id (.id .base a.tm b.tm) (ctxPath Γ p) (ctxPath Γ q)) s t := by
  refine hS.connected_of_aspherical_ctx (aspherical_iff_injective.2 fun v => ?_) hΓ hg hs ht
  have : ∀ a b, IsEmpty ((genComplex Γ).Cell a b) := fun _ _ => ⟨fun ⟨c⟩ => (hX _ _).false c⟩
  have : IsEmpty ((genComplex Γ).At (genComplex Γ).Cell v) := ⟨fun i => (this _ _).false i.item⟩
  exact Function.injective_of_subsingleton _

end Diagrams

end ComputationalPaths.DependentPath
