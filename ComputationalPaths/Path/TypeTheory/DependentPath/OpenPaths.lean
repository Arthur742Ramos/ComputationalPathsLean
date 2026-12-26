/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.OpenTerms
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner

/-!
# Paths in a context

The theorems on closed paths, for the terms in a context `Γ` that assumes points of the base,
paths between them, and points of families (`Generated Γ`).

`ctxPath Γ p` is a composite of edges, variables for paths, and inverses: `p` is a base path in the
graph `genGraph Γ`, which has the variables as further vertices and edges.

* `connected_ctxPath_iff`: two such composites are connected in `Γ` exactly when they are equal in
  the groupoid that this graph and the old relations present.  This holds in every calculus.
* `coherent_iff_open`: every path in such a context between two vertices or variables is connected
  to a composite, if and only if the calculus is `Coherent`.
* `Families.Coherent.connected_genVertex`: every point of the base in `Γ` is connected to a vertex
  or a variable.
* `generating_iff_open`: every path between two composites is connected to one that comes from a
  derivation, if and only if the calculus is `Generating`.
* `ctxDeriv_connected_iff`: two of these are connected exactly when the derivations are equal, if
  no two cells have the same sides.

A context has to be of this kind.  With a variable for a number, for a function or for a path
between numbers the statements fail (`OpenLimits.lean`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath TwoComplex Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G} {Γ : Ctx S} {a b : GenVertex Γ}

/-! ## Composites -/

/-- The term in `Γ` of a composite of edges, variables for paths, and inverses. -/
noncomputable def ctxPath (Γ : Ctx S) {a b : GenVertex Γ} (p : BasePath (genGraph Γ) a b) : Tm S :=
  (fromGen Γ).path p

theorem quote_tr_fromGen (p : BasePath (genGraph Γ) a b) :
    Exp.tr (quote (genFamilies Γ) p) (fromGen Γ) .var = ctxPath Γ p := quote_tr _ _ p

/-- A composite of old edges is the term of a base path. -/
theorem ctxPath_oldPath (Γ : Ctx S) {v w : G.Vertex} (p : BasePath G v w) :
    ctxPath Γ (oldPath Γ p) = quote S p := fromGen_path_oldPath Γ p

theorem Derivable.ctxPath (hΓ : Derivable R (ctx Γ)) (p : BasePath (genGraph Γ) a b) :
    Derivable R (tm Γ (ctxPath Γ p) (.id .base a.tm b.tm)) := by
  rw [← quote_tr_fromGen]
  exact Derivable.fromGen hΓ (.quote (S := genFamilies Γ) .nil p)

/-- **When two composites are connected in the context**: exactly when they are equal in the
groupoid presented by the graph with the variables and the old relations. -/
theorem connected_ctxPath_iff (hΓ : Derivable R (ctx Γ)) (hg : Generated Γ)
    {p q : BasePath (genGraph Γ) a b} :
    Connected R Γ (.id .base a.tm b.tm) (ctxPath Γ p) (ctxPath Γ q) ↔
      BaseEqR (genRel R Γ) p q := by
  have hq := fun p : BasePath (genGraph Γ) a b =>
    Derivable.quote (S := genFamilies Γ) (R := genRel R Γ) .nil p
  rw [← quote_tr_fromGen, ← quote_tr_fromGen]
  exact (connected_fromGen_iff hΓ hg (hq p).regular.2 (hq p) (hq q)).trans connected_quote_iff

/-! ## Every path is a composite -/

theorem Families.Coherent.gen (hS : S.Coherent) (Γ : Ctx S) : (genFamilies Γ).Coherent :=
  ⟨hS.triangle, hS.extBeta⟩

theorem Families.Generating.gen (hS : S.Generating) (Γ : Ctx S) : (genFamilies Γ).Generating :=
  ⟨hS.toCoherent.gen Γ, hS.codeTriangle, hS.extTriangle, hS.noTriangleAll, hS.noSets,
    hS.oneValueRule⟩

namespace Families.Coherent

/-- **Every path in the context between two vertices or variables is connected to a composite** of
edges, variables for paths, and inverses. -/
theorem exists_connected_ctxPath (hS : S.Coherent) (hΓ : Derivable R (ctx Γ)) (hg : Generated Γ)
    {t : Tm S} (h : Derivable R (tm Γ t (.id .base a.tm b.tm))) :
    ∃ p : BasePath (genGraph Γ) a b,
      Connected R Γ (.id .base a.tm b.tm) t (ctxPath Γ p) := by
  have h' := h.toGen hg
  simp only [Exp.tr, GenVertex.tr_toGen] at h'
  obtain ⟨p, u, hu⟩ := (hS.gen Γ).exists_connected_quote h'
  have := Derivable.fromGen hΓ hu
  simp only [Exp.tr, tr_toGen_fromGen, quote_tr] at this
  exact ⟨p, _, this⟩

/-- **Every point of the base in the context is connected to a vertex or a variable.** -/
theorem connected_genVertex (hS : S.Coherent) (hΓ : Derivable R (ctx Γ)) (hg : Generated Γ)
    {t : Tm S} (h : Derivable R (tm Γ t .base)) :
    ∃ a : GenVertex Γ, Connected R Γ .base t a.tm := by
  obtain ⟨a, u, hu⟩ := (hS.gen Γ).connected_vertex (h.toGen hg)
  have := Derivable.fromGen hΓ hu
  simp only [Exp.tr, tr_toGen_fromGen] at this
  exact ⟨a, _, this⟩

/-- **Every point of a family in the context is the transport of a given point or of a variable
along a composite.** -/
theorem exists_connected_ctxTransport (hS : S.Coherent) (hΓ : Derivable R (ctx Γ))
    (hg : Generated Γ) {F : S.Sym} {t : Tm S} (h : Derivable R (tm Γ t (.fam F b.tm))) :
    ∃ (a : GenVertex Γ) (p : BasePath (genGraph Γ) a b) (x : GenPoint Γ F a),
      Connected R Γ (.fam F b.tm)
        (Tm.transport (famTy F) a.tm b.tm (ctxPath Γ p) ((fromGen Γ).point x)) t := by
  have h' := h.toGen hg
  simp only [Exp.tr, GenVertex.tr_toGen] at h'
  obtain ⟨a, p, x, u, hu⟩ := (hS.gen Γ).exists_connected_transport h'
  have := Derivable.fromGen hΓ hu
  simp only [Exp.tr, tr_toGen_fromGen, Tm.transport_tr, quote_tr] at this
  exact ⟨a, p, x, _, this⟩

end Families.Coherent

/-- **When every path in a context is a composite.**  This is `coherent_iff` for all contexts of
generators.  It needs no vertex, because the context can assume a point. -/
theorem coherent_iff_open : S.Coherent ↔ ∀ (Γ : Ctx S), Derivable R (ctx Γ) → Generated Γ →
    ∀ (a b : GenVertex Γ) (t : Tm S), Derivable R (tm Γ t (.id .base a.tm b.tm)) →
      ∃ p : BasePath (genGraph Γ) a b,
        Connected R Γ (.id .base a.tm b.tm) t (ctxPath Γ p) := by
  refine ⟨fun hS Γ hΓ hg a b t h => hS.exists_connected_ctxPath hΓ hg h, fun H => ?_⟩
  let Γ : Ctx S := [.base]
  have hΓ : Derivable R (ctx Γ) := .cons .nil (.base .nil)
  have hg : Generated Γ := Generated.nil.cons (.inl rfl)
  have := (coherent_iff (S := genFamilies Γ) (R := genRel R Γ) (.var 0 .zero)).2 ?_
  · exact ⟨this.triangle, this.extBeta⟩
  intro a b t h
  have h' := Derivable.fromGen hΓ h
  obtain ⟨p, u, hu⟩ := H Γ hΓ hg a b _ h'
  have := hu.toGen hg
  rw [← quote_tr_fromGen] at this
  simp only [Exp.tr, GenVertex.tr_toGen] at this
  rw [h.tr_fromGen_toGen, Derivable.tr_fromGen_toGen
    (.quote (S := genFamilies Γ) (R := genRel R Γ) .nil p)] at this
  exact ⟨p, _, this⟩

/-! ## Paths between paths -/

section Cells

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {Γ : Ctx S} {a b : GenVertex Γ}

/-- The old cells, between composites in the larger graph. -/
inductive GenCell (Γ : Ctx S) : GenVertex Γ → GenVertex Γ → Type u where
  | old {v w : X.graph.Vertex} (c : X.Cell v w) : GenCell Γ (.old v) (.old w)

/-- The complex with the variables of the context as new vertices and edges, and the old cells. -/
abbrev genComplex (Γ : Ctx S) : TwoComplex.{u} where
  graph := genGraph Γ
  Cell := GenCell Γ
  left | .old c => oldPath Γ (X.left c)
  right | .old c => oldPath Γ (X.right c)

theorem genComplex_rel (Γ : Ctx S) : (genComplex Γ).rel = genRel X.rel Γ := by
  funext a b p q
  refine propext ⟨?_, ?_⟩
  · rintro ⟨⟨c⟩, rfl, rfl⟩
    exact .old ⟨c, rfl, rfl⟩
  · rintro ⟨c, rfl, rfl⟩
    exact ⟨.old c, rfl, rfl⟩

/-- The term in `Γ` of a derivation from the old cells. -/
noncomputable def ctxDeriv (Γ : Ctx S) {a b : GenVertex Γ} {p q : BasePath (genGraph Γ) a b}
    (d : Deriv (genComplex Γ) p q) : Tm S :=
  Exp.tr (derivTerm (X := genComplex Γ) (genFamilies Γ) d) (fromGen Γ) .var

theorem derivTerm_gen {p q : BasePath (genGraph Γ) a b} (d : Deriv (genComplex Γ) p q) :
    Derivable (genRel X.rel Γ) (tm [] (derivTerm (X := genComplex Γ) (genFamilies Γ) d)
      (.id (.id .base (.vertex a) (.vertex b)) (quote (genFamilies Γ) p)
        (quote (genFamilies Γ) q))) :=
  genComplex_rel Γ ▸ derivTerm_isPath (X := genComplex Γ) (S := genFamilies Γ) d

/-- The term of a derivation is a path between the two sides. -/
theorem Derivable.ctxDeriv (hΓ : Derivable X.rel (ctx Γ)) {p q : BasePath (genGraph Γ) a b}
    (d : Deriv (genComplex Γ) p q) : Derivable X.rel (tm Γ (DependentPath.ctxDeriv Γ d)
      (.id (.id .base a.tm b.tm) (DependentPath.ctxPath Γ p)
        (DependentPath.ctxPath Γ q))) := by
  have := Derivable.fromGen hΓ (derivTerm_gen d)
  simp only [Exp.tr, quote_tr] at this
  exact this

/-- Equal derivations have connected terms. -/
theorem connected_of_derivEq_ctx (hΓ : Derivable X.rel (ctx Γ)) {p q : BasePath (genGraph Γ) a b}
    {d e : Deriv (genComplex Γ) p q} (h : DerivEq d e) :
    Connected X.rel Γ (.id (.id .base a.tm b.tm) (ctxPath Γ p) (ctxPath Γ q))
      (ctxDeriv Γ d) (ctxDeriv Γ e) := by
  obtain ⟨u, hu⟩ := connected_of_derivEq (X := genComplex Γ) (S := genFamilies Γ) h
  rw [genComplex_rel] at hu
  have := Derivable.fromGen hΓ hu
  simp only [Exp.tr, quote_tr] at this
  exact ⟨_, this⟩

/-- **Every path in the context between two composites is connected to the term of a
derivation.** -/
theorem Families.Generating.exists_ctxDeriv (hS : S.Generating) (hΓ : Derivable X.rel (ctx Γ))
    (hg : Generated Γ) {p q : BasePath (genGraph Γ) a b} {t : Tm S}
    (h : Derivable X.rel (tm Γ t (.id (.id .base a.tm b.tm) (ctxPath Γ p) (ctxPath Γ q)))) :
    ∃ d : Deriv (genComplex Γ) p q,
      Connected X.rel Γ (.id (.id .base a.tm b.tm) (ctxPath Γ p) (ctxPath Γ q))
        (ctxDeriv Γ d) t := by
  have hq := fun p : BasePath (genGraph Γ) a b =>
    Derivable.quote (S := genFamilies Γ) (R := genRel X.rel Γ) .nil p
  have h' := h.toGen hg
  simp only [Exp.tr, GenVertex.tr_toGen, ← quote_tr_fromGen, (hq _).tr_fromGen_toGen] at h'
  rw [← genComplex_rel] at h'
  obtain ⟨d, u, hu⟩ := Families.Generating.exists_derivTerm (X := genComplex Γ) (hS.gen Γ) h'
  rw [genComplex_rel] at hu
  have := Derivable.fromGen hΓ hu
  simp only [Exp.tr, tr_toGen_fromGen, quote_tr] at this
  exact ⟨d, _, this⟩

theorem oldPath_injective (Γ : Ctx S) {v w : X.graph.Vertex} :
    Function.Injective (oldPath Γ (v := v) (w := w)) := by
  intro p q h
  have := (cutPath_oldPath Γ p).symm.trans ((congrArg cutPath h).trans (cutPath_oldPath Γ q))
  cases this
  rfl

/-- **Different derivations stay apart in the context**, if no two cells have the same sides. -/
theorem ctxDeriv_connected_iff (hs : ¬ S.Sets) (hA : ¬ S.TriangleAll)
    (hX : ∀ ⦃v w⦄ (c c' : X.Cell v w), X.left c = X.left c' → X.right c = X.right c' → c = c')
    (hΓ : Derivable X.rel (ctx Γ)) (hg : Generated Γ) {p q : BasePath (genGraph Γ) a b}
    {d e : Deriv (genComplex Γ) p q} :
    Connected X.rel Γ (.id (.id .base a.tm b.tm) (ctxPath Γ p) (ctxPath Γ q))
      (ctxDeriv Γ d) (ctxDeriv Γ e) ↔ DerivEq d e := by
  have hX' : ∀ ⦃a b⦄ (c c' : (genComplex Γ).Cell a b), (genComplex Γ).left c =
      (genComplex Γ).left c' → (genComplex Γ).right c = (genComplex Γ).right c' → c = c' := by
    rintro _ _ ⟨c⟩ c' h h'
    cases c' with | old c' =>
    exact congrArg _ (hX c c' (oldPath_injective Γ h) (oldPath_injective Γ h'))
  have key := connected_fromGen_iff hΓ hg (derivTerm_gen d).regular.2 (derivTerm_gen d)
    (derivTerm_gen e)
  simp only [Exp.tr, quote_tr] at key
  refine key.trans ?_
  rw [← genComplex_rel]
  exact ⟨derivEq_of_same₂_universe (X := genComplex Γ) (S := genFamilies Γ) hs hA hX',
    connected_of_derivEq (X := genComplex Γ)⟩

/-- **When every path between composites comes from a derivation.**  This is
`cells_generate_iff_generating` for all contexts of generators. -/
theorem generating_iff_open (hs : ¬ S.Sets) (hA : ¬ S.TriangleAll) :
    S.Generating ↔ ∀ (Γ : Ctx S), Derivable X.rel (ctx Γ) → Generated Γ →
      ∀ (a b : GenVertex Γ) (p q : BasePath (genGraph Γ) a b) (t : Tm S),
        Derivable X.rel (tm Γ t (.id (.id .base a.tm b.tm) (ctxPath Γ p) (ctxPath Γ q))) →
        ∃ d : Deriv (genComplex Γ) p q,
          Connected X.rel Γ (.id (.id .base a.tm b.tm) (ctxPath Γ p) (ctxPath Γ q))
            (ctxDeriv Γ d) t := by
  refine ⟨fun hS Γ hΓ hg a b p q t h => hS.exists_ctxDeriv hΓ hg h, fun H => ?_⟩
  let Γ : Ctx S := [.base]
  have hΓ : Derivable X.rel (ctx Γ) := .cons .nil (.base .nil)
  have hg : Generated Γ := Generated.nil.cons (.inl rfl)
  have := (cells_generate_iff_generating (X := genComplex Γ) (S := genFamilies Γ) hs hA
    (.var 0 .zero)).1 ?_
  · exact ⟨⟨this.triangle, this.extBeta⟩, this.codeTriangle, this.extTriangle, hA, hs,
      this.oneValueRule⟩
  intro a b p q t h
  rw [genComplex_rel] at h ⊢
  have h' := Derivable.fromGen hΓ h
  simp only [Exp.tr, quote_tr] at h'
  obtain ⟨d, hd⟩ := H Γ hΓ hg a b p q _ h'
  refine ⟨d, ?_⟩
  have key := connected_fromGen_iff hΓ hg (derivTerm_gen d).regular.2 (derivTerm_gen d) h
  simp only [Exp.tr, quote_tr] at key
  exact key.1 hd

end Cells

end ComputationalPaths.DependentPath
