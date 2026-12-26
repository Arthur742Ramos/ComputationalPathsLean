/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Apart
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.Exact
import ComputationalPaths.Path.TypeTheory.DependentPath.InterpretationLaws
import ComputationalPaths.Path.TypeTheory.DependentPath.PairElimination

/-!
# Paths between paths, for pairs with an elimination rule

Both theorems on paths between paths hold in the calculus where pairs have an elimination rule with
one computation path and no projections, and no rule for pairs is needed.

* `SplitOnly.cells_generate_iff`: when the cells of a 2-complex generate all closed paths between
  base paths.  The conditions are those for functions and a universe.  The triangle rule for pairs
  of `cells_generate_iff_generating` is not among them.
* `SplitOnly.cells_generate_of_not_functions`: without functions, a universe and the rule for sets
  there is no condition at all.
* `SplitOnly.derivations_apart_iff`: when the calculus keeps different derivations apart.
-/

namespace ComputationalPaths.DependentPath

open TypedPath TwoComplex Judgement

universe u

/-! ## The terms of derivations -/

section Terms

variable {G : TypedPath.Graph.{u}} {S : Families.{u} G}

theorem toSplit_quote {v w : G.Vertex} (p : BasePath G v w) :
    (quote S p).toSplit = quote S.withSplit p := Exp.keep_quote (S := S) p

/-- The term of a use of the laws, in the calculus with projections. -/
theorem toSplit_lawTerm {v w : G.Vertex} {p q : BasePath G v w} (s : Law p q) :
    (lawTerm S s).toSplit = lawTerm S.withSplit s := by
  induction s <;>
    simp_all only [lawTerm, quote, Exp.toSplit, Exp.keep, Exp.tr, Tm.symm_tr, Tm.trans_tr,
      Tm.compI_tr, Tm.compL_tr, Tm.compR_tr, Tm.assoc_tr, Tm.lunit_tr, Tm.runit_tr, Tm.rinv_tr,
      Tm.linv_tr, quote_tr, Interp.path_keep] <;> rfl

theorem noProj_lawTerm {v w : G.Vertex} {p q : BasePath G v w} (s : Law p q) :
    (lawTerm S s).NoProj := by
  induction s <;> simp only [lawTerm]
  all_goals
    no_proj [noProj_quote _, Tm.noProj_compI ?_ ?_ ?_ ?_ ?_ ?_,
      Tm.noProj_compL ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, Tm.noProj_compR ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      Tm.noProj_assoc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, Tm.noProj_lunit ?_ ?_ ?_ ?_,
      Tm.noProj_runit ?_ ?_ ?_ ?_, Tm.noProj_rinv ?_ ?_ ?_ ?_, Tm.noProj_linv ?_ ?_ ?_ ?_]

end Terms

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph}

/-- The term of a derivation, in the calculus with projections. -/
theorem toSplit_derivTerm {v w : X.graph.Vertex} {p q : BasePath X.graph v w} (d : Deriv X p q) :
    (derivTerm S d).toSplit = derivTerm S.withSplit d := by
  induction d with
  | law k => exact toSplit_lawTerm _
  | cell c => rfl
  | _ =>
    simp_all only [derivTerm, quote, Exp.toSplit, Exp.keep, Exp.tr, Tm.symm_tr, Tm.trans_tr,
      Tm.map_tr, quote_tr, Interp.path_keep, Interp.keep_wk, Interp.lift_vars]
    rfl

theorem noProj_derivTerm {v w : X.graph.Vertex} {p q : BasePath X.graph v w} (d : Deriv X p q) :
    (derivTerm S d).NoProj := by
  induction d with
  | law k => exact noProj_lawTerm _
  | cell c => trivial
  | _ => simp only [derivTerm]; no_proj [noProj_quote _]

namespace SplitOnly

/-! ## The cells generate all paths between paths -/

/-- `t` is a closed path from the base path `p` to the base path `q`, without projections. -/
abbrev IsPath₂ (S : Families.{u} X.graph) {v w : X.graph.Vertex} (p q : BasePath X.graph v w)
    (t : Tm S) : Prop :=
  Derivable X.rel (tm [] t (.id (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q)))

/-- Two closed paths from `p` to `q` are connected, without projections. -/
abbrev Same₂ (S : Families.{u} X.graph) {v w : X.graph.Vertex} (p q : BasePath X.graph v w)
    (s t : Tm S) : Prop :=
  Connected X.rel [] (.id (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q)) s t

variable {v w : X.graph.Vertex} {p q : BasePath X.graph v w}

/-- The type of the paths from `p` to `q` has no projections. -/
theorem noProj_pathTy₂ {S : Families.{u} X.graph} (p q : BasePath X.graph v w) :
    (.id (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q) : Ty S).NoProj :=
  ⟨⟨trivial, trivial, trivial⟩, noProj_quote p, noProj_quote q⟩

theorem same₂_iff {s t : Tm S} (hs : s.NoProj) (ht : t.NoProj) :
    Same₂ S p q s t ↔ DependentPath.Same₂ X.rel (.vertex v) (.vertex w) (quote S.withSplit p)
      (quote S.withSplit q) s.toSplit t.toSplit := by
  have h := connected_iff (R := X.rel)
    (A := .id (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q))
    (noProj_pathTy₂ p q) hs ht
  rw [show (Exp.id (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q)).toSplit =
    .id (.id .base (.vertex v) (.vertex w)) (quote S p).toSplit (quote S q).toSplit from rfl,
    toSplit_quote, toSplit_quote] at h
  exact h

/-- The closed paths between base paths are those without projections of the calculus with
projections. -/
theorem isPath₂_iff {t : Tm S} (ht : t.NoProj) :
    IsPath₂ S p q t ↔ DependentPath.IsPath₂ X.rel (.vertex v) (.vertex w)
      (quote S.withSplit p) (quote S.withSplit q) t.toSplit := by
  have e : (Exp.id (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q)).toSplit =
      .id (.id .base (.vertex v) (.vertex w)) (quote S.withSplit p) (quote S.withSplit q) := by
    rw [← toSplit_quote, ← toSplit_quote]; rfl
  constructor
  · intro h
    have h' := h.toSplit
    rwa [e] at h'
  · intro h
    have h' := Derivable.ofSplit_noProj ht.toSplit (noProj_pathTy₂ p q) h
    rwa [← e, Exp.ofSplit_toSplit, Exp.ofSplit_toSplit] at h'

/-- **When the cells generate all paths between paths, for pairs with an elimination rule.**  Take a
2-complex with a vertex, and a calculus without projections, where pairs have an elimination rule
with one computation path.  Every closed path between two base paths is connected to the term of a
derivation if and only if the calculus has the rule for sets, or it has

* a value rule for extensionality if it has functions, their law if it has both, and the triangle
  rule for the expansion path if it has that path next to the value rule `fnExtBeta`,
* the triangle rule for codes if it has a universe.

No rule for pairs is needed: compare `cells_generate_iff_sets_or_generating`. -/
theorem cells_generate_iff (v₀ : X.graph.Vertex) :
    (∀ {v w : X.graph.Vertex} {p q : BasePath X.graph v w} {t : Tm S}, IsPath₂ S p q t →
      ∃ d : Deriv X p q, Same₂ S p q (derivTerm S d) t) ↔
      S.Sets ∨ (S.Functions → (S.ExtBeta ∨ S.ExtRefl) ∧
        (S.ExtBeta → S.ExtRefl → S.ExtReflTriangle) ∧ (S.ExtBeta → S.ExtEta → S.ExtTriangle)) ∧
          (S.Universe → S.CodeTriangle) := by
  constructor
  · intro h
    by_cases hS : S.Sets
    · exact .inl hS
    · obtain ⟨hE, hU, hO, hT⟩ := Families.rules_of_cells_generate_noProj (S := S.withSplit) hS
        (fun h => h) v₀ fun {v w p q t} ht k => by
          have ht' : t.ofSplit.NoProj :=
            (Derivable.ofSplit_noProj ht (noProj_pathTy₂ p q) k).noProj.2.1
          rw [← Exp.toSplit_ofSplit t] at k ⊢
          obtain ⟨d, hd⟩ := h ((isPath₂_iff ht').2 k)
          have := (same₂_iff (noProj_derivTerm d) ht').1 hd
          rw [toSplit_derivTerm] at this
          exact ⟨d, this⟩
      exact .inr ⟨fun hF => ⟨hE hF, hO hF, hT hF⟩, hU⟩
  · intro h v w p q t ht
    have h' : S.withSplit.Sets ∨ S.withSplit.Generating := by
      by_cases hS : S.Sets
      · exact .inl hS
      · obtain ⟨hF, hU⟩ := h.resolve_left hS
        exact .inr ⟨⟨trivial, fun k => (hF k).1⟩, hU, fun k => (hF k).2.2, fun h => h, hS,
          fun k => (hF k).2.1⟩
    obtain ⟨d, hd⟩ := (cells_generate_iff_sets_or_generating (S := S.withSplit) (fun h => h) v₀).2
      h' ((isPath₂_iff ht.noProj.2.1).1 ht)
    refine ⟨d, (same₂_iff (noProj_derivTerm d) ht.noProj.2.1).2 ?_⟩
    rw [toSplit_derivTerm]
    exact hd

/-- **Pairs with an elimination rule need no rule.**  Without functions and a universe, every closed
path between two base paths is connected to the term of a derivation. -/
theorem cells_generate_of_not_functions (hF : ¬ S.Functions) (hU : ¬ S.Universe) {t : Tm S}
    (h : IsPath₂ S p q t) : ∃ d : Deriv X p q, Same₂ S p q (derivTerm S d) t :=
  (cells_generate_iff v).2 (.inr ⟨fun h => absurd h hF, fun h => absurd h hU⟩) h

/-! ## The calculus keeps derivations apart -/

/-- **When derivations stay apart, for pairs with an elimination rule.**  In a calculus without the
rule for sets, connected terms come from equal derivations if and only if no two cells have the same
sides. -/
theorem derivations_apart_iff (hS : ¬ S.Sets) :
    (∀ {v w : X.graph.Vertex} {p q : BasePath X.graph v w} {d e : Deriv X p q},
      Same₂ S p q (derivTerm S d) (derivTerm S e) → DerivEq d e) ↔
      ∀ ⦃a b⦄ (c c' : X.Cell a b), X.left c = X.left c' → X.right c = X.right c' → c = c' := by
  rw [← derivations_apart_iff_universe (S := S.withSplit) hS (fun h => h)]
  have k : ∀ {v w : X.graph.Vertex} {p q : BasePath X.graph v w} (d e : Deriv X p q),
      Same₂ S p q (derivTerm S d) (derivTerm S e) ↔ DependentPath.Same₂ X.rel (.vertex v)
        (.vertex w) (quote S.withSplit p) (quote S.withSplit q) (derivTerm S.withSplit d)
          (derivTerm S.withSplit e) := fun d e => by
    rw [same₂_iff (noProj_derivTerm d) (noProj_derivTerm e), toSplit_derivTerm, toSplit_derivTerm]
  exact ⟨fun h _ _ _ _ _ _ s => h ((k _ _).2 s), fun h _ _ _ _ _ _ s => h ((k _ _).1 s)⟩

end SplitOnly

end ComputationalPaths.DependentPath
