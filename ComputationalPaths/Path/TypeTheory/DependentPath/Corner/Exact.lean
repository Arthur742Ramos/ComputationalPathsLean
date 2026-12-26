/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.BothRules
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.ClosedPaths
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.CoreTerms
import ComputationalPaths.Path.TypeTheory.DependentPath.SetRule
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseExact

/-!
# The exact condition, with functions and a universe

`cells_generate_iff_generating`: take a 2-complex with a vertex, and a calculus without the rule
for sets and without a triangle for every term.  It may have numbers.  The cells generate all closed
paths between base paths if and only if the calculus has the triangle rule for pairs, exactly one
of the two value rules for extensionality if it has functions, and the triangle rule for codes if it
has a universe.  So for functions `cells_generate_iff_one_value_rule` says: the rule `fnExtBeta` or
the simple rule `fnExtRefl`, but not both.

One direction is `Families.Generating.exists_derivTerm`.  For the other one, a missing rule allows
a twist, and then the area of one of the closed paths in `ClosedPaths.lean` is changed by it,
or that of `BothRules.lean` if the calculus has both value rules,
while the area of the term of a derivation is not (`ar_generated`,
`Families.rules_of_cells_generate`).

With the rule for sets the cells always generate these paths, so
`cells_generate_iff_sets_or_generating` has no assumption on that rule.

`cells_generate_iff_of_not_functions` has the case without functions, and
`cells_generate_iff_coherent` the case without a universe.
-/

namespace ComputationalPaths.DependentPath.Corner

universe u v w
open TypedPath TwoComplex

section
variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}
variable {H A : Type v} [Group H] [AddCommGroup A] [DistribMulAction H A]
variable {D : Dat G H A} {num : {a b : G.Vertex} → BasePath G a b → BasePath G a b → A}
variable {ρ : Env.{v + 1} St.one}

theorem exists_ar (hI : (D.J num S).Good S R) (hT : ¬ S.TriangleAll) (hS : ¬ S.Sets)
    {a b : G.Vertex} {p q : BasePath G a b} {t : Exp S .tm}
    (h : IsPath₂ R (.vertex a) (.vertex b) (quote S p) (quote S q) t) (ρ : Env.{v + 1} St.one) :
    ∃ m, HasAr D num ρ t (D.qv S p) (D.qv S q) m := by
  obtain ⟨X, x, hX, hx⟩ := sound hI hT hS h ρ (fun i A l => nomatch l)
  cases Ev.uniq (k := .ty) hX (.id (ev_LT a b) (D.ev_qv num p ρ) (D.ev_qv num q ρ))
  exact ⟨_, x, hx, rfl⟩

theorem ar_generated {X : TwoComplex.{u}} {S : Families.{u} X.graph} {D D' : Dat X.graph H A}
    {num : {a b : X.graph.Vertex} → BasePath X.graph a b → BasePath X.graph a b → A}
    (hD : @D'.ho = @D.ho) (hI : (D.J num S).Good S X.rel) (hI' : (D'.J num S).Good S X.rel)
    (hT : ¬ S.TriangleAll) (hS : ¬ S.Sets)
    {a b : X.graph.Vertex} {p q : BasePath X.graph a b}
    {t : Exp S .tm} {d : Deriv X p q} (h : Same₂ X.rel (.vertex a) (.vertex b) (quote S p)
      (quote S q) (derivTerm S d) t) {e f e' f' : Sec (LT H A St.one).fm.toPre} {n n' : A}
    (hn : HasAr D num ρ t e f n) (hn' : HasAr D' num ρ t e' f' n') : n = n' := by
  obtain ⟨m, hm⟩ := exists_ar hI hT hS (derivTerm_isPath (S := S) d) ρ
  exact (hm.eq_of_same hI hT hS h hn).symm.trans
    ((hm.core hD (core_derivTerm d)).eq_of_same hI' hT hS h hn')

/-- The data with constant edges and three of the twists. -/
def D₃ (G : Graph.{u}) (p f c : ZMod 2) : Dat G PUnit.{1} (ZMod 2) :=
  { ho := fun _ => 1, aP := p, aF := f, aC := c, aV := 0, hP := fun _ => rfl,
    hF := fun _ => rfl, hC := fun _ => rfl, hV := fun _ => rfl }

theorem D₃_good {p f c : ZMod 2} (hP : S.Triangle → p = 0) (hF : S.ExtBeta ∨ S.ExtRefl → f = 0)
    (hC : S.CodeTriangle → c = 0) :
    ((D₃ G p f c).J (fun _ _ => 0) S).Good S R := Dat.good _ _ (fun _ => rfl) hP hF hC

end

end Corner

open TypedPath TwoComplex Plot Corner in
/-- **Each of the three rules is needed.**  Take a 2-complex with a vertex, and a calculus without
the rule for sets and without a triangle of its own for every term.  It may have functions, a
universe and numbers.  If every closed path between two base paths is connected to the term of a
derivation, then the calculus has the triangle rule for pairs, a value rule for extensionality if it
has functions, and the triangle rule for codes if it has a universe.  And if it has functions, it
does not have both value rules. -/
theorem Families.rules_of_cells_generate {X : TwoComplex.{u}} {S : Families.{u} X.graph}
    (hS : ¬ S.Sets) (hA : ¬ S.TriangleAll) (v₀ : X.graph.Vertex)
    (h : ∀ {v w : X.graph.Vertex} {p q : BasePath X.graph v w} {t : Tm S},
      IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t → ∃ d : Deriv X p q,
        Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d) t) :
    S.Coherent ∧ (S.Universe → S.CodeTriangle) ∧
      (S.Functions → ¬ (S.ExtBeta ∧ S.ExtRefl)) := by
  have ρ : Corner.Env.{1} St.one := ev₀ St.one
  have h₀ : ((D₃ X.graph 0 0 0).J (fun _ _ => 0) S).Good S X.rel :=
    D₃_good (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  refine ⟨⟨?_, fun hF => ?_⟩, fun hU => ?_, fun hF ⟨hB, hR⟩ => ?_⟩
  · by_contra hT
    have h₁ : ((D₃ X.graph 1 0 0).J (fun _ _ => 0) S).Good S X.rel :=
      D₃_good (fun h => absurd h hT) (fun _ => rfl) (fun _ => rfl)
    obtain ⟨d, hd⟩ := h (etaSquare_ok v₀)
    have hB : EvF (S := S) ((D₃ X.graph 0 0 0).J (fun _ _ => 0) S) ρ (LT PUnit (ZMod 2) St.one)
      .base ((LT PUnit (ZMod 2) St.one).const (BT PUnit (ZMod 2) St.one)) := fun _ _ => .base
    obtain ⟨q, hq⟩ := ev_obsBeta (ev_LT v₀ v₀) hB
      (s := Plot.reflPair S v₀) (.pair (ev_ka v₀) hB .vertex)
    have k := (Tm.core_obsBeta (S := S) (c₀ := True)
        (Y := .sig (Plot.loops S v₀) .base) (B := .base)
      (s := Plot.reflPair S v₀) (h := Tm.pairVars .base)
      ⟨⟨trivial, trivial, trivial⟩, trivial⟩ trivial (Tm.core_pairVars trivial)
      ⟨trivial, trivial, trivial⟩)
    have e := ar_generated (D := D₃ X.graph 1 0 0) (D' := D₃ X.graph 0 0 0) rfl h₁ h₀ hA hS hd
      (etaSquare_ar v₀ (ev_core (D := D₃ X.graph 0 0 0) (D' := D₃ X.graph 1 0 0) rfl k hq))
          (etaSquare_ar v₀ hq)
    exact (show (1 : ZMod 2) ≠ 0 by decide) (add_left_cancel e)
  · by_contra hE
    have h₁ : ((D₃ X.graph 0 1 0).J (fun _ _ => 0) S).Good S X.rel :=
      D₃_good (fun _ => rfl) (fun h => absurd h hE) (fun _ => rfl)
    obtain ⟨d, hd⟩ := h (extSquare_ok hF v₀)
    exact (show (1 : ZMod 2) ≠ 0 by decide) (ar_generated (D := D₃ X.graph 0 1 0)
      (D' := D₃ X.graph 0 0 0) (ρ := ρ) rfl h₁ h₀ hA hS hd (extSquare_ar v₀) (extSquare_ar v₀))
  · by_contra hC
    have h₁ : ((D₃ X.graph 0 0 1).J (fun _ _ => 0) S).Good S X.rel :=
      D₃_good (fun _ => rfl) (fun _ => rfl) (fun h => absurd h hC)
    obtain ⟨d, hd⟩ := h (packLoop_ok (R := X.rel) hU v₀)
    exact (show (1 : ZMod 2) ≠ 0 by decide) (ar_generated (D := D₃ X.graph 0 0 1)
      (D' := D₃ X.graph 0 0 0) (ρ := ρ) rfl h₁ h₀ hA hS hd (packLoop_ar v₀) (packLoop_ar v₀))
  · obtain ⟨d, hd⟩ := h (bothRules_ok (R := X.rel) hF v₀ hB hR)
    obtain ⟨n, hn⟩ := bothRules_ar (ρ := ρ) h₀ hA hS hF v₀ hB hR
    have h₁ : (((D₃ X.graph 0 0 0).turn 1 fun _ => rfl).J (fun _ _ => 0) S).Good S X.rel :=
      Dat.good _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    have e := ar_generated (D := (D₃ X.graph 0 0 0).turn 1 fun _ => rfl)
      (D' := (D₃ X.graph 0 0 0).turn 0 fun _ => rfl) (ρ := ρ) rfl h₁ h₀ hA hS hd (hn 1 _) (hn 0 _)
    exact (show (1 : ZMod 2) ≠ 0 by decide) (sub_right_injective e)

open TypedPath TwoComplex in
/-- **When the cells generate all paths between paths, with functions and a universe.**  Take a
2-complex with a vertex, and a calculus without the rule for sets and without a triangle of its own
for every term.  It may have numbers.  Every closed path between two base paths is connected to the
term of a derivation if and only if the calculus has the triangle rule for pairs, exactly one of the
two value rules for extensionality if it has functions, and the triangle rule for codes if it has a
universe.  Numbers need no rule of their own.  -/
theorem cells_generate_iff_generating {X : TwoComplex.{u}} {S : Families.{u} X.graph}
    (hS : ¬ S.Sets) (hA : ¬ S.TriangleAll) (v₀ : X.graph.Vertex) :
    (∀ {v w : X.graph.Vertex} {p q : BasePath X.graph v w} {t : Tm S},
      IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t → ∃ d : Deriv X p q,
        Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d) t) ↔
      S.Generating := by
  refine ⟨fun h => ?_, fun h _ _ _ _ _ t => h.exists_derivTerm t⟩
  obtain ⟨hC, hU, hE⟩ := Families.rules_of_cells_generate hS hA v₀ h
  exact ⟨hC, hU, hA, hS, hE⟩

open TypedPath TwoComplex in
/-- **One value rule for extensionality, and not two.**  Take a 2-complex with a vertex, and a
calculus with functions, with the triangle rule for pairs and, if it has a universe, the triangle
rule for codes.  It has neither the rule for sets nor a triangle of its own for every term.  Every
closed path between two base paths is connected to the term of a derivation if and only if the
calculus has exactly one of the two value rules: `fnExtBeta` for all families of paths, or
`fnExtRefl` for the trivial family. -/
theorem cells_generate_iff_one_value_rule {X : TwoComplex.{u}} {S : Families.{u} X.graph}
    (hF : S.Functions) (hT : S.Triangle) (hC : S.Universe → S.CodeTriangle) (hS : ¬ S.Sets)
    (hA : ¬ S.TriangleAll) (v₀ : X.graph.Vertex) :
    (∀ {v w : X.graph.Vertex} {p q : BasePath X.graph v w} {t : Tm S},
      IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t → ∃ d : Deriv X p q,
        Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d) t) ↔
      (S.ExtBeta ∨ S.ExtRefl) ∧ ¬ (S.ExtBeta ∧ S.ExtRefl) :=
  (cells_generate_iff_generating hS hA v₀).trans
    ⟨fun h => ⟨h.extBeta hF, h.oneValueRule hF⟩,
      fun h => ⟨⟨hT, fun _ => h.1⟩, hC, hA, hS, fun _ => h.2⟩⟩

open TypedPath TwoComplex in
/-- **The same with the rule for sets.**  With that rule the cells always generate all closed paths
between base paths, because any two of them are connected.  So among the calculi without a
triangle of its own for every term, exactly those with the rule for sets or with the three
rules of `Families.Generating`, have this property. -/
theorem cells_generate_iff_sets_or_generating {X : TwoComplex.{u}} {S : Families.{u} X.graph}
    (hA : ¬ S.TriangleAll) (v₀ : X.graph.Vertex) :
    (∀ {v w : X.graph.Vertex} {p q : BasePath X.graph v w} {t : Tm S},
      IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t → ∃ d : Deriv X p q,
        Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d) t) ↔
      S.Sets ∨ S.Generating := by
  by_cases hS : S.Sets
  · refine ⟨fun _ => .inl hS, fun _ v w p q t h => ?_⟩
    obtain ⟨d⟩ := nonempty_deriv_iff.2 (TwoPath.nonempty_iff.1 ⟨.mk t h⟩)
    exact ⟨d, .two_path hS trivial (derivTerm_isPath d) h⟩
  · exact (cells_generate_iff_generating hS hA v₀).trans ⟨.inr, fun h => h.resolve_left hS⟩

end ComputationalPaths.DependentPath
