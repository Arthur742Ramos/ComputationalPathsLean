/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.BothRules
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.ClosedPaths
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.CoreTerms
import ComputationalPaths.Path.TypeTheory.DependentPath.Corner.ExpansionLoop
import ComputationalPaths.Path.TypeTheory.DependentPath.SetRule
import ComputationalPaths.Path.TypeTheory.DependentPath.SplitOnly
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseExact

/-!
# The exact condition, with functions and a universe

`cells_generate_iff_generating`: take a 2-complex with a vertex, and a calculus without the rule
for sets and without a triangle for every term.  It may have numbers.  The cells generate all closed
paths between base paths if and only if the calculus has the triangle rule for pairs, a value rule
for extensionality if it has functions, and the triangle rule for codes if it has a universe.  If it
has both value rules, it also needs their law `fnExtReflTriangle`, and if it has the expansion path
of extensionality next to the rule `fnExtBeta`, it also needs the triangle rule that relates the
two.

For functions `cells_generate_iff_one_value_rule` says: without the law, the rule `fnExtBeta` or the
simple rule `fnExtRefl`, but not both.  With both rules `cells_generate_iff_extReflTriangle` says:
their law is needed and enough.  With the expansion path `cells_generate_iff_extTriangle` says: its
triangle rule `fnExtTriangle` is needed and enough.

One direction is `Families.Generating.exists_derivTerm`.  For the other one, a missing rule allows
a twist, and then the area of one of the closed paths in `ClosedPaths.lean` is changed by it,
or that of `BothRules.lean` if the calculus has both value rules without their law
(`bothRules_not_derivation`), or that of `ExpansionLoop.lean` if it has the expansion path without
its triangle rule (`expansionLoop_not_derivation`).  The area of the term of a derivation does not
change (`ar_generated`, `Families.rules_of_cells_generate`).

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

/-- The data with constant edges and three of the twists.  The other two are zero. -/
def D₃ (G : Graph.{u}) (p f c : ZMod 2) : Dat G PUnit.{1} (ZMod 2) :=
  { ho := fun _ => 1, aP := p, aF := f, aC := c, aV := 0, aE := 0, hP := fun _ => rfl,
    hF := fun _ => rfl, hC := fun _ => rfl, hV := fun _ => rfl, hE := fun _ => rfl }

theorem D₃_good {p f c : ZMod 2} (hP : S.Triangle → p = 0) (hF : S.ExtBeta ∨ S.ExtRefl → f = 0)
    (hC : S.CodeTriangle → c = 0) :
    ((D₃ G p f c).J (fun _ _ => 0) S).Good S R :=
  Dat.good _ _ (fun _ => rfl) hP hF hC (fun _ => rfl) fun _ => rfl

end

end Corner

open TypedPath TwoComplex Plot Corner in
/-- **The expansion path without its triangle rule gives a closed path that no derivation gives.**
Take a calculus with functions, the value rule `fnExtBeta` and the expansion path `fnExtEta`, but
without the rule `fnExtTriangle`.  Then `expansionLoop S v` is a closed path from `refl v` to itself
(`Plot.expansionLoop_ok`) that is not connected to the term of any derivation from the cells.  So
over a complex without cells it is not connected to the trivial path.  Only `Plot.expansionLoop_ok`
uses the functions, the value rule and the expansion path, so they are not hypotheses here. -/
theorem expansionLoop_not_derivation {X : TwoComplex.{u}} {S : Families.{u} X.graph}
    (hS : ¬ S.Sets) (hA : ¬ S.TriangleAll) (hT : ¬ S.ExtTriangle) {v : X.graph.Vertex}
    (d : Deriv X (.refl v) (.refl v)) :
    ¬ Same₂ X.rel (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v)) (derivTerm S d)
      (expansionLoop S v) := fun hd => by
  have ρ : Corner.Env.{1} St.one := ev₀ St.one
  -- the data where the step `fnExtEta` has the twist `a`
  let D : ZMod 2 → Dat X.graph PUnit.{1} (ZMod 2) := fun a =>
    { D₃ X.graph 0 0 0 with aE := a, hE := fun _ => rfl }
  have hg : ∀ a, ((D a).J (fun _ _ => 0) S).Good S X.rel := fun a =>
    Dat.good _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun h => absurd h hT) fun _ => rfl
  have ha : ∀ a, HasAr (D a) (fun _ _ => 0) ρ (expansionLoop S v) (ka _) (ka _) (a - 0) :=
    fun a => expansionLoop_ar (D := D a) (twB_zero _ _ rfl) v 0 fun _ => rfl
  have e := ar_generated (D := D 1) (D' := D 0) (ρ := ρ) rfl (hg 1) (hg 0) hA hS hd (ha 1) (ha 0)
  exact (show (1 : ZMod 2) ≠ 0 by decide) (sub_left_injective e)

open TypedPath TwoComplex Plot Corner in
/-- **Both value rules without their law give a closed path that no derivation gives.**  Take a
calculus with functions and both value rules `fnExtBeta` and `fnExtRefl`, but without the law
`fnExtReflTriangle`.  Then `bothRules S v` is a closed path from `refl v` to itself
(`Plot.bothRules_ok`) that is not connected to the term of any derivation from the cells. -/
theorem bothRules_not_derivation {X : TwoComplex.{u}} {S : Families.{u} X.graph}
    (hS : ¬ S.Sets) (hA : ¬ S.TriangleAll) (hF : S.Functions) (hB : S.ExtBeta) (hR : S.ExtRefl)
    (hT : ¬ S.ExtReflTriangle) {v : X.graph.Vertex} (d : Deriv X (.refl v) (.refl v)) :
    ¬ Same₂ X.rel (.vertex v) (.vertex v) (quote S (.refl v)) (quote S (.refl v)) (derivTerm S d)
      (bothRules S v) := fun hd => by
  have ρ : Corner.Env.{1} St.one := ev₀ St.one
  have h₀ : ((D₃ X.graph 0 0 0).J (fun _ _ => 0) S).Good S X.rel :=
    D₃_good (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨n, hn⟩ := bothRules_ar (ρ := ρ) h₀ hA hS hF v hB hR
  have h₁ : (((D₃ X.graph 0 0 0).turn 1 fun _ => rfl).J (fun _ _ => 0) S).Good S X.rel :=
    Dat.good _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      fun h => absurd h hT
  have e := ar_generated (D := (D₃ X.graph 0 0 0).turn 1 fun _ => rfl)
    (D' := (D₃ X.graph 0 0 0).turn 0 fun _ => rfl) (ρ := ρ) rfl h₁ h₀ hA hS hd (hn 1 _) (hn 0 _)
  exact (show (1 : ZMod 2) ≠ 0 by decide) (sub_right_injective e)

section NoProj
variable {G : TypedPath.Graph.{u}} {S : Families.{u} G}

theorem Tm.noProj_moved {A : Ty S} {w u u' w' c c' p : Tm S} (hA : A.NoProj) (hw : w.NoProj)
    (hu : u.NoProj) (hu' : u'.NoProj) (hw' : w'.NoProj) (hc : c.NoProj) (hc' : c'.NoProj)
    (hp : p.NoProj) : (Tm.moved A w u u' w' c c' p).NoProj := by
  unfold Tm.moved; no_proj []

theorem Tm.noProj_valueCenter {A B : Ty S} {f a q s : Tm S} (hA : A.NoProj) (hB : B.NoProj)
    (hf : f.NoProj) (ha : a.NoProj) (hq : q.NoProj) (hs : s.NoProj) :
    (Tm.valueCenter A B f a q s).NoProj := by
  unfold Tm.valueCenter Tm.valueAlong Tm.valueRefl
  no_proj [Tm.noProj_valueAt ?_ ?_ ?_ ?_ ?_, Tm.noProj_reflFam ?_ ?_ ?_]

open TypedPath Plot Corner in
/-- The closed paths between paths that show which rules are needed for functions and a universe.
They have no projections. -/
theorem noProj_witnesses (v : G.Vertex) :
    (extSquare S v).NoProj ∧ (packLoop S v).NoProj ∧
      (bothRules S v).NoProj ∧ (expansionLoop S v).NoProj := by
  have hb : (.base : Ty S).NoProj := trivial
  have hv : (.vertex v : Tm S).NoProj := trivial
  have hf : (constFn S v).NoProj := ⟨trivial, trivial, trivial⟩
  have hc : (constVal S v).NoProj := ⟨hf, trivial⟩
  have hL : (constLoops S v).NoProj := ⟨trivial, hc, hc⟩
  have hr := Tm.noProj_reflFam hb hb hf
  have hk : (toRefl S v).NoProj := ⟨⟨hf, trivial⟩, trivial⟩
  have ho : (loops₂ S).NoProj := ⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩
  have hE : (extVal S v).NoProj := Tm.noProj_valueAt hb hf hf ⟨trivial, trivial, hf, hf, hr⟩ hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold extSquare
    no_proj [Tm.noProj_moved ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, Tm.noProj_valueAt ?_ ?_ ?_ ?_ ?_]
  · unfold packLoop Tm.packLoop Tm.packTurn
    no_proj [Tm.noProj_unpackEta ?_ ?_]
  · exact Tm.noProj_transport ho hc hv ⟨trivial, trivial⟩ (Tm.noProj_moved hL hc ⟨hr, hv⟩ ⟨hr, hv⟩
      hc hk hk (Tm.noProj_trans hL ⟨hr, hv⟩ hE ⟨hr, hv⟩ (Tm.noProj_symm hL hE ⟨hr, hv⟩
        ⟨trivial, trivial, hf, hf, hr, hv⟩) (Tm.noProj_valueCenter hb hb hf hv
          ⟨trivial, trivial, hf, hf, hr⟩ ⟨trivial, trivial, hf⟩)))
  · have hR : (.refl (constFn S v) : Tm S).NoProj := hf
    have hV := Tm.noProj_values hb hb hf hf hR
    have h₁ := Tm.noProj_valueAt hb hf hf hR hv
    have h₂ : (extAt S v).NoProj :=
      Tm.noProj_valueAt hb hf hf ⟨trivial, trivial, hf, hf, hV⟩ hv
    have hB : (reflAtBeta S v).NoProj := ⟨by no_proj [], hf, hc⟩
    exact Tm.noProj_transport ho hc hv ⟨trivial, trivial⟩ (Tm.noProj_moved hL hc h₁ h₁ hc hB hB
      (Tm.noProj_trans hL h₁ h₂ h₁ (Tm.noProj_symm hL h₂ h₁
        (Tm.noProj_extEtaBeta hb hb hf hf hR hv)) (Tm.noProj_extEta hb hb hf hf hR hv)))

end NoProj

open TypedPath TwoComplex Plot Corner in
/-- **Each of the rules for functions and a universe is needed**, already for the closed paths
without projections.  Take a 2-complex with a vertex, and a calculus without the rule for sets and
without a triangle of its own for every term.  If every closed path without projections between two
base paths is connected to the term of a derivation, then the calculus has a value rule for
extensionality if it has functions, and the triangle rule for codes if it has a universe.  And if it
has functions, then with both value rules it has their law, and with the value rule `fnExtBeta` and
the expansion path it has the triangle rule between them. -/
theorem Families.rules_of_cells_generate_noProj {X : TwoComplex.{u}} {S : Families.{u} X.graph}
    (hS : ¬ S.Sets) (hA : ¬ S.TriangleAll) (v₀ : X.graph.Vertex)
    (h : ∀ {v w : X.graph.Vertex} {p q : BasePath X.graph v w} {t : Tm S}, t.NoProj →
      IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t → ∃ d : Deriv X p q,
        Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d) t) :
    (S.Functions → S.ExtBeta ∨ S.ExtRefl) ∧ (S.Universe → S.CodeTriangle) ∧
      (S.Functions → S.ExtBeta → S.ExtRefl → S.ExtReflTriangle) ∧
      (S.Functions → S.ExtBeta → S.ExtEta → S.ExtTriangle) := by
  have ρ : Corner.Env.{1} St.one := ev₀ St.one
  have h₀ : ((D₃ X.graph 0 0 0).J (fun _ _ => 0) S).Good S X.rel :=
    D₃_good (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨n₁, n₂, n₃, n₄⟩ := noProj_witnesses (S := S) v₀
  refine ⟨fun hF => ?_, fun hU => ?_, fun hF hB hR => ?_, fun hF hB hη => ?_⟩
  · by_contra hE
    have h₁ : ((D₃ X.graph 0 1 0).J (fun _ _ => 0) S).Good S X.rel :=
      D₃_good (fun _ => rfl) (fun h => absurd h hE) (fun _ => rfl)
    obtain ⟨d, hd⟩ := h n₁ (extSquare_ok hF v₀)
    exact (show (1 : ZMod 2) ≠ 0 by decide) (ar_generated (D := D₃ X.graph 0 1 0)
      (D' := D₃ X.graph 0 0 0) (ρ := ρ) rfl h₁ h₀ hA hS hd (extSquare_ar v₀) (extSquare_ar v₀))
  · by_contra hC
    have h₁ : ((D₃ X.graph 0 0 1).J (fun _ _ => 0) S).Good S X.rel :=
      D₃_good (fun _ => rfl) (fun _ => rfl) (fun h => absurd h hC)
    obtain ⟨d, hd⟩ := h n₂ (packLoop_ok (R := X.rel) hU v₀)
    exact (show (1 : ZMod 2) ≠ 0 by decide) (ar_generated (D := D₃ X.graph 0 0 1)
      (D' := D₃ X.graph 0 0 0) (ρ := ρ) rfl h₁ h₀ hA hS hd (packLoop_ar v₀) (packLoop_ar v₀))
  · by_contra hT
    obtain ⟨d, hd⟩ := h n₃ (bothRules_ok (R := X.rel) hF v₀ hB hR)
    exact bothRules_not_derivation hS hA hF hB hR hT d hd
  · by_contra hT
    obtain ⟨d, hd⟩ := h n₄ (expansionLoop_ok (R := X.rel) hF v₀ hB hη)
    exact expansionLoop_not_derivation hS hA hT d hd

open TypedPath TwoComplex Plot Corner in
/-- **Each of the rules is needed.**  Take a 2-complex with a vertex, and a calculus without
the rule for sets and without a triangle of its own for every term.  It may have functions, a
universe and numbers.  If every closed path between two base paths is connected to the term of a
derivation, then the calculus has the triangle rule for pairs, a value rule for extensionality if it
has functions, and the triangle rule for codes if it has a universe.  And if it has functions, then
with both value rules it has their law, and with the value rule `fnExtBeta` and the expansion path
it has the triangle rule between them. -/
theorem Families.rules_of_cells_generate {X : TwoComplex.{u}} {S : Families.{u} X.graph}
    (hS : ¬ S.Sets) (hA : ¬ S.TriangleAll) (v₀ : X.graph.Vertex)
    (h : ∀ {v w : X.graph.Vertex} {p q : BasePath X.graph v w} {t : Tm S},
      IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t → ∃ d : Deriv X p q,
        Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d) t) :
    S.Coherent ∧ (S.Universe → S.CodeTriangle) ∧
      (S.Functions → S.ExtBeta → S.ExtRefl → S.ExtReflTriangle) ∧
      (S.Functions → S.ExtBeta → S.ExtEta → S.ExtTriangle) := by
  have ρ : Corner.Env.{1} St.one := ev₀ St.one
  have h₀ : ((D₃ X.graph 0 0 0).J (fun _ _ => 0) S).Good S X.rel :=
    D₃_good (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hE, hU⟩ := Families.rules_of_cells_generate_noProj hS hA v₀ fun _ => h
  refine ⟨⟨?_, hE⟩, hU⟩
  by_contra hT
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

open TypedPath TwoComplex in
/-- **When the cells generate all paths between paths, with functions and a universe.**  Take a
2-complex with a vertex, and a calculus without the rule for sets and without a triangle of its own
for every term.  It may have numbers.  Every closed path between two base paths is connected to the
term of a derivation if and only if the calculus has the triangle rule for pairs, a value rule for
extensionality if it has functions, and the triangle rule for codes if it has a universe.  With
functions and both value rules it must have their law `fnExtReflTriangle` too.  With functions, the
value rule `fnExtBeta` and the expansion path `fnExtEta` it must have the triangle rule
`fnExtTriangle` too.  Numbers need no rule of their own.  -/
theorem cells_generate_iff_generating {X : TwoComplex.{u}} {S : Families.{u} X.graph}
    (hS : ¬ S.Sets) (hA : ¬ S.TriangleAll) (v₀ : X.graph.Vertex) :
    (∀ {v w : X.graph.Vertex} {p q : BasePath X.graph v w} {t : Tm S},
      IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t → ∃ d : Deriv X p q,
        Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d) t) ↔
      S.Generating := by
  refine ⟨fun h => ?_, fun h _ _ _ _ _ t => h.exists_derivTerm t⟩
  obtain ⟨hC, hU, hE, hT⟩ := Families.rules_of_cells_generate hS hA v₀ h
  exact ⟨hC, hU, hT, hA, hS, hE⟩

open TypedPath TwoComplex in
/-- **One value rule for extensionality, and not two.**  Take a 2-complex with a vertex, and a
calculus with functions, with the triangle rule for pairs and, if it has a universe, the triangle
rule for codes.  It has neither the rule for sets nor a triangle of its own for every term, and it
does not have the law `fnExtReflTriangle` for the two value rules.  Every closed path between two
base paths is connected to the term of a derivation if and only if the calculus has exactly one of
the two value rules: `fnExtBeta` for all families of paths, or `fnExtRefl` for the trivial family.
Here a calculus with `fnExtBeta` and the expansion path is assumed to have the triangle rule for the
two. -/
theorem cells_generate_iff_one_value_rule {X : TwoComplex.{u}} {S : Families.{u} X.graph}
    (hF : S.Functions) (hT : S.Triangle) (hC : S.Universe → S.CodeTriangle) (hS : ¬ S.Sets)
    (hA : ¬ S.TriangleAll) (hη : S.ExtBeta → S.ExtEta → S.ExtTriangle)
    (hL : ¬ S.ExtReflTriangle) (v₀ : X.graph.Vertex) :
    (∀ {v w : X.graph.Vertex} {p q : BasePath X.graph v w} {t : Tm S},
      IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t → ∃ d : Deriv X p q,
        Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d) t) ↔
      (S.ExtBeta ∨ S.ExtRefl) ∧ ¬ (S.ExtBeta ∧ S.ExtRefl) :=
  (cells_generate_iff_generating hS hA v₀).trans
    ⟨fun h => ⟨h.extBeta hF, fun k => hL (h.oneValueRule hF k.1 k.2)⟩,
      fun h => ⟨⟨hT, fun _ => h.1⟩, hC, fun _ => hη, hA, hS, fun _ hB hR => absurd ⟨hB, hR⟩ h.2⟩⟩

open TypedPath TwoComplex in
/-- **With both value rules, their law is needed and enough.**  Take a 2-complex with a vertex, and
a calculus with functions and both value rules `fnExtBeta` and `fnExtRefl`, with the triangle rule
for pairs and, if it has a universe, the triangle rule for codes.  It has neither the rule for sets
nor a triangle of its own for every term.  Every closed path between two base paths is connected to
the term of a derivation if and only if the calculus has the law `fnExtReflTriangle`: for the family
of the trivial paths, the step `fnExtBeta` is the path that the simple value rule gives.  Here a
calculus with the expansion path is assumed to have its triangle rule. -/
theorem cells_generate_iff_extReflTriangle {X : TwoComplex.{u}} {S : Families.{u} X.graph}
    (hF : S.Functions) (hB : S.ExtBeta) (hR : S.ExtRefl) (hT : S.Triangle)
    (hC : S.Universe → S.CodeTriangle) (hS : ¬ S.Sets) (hA : ¬ S.TriangleAll)
    (hη : S.ExtEta → S.ExtTriangle) (v₀ : X.graph.Vertex) :
    (∀ {v w : X.graph.Vertex} {p q : BasePath X.graph v w} {t : Tm S},
      IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t → ∃ d : Deriv X p q,
        Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d) t) ↔
      S.ExtReflTriangle :=
  (cells_generate_iff_generating hS hA v₀).trans
    ⟨fun h => h.oneValueRule hF hB hR,
      fun h => ⟨⟨hT, fun _ => .inl hB⟩, hC, fun _ _ => hη, hA, hS, fun _ _ _ => h⟩⟩

open TypedPath TwoComplex in
/-- **With the expansion path, its triangle rule is needed and enough.**  Take a 2-complex with a
vertex, and a calculus with functions, with the value rule `fnExtBeta` and the expansion path
`fnExtEta`, with the triangle rule for pairs and, if it has a universe, the triangle rule for codes.
If it also has the simple value rule, it has the law for the two value rules.  It has neither the
rule for sets nor a triangle of its own for every term.  Every closed path between two base paths is
connected to the term of a derivation if and only if the calculus has the rule `fnExtTriangle`. -/
theorem cells_generate_iff_extTriangle {X : TwoComplex.{u}} {S : Families.{u} X.graph}
    (hF : S.Functions) (hB : S.ExtBeta) (hη : S.ExtEta) (hT : S.Triangle)
    (hR : S.ExtRefl → S.ExtReflTriangle)
    (hC : S.Universe → S.CodeTriangle) (hS : ¬ S.Sets) (hA : ¬ S.TriangleAll)
    (v₀ : X.graph.Vertex) :
    (∀ {v w : X.graph.Vertex} {p q : BasePath X.graph v w} {t : Tm S},
      IsPath₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) t → ∃ d : Deriv X p q,
        Same₂ X.rel (.vertex v) (.vertex w) (quote S p) (quote S q) (derivTerm S d) t) ↔
      S.ExtTriangle :=
  (cells_generate_iff_generating hS hA v₀).trans
    ⟨fun h => h.extTriangle hF hB hη,
      fun h => ⟨⟨hT, fun _ => .inl hB⟩, hC, fun _ _ _ => h, hA, hS, fun _ _ => hR⟩⟩

open TypedPath TwoComplex in
/-- **The same with the rule for sets.**  With that rule the cells always generate all closed paths
between base paths, because any two of them are connected.  So among the calculi without a
triangle of its own for every term, exactly those with the rule for sets or with the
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
