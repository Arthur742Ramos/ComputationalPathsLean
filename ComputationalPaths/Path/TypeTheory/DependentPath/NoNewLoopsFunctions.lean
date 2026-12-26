/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.FamilyPoints
import ComputationalPaths.Path.TypeTheory.DependentPath.Functions
import ComputationalPaths.Path.TypeTheory.DependentPath.NotCollapsed
import ComputationalPaths.Path.TypeTheory.DependentPath.WitnessSound

/-!
# With the value rule for extensionality there are no new loops, also with a universe

`Functions.lean` shows that dependent functions with extensionality add a closed loop at each
vertex that is not a base path.  The loop compares the value at `a` of the path that
extensionality makes from `h` with `h a`.  The rule `Derivable.fnExtBeta` connects the two.
This file shows that this one rule removes all new loops, and so does the simple value rule
`Derivable.fnExtRefl`, which says only that extensionality of `refl` is `refl`.

A calculus is `Coherent` if it has the triangle rule for pairs and, if it has functions, one
of the two value rules.  It may have natural numbers, and a universe, which is univalent if there
are functions.  For these calculi, over every graph, all relations and all families:

* `Families.Coherent.exists_connected_quote`: every closed path between two vertices is
  connected to the term of a base path.
* `Families.Coherent.connected_vertex`: every closed point of the base is connected to a
  vertex, for instance every value of a closed function into the base.
* `Families.Coherent.presentedEquivClosed`: closed paths between two vertices, up to
  connection, are the arrows of the presented groupoid.
* `Families.Coherent.exists_connected_transport`: every closed point of a family is connected
  to the transport of a given point along a base path.
* `coherent_iff`: the coherent calculi are the only ones without new loops.  So a universe adds
  no loops of the base, with univalence or without it, and it removes none.  The same holds for
  numbers.

The proof is by gluing over all contexts (`Worlds.lean` to `WitnessSound.lean`).  The gluing does
not use choice.  By itself it says that a closed path between vertices is connected to a base path
or that zero and one are connected (`Families.Coherent.exists_connected_quote_or`).  The groupoid
model excludes the second case (`not_collapsed`), and it uses choice.  The proof in
`GluingSound.lean`, for the calculi without functions and universe, uses no choice at all.  All
results are about closed terms.
-/

namespace ComputationalPaths.DependentPath

attribute [local irreducible] World.path

open TypedPath Judgement LiveWorld
open World hiding Hom

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-- The world without variables. -/
private abbrev emptyWorld (S : Families.{u} G) (R : Relations G) : LiveWorld S R := .closed S R

namespace Families.Coherent

/-- What the gluing says about a closed path between two vertices, without choice: it is connected
to a base path, or a closed path connects zero with one. -/
theorem exists_connected_quote_or (hS : S.Coherent) {v w : G.Vertex} {t : Tm S}
    (h : Derivable R (tm [] t (.id .base (.vertex v) (.vertex w)))) :
    (∃ p : BasePath G v w,
      Connected R [] (.id .base (.vertex v) (.vertex w)) t (quote S p)) ∨ Collapsed S R := by
  have h' : IsPath R (.vertex v) (.vertex w) t := h
  have M : Moves (emptyWorld S R) _ _ _ _ _ _ :=
    (h.respects hS).fits (WEnv.nil (emptyWorld S R) .var fun _ => .star)
  rw [t.subst_var] at M
  have hv := Derivable.vertex (R := R) (S := S) v .nil
  have hw := Derivable.vertex (R := R) (S := S) w .nil
  have hr : (emptyWorld S R).Has (.refl (.vertex w)) (.id .base (.vertex w) (.vertex w)) :=
    .refl (.base .nil) hw
  have E := (Moves.cls (Δ := emptyWorld S R) h (.refl (.base .nil) hv)).right_unique M
  refine (of_cls_eq_or (Δ := emptyWorld S R) hr (eq_of_heq (Sigma.mk.inj E).2)).imp_left
    fun ⟨r, e⟩ => ?_
  -- `refl` is `(t⁻¹ ⬝ refl) ⬝ r`, so `t` is `r`
  have e : Same R _ _ _ _ := e
  have hq : IsPath (S := S) R _ _ _ := .quote r
  have e₁ := e.trans (Same.tr_left (.tr_refl h'.sy) hq)
  exact ⟨r, (Same.tr_refl h').sym.trans ((Same.tr_right h' e₁).trans (.tr_sy_cancel h' hq))⟩

/-- **No new loops with functions and a universe.**  In a calculus with the triangle rule for
pairs and, if it has functions, one of the two value rules for extensionality, every closed path
between two vertices is connected to a base path. -/
theorem exists_connected_quote (hS : S.Coherent) {v w : G.Vertex} {t : Tm S}
    (h : Derivable R (tm [] t (.id .base (.vertex v) (.vertex w)))) :
    ∃ p : BasePath G v w,
      Connected R [] (.id .base (.vertex v) (.vertex w)) t (quote S p) :=
  (hS.exists_connected_quote_or h).resolve_right not_collapsed

/-- Every closed point of the base is connected to a vertex. -/
theorem connected_vertex (hS : S.Coherent) {a : Tm S} (h : Derivable R (tm [] a .base)) :
    ∃ v, Connected R [] .base a (.vertex v) := by
  obtain ⟨_, _, v, p, hp, _⟩ := (h.respects hS).is (WEnv.nil (emptyWorld S R) .var fun _ => .star)
  rw [a.subst_var] at hp
  exact ⟨v, p, hp⟩

theorem quoteClass_surjective (hS : S.Coherent) {v w : G.Vertex} :
    Function.Surjective (quoteClass S R (v := v) (w := w)) := by
  intro t
  induction t using Quotient.ind with | _ t =>
  obtain ⟨p, hp⟩ := hS.exists_connected_quote t.2
  exact ⟨.mk p, Quotient.sound (Same.sym hp)⟩

/-- **The closed loops are exactly the presented ones**, with dependent functions too.
`quoteClass_trans` says that composition agrees. -/
noncomputable def presentedEquivClosed (hS : S.Coherent) (R : Relations G) (v w : G.Vertex) :
    Path.SimpleEquiv (R.Class v w) (ClosedClass S R v w) where
  toFun := quoteClass S R
  invFun t := (hS.quoteClass_surjective t).choose
  left_inv _ := quoteClass_injective (hS.quoteClass_surjective _).choose_spec
  right_inv t := (hS.quoteClass_surjective t).choose_spec

/-- **Every closed point of a family is the transport of a given point along a base path.** -/
theorem exists_connected_transport (hS : S.Coherent) {F : S.Sym} {w : G.Vertex} {t : Tm S}
    (h : IsPoint R F w t) : ∃ (v : G.Vertex) (p : BasePath G v w) (x : S.Pt F v),
      Connected R [] (.fam F (.vertex w)) (carriedTm S p x) t := by
  obtain ⟨v, x, q, hq, e⟩ := ((h.respects hS).fits
    (WEnv.nil (emptyWorld S R) .var fun _ => .star)).resolve_right not_collapsed
  rw [t.subst_var] at e
  have hq : IsPath R (.vertex v) (.vertex w) q := hq
  obtain ⟨p, hp⟩ := hS.exists_connected_quote hq
  have hx : IsPoint R F v (.point x) := .point x .nil
  exact ⟨v, p, x, (Connected.fam_congr (Same.sym hp) hx).tr .nil h.regular.2 (.carried p x)
    (hq.transport hx) h e⟩

end Families.Coherent

/-- **When there are no new loops.**  Over a graph with a vertex, every closed path between
vertices is connected to a base path if and only if the calculus has the triangle rule for
pairs and, if it has functions, one of the two value rules for extensionality.  Whether it has a
universe or numbers makes no difference.  -/
theorem coherent_iff (v₀ : G.Vertex) :
    S.Coherent ↔ ∀ (v w : G.Vertex) (t : Tm S),
      Derivable R (tm [] t (.id .base (.vertex v) (.vertex w))) →
      ∃ p : BasePath G v w,
        Connected R [] (.id .base (.vertex v) (.vertex w)) t (quote S p) := by
  refine ⟨fun hS v w t h => hS.exists_connected_quote h, fun h => ⟨?_, fun hF => ?_⟩⟩
  · refine Classical.byContradiction fun hS => ?_
    obtain ⟨p, hp⟩ := h _ _ _ (.etaLoop .nil v₀)
    exact etaLoop_not_connected hS v₀ p hp
  · refine Classical.byContradiction fun hE => ?_
    obtain ⟨p, hp⟩ := h _ _ _ (.extLoop hF .nil v₀)
    exact extLoop_not_connected hE v₀ p hp

end ComputationalPaths.DependentPath
