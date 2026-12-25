/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Conservative
import ComputationalPaths.Path.TypeTheory.DependentPath.GluingSound
import ComputationalPaths.Path.TypeTheory.TypedPath.Torus

/-!
# With the triangle rule there are no new loops

`NewLoops.lean` shows that the calculus without the triangle rule for pairs has
closed loops that are not base paths.  This file shows that the rule removes all of
them, for every graph, all relations and all families, if the calculus has no dependent
functions and no universe.  `Functions.lean` shows that functions add other loops, and
`NoNewLoopsFunctions.lean` that one more rule removes those too.  Whether the universe alone
adds loops is open.

* `exists_connected_quote`: every closed path between two vertices is connected to
  the term of a base path.
* `connected_vertex`: every closed point of the base is connected to a vertex.
* `presentedEquivClosed`: closed paths between two vertices, up to connection, are
  the arrows of the presented groupoid, with the same composition.
* `torusClosedEquiv`: for the presented torus they are `ℤ × ℤ`, next to any
  families, dependent pairs and path induction.

All of this is about the empty context and the base type.  `FamilyPoints.lean` treats
the points of a family, and `PathsBetweenPaths.lean` paths between paths.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-! ## Closed paths and closed points -/

/-- **No new loops.**  In a calculus with the triangle rule and no functions every
closed path between two vertices is connected to a base path. -/
theorem exists_connected_quote (hS : S.PairsOnly) {v w : G.Vertex} {t : Tm S}
    (h : Derivable R (tm [] t (.id .base (.vertex v) (.vertex w)))) :
    ∃ p : BasePath G v w,
      Connected R [] (.id .base (.vertex v) (.vertex w)) t (quote S p) := by
  have e := ((h.glued hS).2.fits (ClosedTerms.Closing.nil .var fun _ => .star)).2
  rw [t.subst_var] at e
  have m : Same R (.vertex v) (.vertex w) (Tm.map .base (.var 1) (.vertex v) (.vertex w) t) t :=
    .map_end (.vertex v .nil) (.vertex w .nil) h
  obtain ⟨p, hp⟩ := ClosedTerms.IsCls.quote_of_act m.isPath.1 (ClosedTerms.W.cls.inj e)
  exact ⟨p, m.sym.trans hp⟩

/-- Every closed point of the base is connected to a vertex. -/
theorem connected_vertex (hS : S.PairsOnly) {a : Tm S} (h : Derivable R (tm [] a .base)) :
    ∃ v, Connected R [] .base a (.vertex v) := by
  obtain ⟨c, _, hc⟩ := (h.glued hS).2.fits (ClosedTerms.Closing.nil .var fun _ => .star)
  obtain ⟨v, p, hp⟩ := hc.some
  have := hc.path hp
  rw [a.subst_var] at this
  exact ⟨v, p, this⟩

/-! ## The groupoid of closed paths -/

/-- Closed paths between two vertices, up to connection. -/
def ClosedClass (S : Families.{u} G) (R : Relations G) (v w : G.Vertex) : Type u :=
  Quotient (α := { t : Tm S // IsPath R (.vertex v) (.vertex w) t })
    ⟨fun p q => Same R _ _ p.1 q.1, fun p => .rfl p.2, Same.sym, Same.trans⟩

namespace ClosedClass

variable {v w x : G.Vertex}

/-- The class of a closed path. -/
def mk (t : Tm S) (h : IsPath R (.vertex v) (.vertex w) t) : ClosedClass S R v w :=
  Quotient.mk _ ⟨t, h⟩

/-- Composition of classes. -/
def trans : ClosedClass S R v w → ClosedClass S R w x → ClosedClass S R v x :=
  Quotient.lift₂ (fun p q => mk (Tm.tr _ _ _ p.1 q.1) (p.2.tr q.2))
    fun _ _ _ _ h h' => Quotient.sound (Same.tr h h')

end ClosedClass

/-- The class of the term of a base path. -/
def quoteClass (S : Families.{u} G) (R : Relations G) {v w : G.Vertex} :
    R.Class v w → ClosedClass S R v w :=
  Quotient.lift (fun p => .mk (quote S p) (.quote p))
    fun _ _ h => Quotient.sound (connected_of_baseEqR .nil h)

theorem quoteClass_trans {v w x : G.Vertex} (p : R.Class v w) (q : R.Class w x) :
    quoteClass S R (p.trans q) = (quoteClass S R p).trans (quoteClass S R q) := by
  induction p using Quotient.ind
  induction q using Quotient.ind
  rfl

theorem quoteClass_injective {v w : G.Vertex} :
    Function.Injective (quoteClass S R (v := v) (w := w)) := by
  intro p q h
  induction p using Quotient.ind
  induction q using Quotient.ind
  exact Relations.Class.mk_eq_iff.2 (connected_quote_iff.1 (Quotient.exact h))

theorem quoteClass_surjective (hS : S.PairsOnly) {v w : G.Vertex} :
    Function.Surjective (quoteClass S R (v := v) (w := w)) := by
  intro t
  induction t using Quotient.ind with | _ t =>
  obtain ⟨p, hp⟩ := exists_connected_quote hS t.2
  exact ⟨.mk p, Quotient.sound (Same.sym hp)⟩

/-- **The closed loops are exactly the presented ones.**  In a calculus with the
triangle rule and no functions, closed paths between two vertices up to connection are the arrows of
the presented groupoid.  `quoteClass_trans` says that composition agrees. -/
noncomputable def presentedEquivClosed (hS : S.PairsOnly) (R : Relations G) (v w : G.Vertex) :
    Path.SimpleEquiv (R.Class v w) (ClosedClass S R v w) where
  toFun := quoteClass S R
  invFun t := (quoteClass_surjective hS t).choose
  left_inv _ := quoteClass_injective (quoteClass_surjective hS _).choose_spec
  right_inv t := (quoteClass_surjective hS t).choose_spec

/-- For the torus the closed loops are `ℤ × ℤ`, whatever families there are over
it. -/
noncomputable def torusClosedEquiv {S : Families.{0} figureEight} (hS : S.PairsOnly) :
    Path.SimpleEquiv (ClosedClass S TorusRel () ()) (Int × Int) :=
  (presentedEquivClosed hS TorusRel () ()).symm.comp torusClassEquiv

end ComputationalPaths.DependentPath
