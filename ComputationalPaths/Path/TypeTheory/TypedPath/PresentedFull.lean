/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.TypedPath.Full

/-!
# No new paths over a presented groupoid

`embedR_full`: over a base type presented by generators and relations, every
closed path term between two vertices equals an embedded base path.  With
`embedR_eq_iff` this gives `presentedEquivTyped`: the arrows of the presented
groupoid are the closed typed paths up to `PathEqR`, and this respects
composition.

Relations add equations but no path terms, so `embedR_full` needs no new logical
relation: `embed_full` already produces the base path, and it proves the equation
without using a relation.  The new content is in `embedR_eq_iff`.

As in `Full.lean`, fullness is about closed terms.  `Open.lean` says what the path
terms are in a nonempty context and at every type.
-/

namespace ComputationalPaths.TypedPath

universe u

variable {G : Graph.{u}} {R : Relations G}

/-- **No new paths.**  Every closed path term between two vertices equals an
embedded base path. -/
theorem embedR_full (R : Relations G) {v w : G.Vertex}
    (p : PathTm (G := G) (Γ := []) (.vertex v) (.vertex w)) :
    ∃ e : BasePath G v w, PathEqR R p (embed e) :=
  let ⟨e, he⟩ := embed_full p
  ⟨e, .law he⟩

/-- The base path of `embedR_full` is unique in the presented groupoid. -/
theorem embedR_full_unique {v w : G.Vertex}
    {p : PathTm (G := G) (Γ := []) (.vertex v) (.vertex w)} {e e' : BasePath G v w}
    (h : PathEqR R p (embed e)) (h' : PathEqR R p (embed e')) : BaseEqR R e e' :=
  embedR_faithful (h.sym.tr h')

/-! ## The two theorems together -/

namespace Relations

/-- Closed typed paths between two vertices, up to `PathEqR`. -/
def TypedClass (R : Relations G) (v w : G.Vertex) : Type u :=
  Quotient (α := PathTm (G := G) (Γ := []) (.vertex v) (.vertex w))
    ⟨PathEqR R, fun p => .law (.rfl p), .sym, .tr⟩

/-- The class of a typed path. -/
def TypedClass.mk {v w : G.Vertex} (p : PathTm (G := G) (Γ := []) (.vertex v) (.vertex w)) :
    R.TypedClass v w :=
  Quotient.mk _ p

/-- Composition of typed classes. -/
def TypedClass.trans {v w x : G.Vertex} :
    R.TypedClass v w → R.TypedClass w x → R.TypedClass v x :=
  Quotient.lift₂ (fun p q => .mk (p.trans q))
    fun _ _ _ _ h h' => Quotient.sound (.trans_congr h h')

/-- The embedding on classes. -/
def embedClass {v w : G.Vertex} : R.Class v w → R.TypedClass v w :=
  Quotient.lift (fun p => .mk (embed p)) fun _ _ h => Quotient.sound (embedR_congr h)

theorem embedClass_trans {v w x : G.Vertex} (p : R.Class v w) (q : R.Class w x) :
    embedClass (p.trans q) = (embedClass p).trans (embedClass q) := by
  induction p using Quotient.ind
  induction q using Quotient.ind
  rfl

theorem embedClass_injective {v w : G.Vertex} {p q : R.Class v w}
    (h : embedClass p = embedClass q) : p = q := by
  induction p using Quotient.ind
  induction q using Quotient.ind
  exact Quotient.sound (embedR_faithful (Quotient.exact h))

theorem embedClass_surjective {v w : G.Vertex} (p : R.TypedClass v w) :
    ∃ e, embedClass e = p := by
  induction p using Quotient.ind with | _ p =>
  obtain ⟨e, he⟩ := embedR_full R p
  exact ⟨.mk e, Quotient.sound he.sym⟩

end Relations

/-- **Conservativity and fullness over a presented groupoid.**  The arrows of the
presented groupoid are the closed typed paths up to `PathEqR`.  By
`Relations.embedClass_trans` this respects composition. -/
noncomputable def presentedEquivTyped (R : Relations G) (v w : G.Vertex) :
    Path.SimpleEquiv (R.Class v w) (R.TypedClass v w) where
  toFun := Relations.embedClass
  invFun p := (Relations.embedClass_surjective p).choose
  left_inv p := Relations.embedClass_injective
    (Relations.embedClass_surjective (Relations.embedClass p)).choose_spec
  right_inv p := (Relations.embedClass_surjective p).choose_spec

/-- The arrow that a typed path presents, computed from any base path it is equal
to. -/
noncomputable def readBack {v w : G.Vertex}
    {p : PathTm (G := G) (Γ := []) (.vertex v) (.vertex w)} {e : BasePath G v w}
    (h : PathEqR R p (embed e)) :
    Path ((presentedEquivTyped R v w).invFun (.mk p)) (Relations.Class.mk e) :=
  Path.stepChain <|
    (congrArg (presentedEquivTyped R v w).invFun (Quotient.sound h)).trans
      ((presentedEquivTyped R v w).left_inv (.mk e))

/-! ## Graphs are the case with no relations -/

/-- The statement of `embed_eq_iff`, read off `embedR_eq_iff`. -/
example {Γ : Ctx} {v w : G.Vertex} {p q : BasePath G v w} :
    PathEq (embed (Γ := Γ) p) (embed q) ↔ BaseEq p q :=
  pathEqR_none.symm.trans (embedR_eq_iff.trans baseEqR_none)

/-- The statement of `embed_full`, read off `embedR_full`. -/
example {v w : G.Vertex} (p : PathTm (G := G) (Γ := []) (.vertex v) (.vertex w)) :
    ∃ e : BasePath G v w, PathEq p (embed e) :=
  let ⟨e, he⟩ := embedR_full (.none G) p
  ⟨e, pathEqR_none.1 he⟩

end ComputationalPaths.TypedPath
