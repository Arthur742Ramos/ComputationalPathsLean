/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Values
import ComputationalPaths.Path.TypeTheory.DependentPath.Transport

/-!
# The presented model

The groupoid model that decides what the calculus proves about base paths and
about points of families.

* The base is the groupoid that `G` and `R` present.
* A point of a family `F` over `v` is a *carried point*: a given point `x` over
  some vertex `u` together with an arrow from `u` to `v`.  Two carried points are
  equal when a base path that carries one given point to the other accounts for
  the difference between their arrows.  This is the action that the points and
  edges of `F` generate.

`CarriedPt.mk_eq_iff` describes equality of carried points, and
`presentedModel_validates` says that the relations `R` hold.
-/

namespace ComputationalPaths.DependentPath

open TypedPath TypedPath.Relations

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-! ## Groupoid laws for classes of base paths -/

namespace Class

variable {u v w x : G.Vertex}

theorem refl_trans (p : R.Class u v) : (Class.mk (.refl u)).trans p = p := by
  induction p using Quotient.ind with | _ p => exact Class.mk_eq_iff.2 (.law (.refl_trans p))

theorem trans_refl (p : R.Class u v) : p.trans (.mk (.refl v)) = p := by
  induction p using Quotient.ind with | _ p => exact Class.mk_eq_iff.2 (.law (.trans_refl p))

theorem assoc (p : R.Class u v) (q : R.Class v w) (r : R.Class w x) :
    (p.trans q).trans r = p.trans (q.trans r) := by
  induction p using Quotient.ind with | _ p =>
  induction q using Quotient.ind with | _ q =>
  induction r using Quotient.ind with | _ r => exact Class.mk_eq_iff.2 (.law (.assoc p q r))

theorem symm_trans_cancel (r : BasePath G u v) (q : R.Class v w) :
    (Class.mk r.symm).trans ((Class.mk r).trans q) = q := by
  rw [← assoc]
  exact (congrArg (·.trans q) (Class.mk_eq_iff.2 (.law (.symm_trans r)))).trans (refl_trans q)

end Class

/-! ## Carried points -/

/-- A given point `pt` of a family over `start`, with an arrow to the vertex
`stop`. -/
structure RawPt (S : Families.{u} G) (R : Relations G) where
  /-- The family. -/
  sym : S.Sym
  /-- The vertex of the given point. -/
  start : G.Vertex
  /-- The vertex that the point is carried to. -/
  stop : G.Vertex
  /-- The arrow that carries the point. -/
  arrow : R.Class start stop
  /-- The given point. -/
  pt : S.Pt sym start

/-- A base path that carries `x` to `x'` can move from the arrow to the point. -/
inductive RawPt.Rel : RawPt S R → RawPt S R → Prop where
  | move {F : S.Sym} {u u' v : G.Vertex} {x : S.Pt F u} {x' : S.Pt F u'} {r : BasePath G u u'}
      (h : Carries r x x') (q : R.Class u' v) :
      Rel ⟨F, u, v, (Class.mk r).trans q, x⟩ ⟨F, u', v, q, x'⟩

theorem RawPt.Rel.equivalence : Equivalence (RawPt.Rel (S := S) (R := R)) where
  refl a := by
    have := Rel.move (Carries.refl a.pt) a.arrow
    rwa [Class.refl_trans] at this
  symm h := by
    cases h with
    | @move _ _ _ _ _ _ r h q =>
        have := Rel.move h.symm ((Class.mk r).trans q)
        rwa [Class.symm_trans_cancel] at this
  trans h h' := by
    cases h with
    | move h q =>
        cases h' with
        | move h' q' =>
            have := Rel.move (h.trans h') q'
            exact Class.assoc _ _ q' ▸ this

/-- Carried points up to `RawPt.Rel`. -/
def CarriedPt (S : Families.{u} G) (R : Relations G) : Type u :=
  Quotient (α := RawPt S R) ⟨RawPt.Rel, RawPt.Rel.equivalence⟩

namespace CarriedPt

/-- The class of a carried point. -/
def mk {F : S.Sym} {u v : G.Vertex} (q : R.Class u v) (x : S.Pt F u) : CarriedPt S R :=
  Quotient.mk _ ⟨F, u, v, q, x⟩

/-- Two carried points over the same vertex are equal exactly when a base path
carries one given point to the other and accounts for the arrows. -/
theorem mk_eq_iff {F : S.Sym} {u u' v : G.Vertex} {q : R.Class u v} {q' : R.Class u' v}
    {x : S.Pt F u} {x' : S.Pt F u'} :
    mk q x = mk q' x' ↔ ∃ r, Carries r x x' ∧ q = (Class.mk r).trans q' := by
  constructor
  · intro h
    cases Quotient.exact h with
    | move h => exact ⟨_, h, rfl⟩
  · rintro ⟨r, h, rfl⟩
    exact Quotient.sound (.move h q')

open Classical in
/-- Carry a raw point along one more arrow.  It stays where it is if the arrow
starts elsewhere. -/
noncomputable def carry (p : R.Arrow) (a : RawPt S R) : CarriedPt S R :=
  if h : a.stop = p.dom then mk (a.arrow.trans (h ▸ p.cls)) a.pt else mk a.arrow a.pt

theorem carry_eq {F : S.Sym} {u v w : G.Vertex} (q : R.Class u v) (x : S.Pt F u)
    (p : R.Class v w) : carry ⟨v, w, p⟩ ⟨F, u, v, q, x⟩ = mk (q.trans p) x := dif_pos rfl

theorem carry_ne {F : S.Sym} {u v : G.Vertex} (q : R.Class u v) (x : S.Pt F u) {p : R.Arrow}
    (h : v ≠ p.dom) : carry p ⟨F, u, v, q, x⟩ = mk q x := dif_neg h

/-- The action of the arrows on carried points. -/
noncomputable def act (p : R.Arrow) : CarriedPt S R → CarriedPt S R :=
  Quotient.lift (carry p) (by
    rintro _ _ (@⟨F, u, u', v, x, x', r, h, q⟩)
    by_cases e : v = p.dom
    · obtain ⟨_, w, p⟩ := p
      cases e
      rw [carry_eq, carry_eq]
      exact mk_eq_iff.2 ⟨r, h, Class.assoc _ _ _⟩
    · rw [carry_ne _ _ e, carry_ne _ _ e]
      exact mk_eq_iff.2 ⟨r, h, rfl⟩)

theorem act_mk {F : S.Sym} {u v w : G.Vertex} (q : R.Class u v) (x : S.Pt F u)
    (p : R.Class v w) : act ⟨v, w, p⟩ (mk q x) = mk (q.trans p) x :=
  carry_eq q x p

theorem act_refl {F : S.Sym} {u v : G.Vertex} (q : R.Class u v) (x : S.Pt F u) :
    act ⟨v, v, .mk (.refl v)⟩ (mk q x) = mk q x := by
  rw [act_mk, Class.trans_refl]

theorem act_trans {F : S.Sym} {u v w z : G.Vertex} (r : R.Class u v) (x : S.Pt F u)
    (p : R.Class v w) (q : R.Class w z) :
    act ⟨v, z, p.trans q⟩ (mk r x) = act ⟨w, z, q⟩ (act ⟨v, w, p⟩ (mk r x)) := by
  rw [act_mk, act_mk, act_mk, Class.assoc]

end CarriedPt

/-! ## The model -/

/-- The groupoid presented by `G` and `R`, with carried points as families. -/
noncomputable def presentedModel (S : Families.{u} G) (R : Relations G) : Model S where
  toInterp := R.interp
  El := CarriedPt S R
  Fib F v e := ∃ (u : G.Vertex) (q : R.Class u v) (x : S.Pt F u), e = .mk q x
  act := CarriedPt.act
  act_fib := by
    rintro F ⟨v, w, p⟩ _ ⟨u, q, x, rfl⟩
    exact ⟨_, _, _, CarriedPt.act_mk q x p⟩
  act_one := by
    rintro F v _ ⟨u, q, x, rfl⟩
    exact CarriedPt.act_refl q x
  act_mul := by
    rintro F ⟨v, w, p⟩ ⟨w', z, q⟩ _ h ⟨u, r, x, rfl⟩
    cases h
    exact CarriedPt.act_trans r x p q
  pt {F v} x := .mk (.mk (.refl v)) x
  pt_fib {F v} x := ⟨v, _, x, rfl⟩
  act_pt {F v w e x y} o := by
    refine (CarriedPt.act_mk _ x (.mk (.edge e))).trans (CarriedPt.mk_eq_iff.2 ⟨_, .edge o, ?_⟩)
    rw [Class.refl_trans, Class.trans_refl]
  turn := R.gpd.one
  src_turn _ := rfl
  tgt_turn _ := rfl
  turn_natural p := (R.gpd.one_mul _ p rfl).trans (R.gpd.mul_one p _ rfl).symm
  turn_eq _ _ := rfl
  bend := R.gpd.one
  src_bend _ := rfl
  tgt_bend _ := rfl
  bend_natural p := (R.gpd.one_mul _ p rfl).trans (R.gpd.mul_one p _ rfl).symm
  bend_eq _ _ := rfl

/-- A base path denotes its class. -/
theorem presentedModel_arrow {v w : G.Vertex} (p : BasePath G v w) :
    (presentedModel S R).arrow p = (⟨v, w, .mk p⟩ : R.Arrow) := by
  induction p with
  | edge e => rfl
  | refl v => rfl
  | symm p ih => exact congrArg R.gpd.inv ih
  | trans p q ih ih' => exact Gpd.mul_congr R.gpd ih ih' (by rw [ih, ih']; rfl) rfl

/-- The presented model separates base paths that the relations do not identify. -/
theorem presentedModel_arrow_eq_iff {v w : G.Vertex} {p q : BasePath G v w} :
    (presentedModel S R).arrow p = (presentedModel S R).arrow q ↔ BaseEqR R p q := by
  rw [presentedModel_arrow, presentedModel_arrow]
  refine ⟨fun h => ?_, fun h => congrArg (Relations.Arrow.mk v w) (Class.mk_eq_iff.2 h)⟩
  injection h with _ _ h
  exact Class.mk_eq_iff.1 (eq_of_heq (heq_of_eq h))

theorem presentedModel_validates : (presentedModel S R).Validates R := fun _ _ _ _ h =>
  presentedModel_arrow_eq_iff.2 (.rel h)

end ComputationalPaths.DependentPath
