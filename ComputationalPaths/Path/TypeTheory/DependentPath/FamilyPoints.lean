/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.NoNewLoops

/-!
# The closed points of a family

A family `F` comes with given points over the vertices.  Transport along loops can
make more: if no edge says where `x` goes, then the transport of `x` along the loop
is a new point.  With the triangle rule, and without functions, these are all
the closed points.

* `exists_connected_transport`: every closed point of `F` over a vertex is connected
  to the transport of a given point along a base path.
* `transport_connected_transport_iff`: when two such transports are connected.  This
  needs no triangle rule.
* `familyEquivClosed`: so the closed points, up to connection, are the carried
  points of `PresentedModel.lean`.
* `exists_connected_point`: if every edge carries every point in both directions,
  then each closed point is connected to a given one.
* `coverEquivClosed`: this can fail.  The family with one given point over one
  vertex and no rule for the edges has the arrows of the presented groupoid from
  that vertex as closed points.  It is the universal cover.  Over the torus this
  gives `ℤ × ℤ` (`torusCoverEquiv`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath TypedPath.Relations Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-- The transport of a given point along a base path. -/
abbrev carriedTm (S : Families.{u} G) {F : S.Sym} {v w : G.Vertex} (p : BasePath G v w)
    (x : S.Pt F v) : Tm S :=
  Tm.transport (famTy F) (.vertex v) (.vertex w) (quote S p) (.point x)

/-- A closed point of the family `F` over the vertex `v`. -/
abbrev IsPoint (R : Relations G) (F : S.Sym) (v : G.Vertex) (t : Tm S) : Prop :=
  Derivable R (tm [] t (.fam F (.vertex v)))

theorem Derivable.carried {F : S.Sym} {v w : G.Vertex} (p : BasePath G v w) (x : S.Pt F v) :
    IsPoint R F w (carriedTm S p x) := (IsPath.quote p).transport (.point x .nil)

/-- **Every closed point of a family is the transport of a given point along a base
path.** -/
theorem exists_connected_transport (hS : S.PairsOnly) {F : S.Sym} {w : G.Vertex} {t : Tm S}
    (h : IsPoint R F w t) : ∃ (v : G.Vertex) (p : BasePath G v w) (x : S.Pt F v),
      Connected R [] (.fam F (.vertex w)) (carriedTm S p x) t := by
  obtain ⟨v, x, q, hq, e⟩ := ((h.glued hS).2.fits (ClosedTerms.Closing.nil .var fun _ => .star)).2
  rw [t.subst_var] at e
  obtain ⟨p, hp⟩ := exists_connected_quote hS hq
  have hx : IsPoint R F v (.point x) := .point x .nil
  exact ⟨v, p, x, (Connected.fam_congr (Same.sym hp) hx).tr .nil h.regular.2 (.carried p x)
    (hq.transport hx) h e⟩

/-- **When two carried points are connected**: exactly when a base path carries the
one given point to the other and accounts for the difference of the paths. -/
theorem transport_connected_transport_iff {F : S.Sym} {u v w : G.Vertex} {p : BasePath G u w}
    {q : BasePath G v w} {x : S.Pt F u} {y : S.Pt F v} :
    Connected R [] (.fam F (.vertex w)) (carriedTm S p x) (carriedTm S q y) ↔
      ∃ r, Carries r x y ∧ BaseEqR R p (r.trans q) := by
  have hx : IsPoint R F u (.point x) := .point x .nil
  have hy : IsPoint R F v (.point y) := .point y .nil
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨z, _, hz⟩ := ht.closed_point (M := presentedModel S R) presentedModel_validates
    have e := hz.2.2.1
    rw [eval_transport_point, eval_transport_point, presentedModel_arrow,
      presentedModel_arrow] at e
    have hx := (presentedModel S R).act_fib (p := ⟨u, w, .mk p⟩)
      ((presentedModel S R).pt_fib x)
    have e := ((presentedModel S R).act_one hx).symm.trans (Pt.el_inj e)
    have k : ∀ {v w : G.Vertex} (p : BasePath G v w) (x : S.Pt F v),
        (presentedModel S R).act ⟨v, w, .mk p⟩ ((presentedModel S R).pt x) =
          CarriedPt.mk (.mk p) x := fun p x =>
      (CarriedPt.act_mk _ x (.mk p)).trans (congrArg (CarriedPt.mk · x) (Class.refl_trans _))
    obtain ⟨r, hr, e⟩ := CarriedPt.mk_eq_iff.1 ((k p x).symm.trans (e.trans (k q y)))
    exact ⟨r, hr, Relations.Class.mk_eq_iff.1 e⟩
  · rintro ⟨r, hr, e⟩
    have hF := Derivable.fam (R := R) F (.vertex w .nil)
    have hr' : IsPath (S := S) R _ _ _ := .quote r
    have hq : IsPath (S := S) R _ _ _ := .quote q
    have h₁ := Connected.fam_congr (connected_of_baseEqR (S := S) .nil e) hx
    have h₂ := Connected.fam_trans hr' hq hx
    have h₃ := Connected.fam_map hq (hr'.transport hx) hy (.of_carries .nil hr)
    exact h₁.tr .nil hF (.carried p x) (.carried (r.trans q) x) (.carried q y)
      (h₂.tr .nil hF (.carried (r.trans q) x) (hq.transport (hr'.transport hx)) (.carried q y) h₃)

/-- **Given points are enough** if every edge carries every point, forwards and
backwards. -/
theorem exists_connected_point (hS : S.PairsOnly) {F : S.Sym}
    (hF : ∀ {v w : G.Vertex} (e : G.Edge v w),
      (∀ x : S.Pt F v, ∃ y : S.Pt F w, S.Over e x y) ∧ ∀ y : S.Pt F w, ∃ x, S.Over e x y)
    {w : G.Vertex} {t : Tm S} (h : IsPoint R F w t) :
    ∃ y : S.Pt F w, Connected R [] (.fam F (.vertex w)) (.point y) t := by
  have key : ∀ {v w : G.Vertex} (p : BasePath G v w),
      (∀ x : S.Pt F v, ∃ y, Carries p x y) ∧ ∀ y : S.Pt F w, ∃ x, Carries p x y := by
    intro v w p
    induction p with
    | edge e =>
        exact ⟨fun x => let ⟨y, h⟩ := (hF e).1 x; ⟨y, .edge h⟩,
          fun y => let ⟨x, h⟩ := (hF e).2 y; ⟨x, .edge h⟩⟩
    | refl v => exact ⟨fun x => ⟨x, .refl x⟩, fun x => ⟨x, .refl x⟩⟩
    | symm p ih =>
        exact ⟨fun x => let ⟨y, h⟩ := ih.2 x; ⟨y, h.symm⟩,
          fun y => let ⟨x, h⟩ := ih.1 y; ⟨x, h.symm⟩⟩
    | trans p q ih ih' =>
        exact ⟨fun x => let ⟨y, h⟩ := ih.1 x; let ⟨z, h'⟩ := ih'.1 y; ⟨z, h.trans h'⟩,
          fun z => let ⟨y, h'⟩ := ih'.2 z; let ⟨x, h⟩ := ih.2 y; ⟨x, h.trans h'⟩⟩
  obtain ⟨v, p, x, e⟩ := exists_connected_transport hS h
  obtain ⟨y, hy⟩ := (key p).1 x
  have hy' : IsPoint R F w (.point y) := .point y .nil
  have c := Connected.of_carries (R := R) .nil hy
  exact ⟨y, (c.sym .nil h.regular.2 (.carried p x) hy').tr .nil h.regular.2 hy' (.carried p x) h e⟩

/-! ## All closed points -/

/-- Closed points of `F` over `v`, up to connection. -/
def ClosedPoint (S : Families.{u} G) (R : Relations G) (F : S.Sym) (v : G.Vertex) : Type u :=
  Quotient (α := { t : Tm S // IsPoint R F v t })
    ⟨fun s t => Connected R [] (.fam F (.vertex v)) s.1 t.1, fun s => .rfl s.2.regular.2 s.2,
      fun {s t} h => h.sym .nil s.2.regular.2 s.2 t.2,
      fun {s t r} h h' => h.tr .nil s.2.regular.2 s.2 t.2 r.2 h'⟩

/-- The class of a closed point. -/
def ClosedPoint.mk {F : S.Sym} {v : G.Vertex} (t : Tm S) (h : IsPoint R F v t) :
    ClosedPoint S R F v := Quotient.mk _ ⟨t, h⟩

/-- The carried points of `F` over the vertex `v`. -/
def FiberPt (S : Families.{u} G) (R : Relations G) (F : S.Sym) (v : G.Vertex) : Type u :=
  { c : CarriedPt S R // ∃ (u : G.Vertex) (p : BasePath G u v) (x : S.Pt F u), c = .mk (.mk p) x }

/-- The carried point of a base path and a given point. -/
def FiberPt.mk {F : S.Sym} {u v : G.Vertex} (p : BasePath G u v) (x : S.Pt F u) :
    FiberPt S R F v := ⟨.mk (.mk p) x, u, p, x, rfl⟩

theorem FiberPt.mk_eq_iff {F : S.Sym} {u u' v : G.Vertex} {p : BasePath G u v}
    {p' : BasePath G u' v} {x : S.Pt F u} {x' : S.Pt F u'} :
    (mk p x : FiberPt S R F v) = mk p' x' ↔ (ClosedPoint.mk _ (.carried p x) :
      ClosedPoint S R F v) = .mk _ (.carried p' x') := by
  refine Subtype.ext_iff.trans (CarriedPt.mk_eq_iff.trans ?_)
  refine Iff.trans ?_ (transport_connected_transport_iff.symm.trans
    ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩)
  exact exists_congr fun r => and_congr_right fun _ => Relations.Class.mk_eq_iff

/-- The term of a carried point. -/
noncomputable def FiberPt.term {F : S.Sym} {v : G.Vertex} (c : FiberPt S R F v) :
    ClosedPoint S R F v :=
  .mk _ (.carried c.2.choose_spec.choose c.2.choose_spec.choose_spec.choose)

theorem FiberPt.term_mk {F : S.Sym} {u v : G.Vertex} (p : BasePath G u v) (x : S.Pt F u) :
    (mk p x : FiberPt S R F v).term = .mk _ (.carried p x) :=
  mk_eq_iff.1 (Subtype.ext (mk p x : FiberPt S R F v).2.choose_spec.choose_spec.choose_spec.symm)

theorem FiberPt.term_injective {F : S.Sym} {v : G.Vertex} :
    Function.Injective (term : FiberPt S R F v → _) := by
  rintro ⟨_, u, p, x, rfl⟩ ⟨_, u', p', x', rfl⟩ h
  exact mk_eq_iff.2 ((term_mk p x).symm.trans (h.trans (term_mk p' x')))

theorem FiberPt.term_surjective (hS : S.PairsOnly) {F : S.Sym} {v : G.Vertex} :
    Function.Surjective (term : FiberPt S R F v → _) := by
  intro t
  induction t using Quotient.ind with | _ t =>
  obtain ⟨u, p, x, e⟩ := exists_connected_transport hS t.2
  exact ⟨.mk p x, (term_mk p x).trans (Quotient.sound e)⟩

/-- **The closed points of a family are the carried points**: a given point and an
arrow of the presented groupoid, where an arrow that carries a given point may move
from the one to the other. -/
noncomputable def familyEquivClosed (hS : S.PairsOnly) (R : Relations G) (F : S.Sym)
    (v : G.Vertex) : Path.SimpleEquiv (FiberPt S R F v) (ClosedPoint S R F v) where
  toFun := FiberPt.term
  invFun t := (FiberPt.term_surjective hS t).choose
  left_inv _ := FiberPt.term_injective (FiberPt.term_surjective hS _).choose_spec
  right_inv t := (FiberPt.term_surjective hS t).choose_spec

/-! ## The universal cover -/

/-- One family, with one point over the vertex `v₀`, and no rule for the edges. -/
abbrev Cover (v₀ : G.Vertex) : Families.{u} G where
  Sym := PUnit
  Pt _ v := ULift (PLift (v = v₀))
  Over _ _ _ := False
  Triangle := True

theorem Cover.pairsOnly {v₀ : G.Vertex} : (Cover v₀).PairsOnly := ⟨⟨id, id, id, id, id⟩, trivial⟩

/-- The given point of `Cover v₀`. -/
abbrev Cover.pt (v₀ : G.Vertex) : (Cover v₀).Pt ⟨⟩ v₀ := ⟨⟨rfl⟩⟩

theorem Cover.carries {v₀ v w : G.Vertex} {F : (Cover v₀).Sym} {r : BasePath G v w}
    {x : (Cover v₀).Pt F v} {y : (Cover v₀).Pt F w} (h : Carries r x y) :
    ∃ e : v = w, BaseEqR R r (e ▸ .refl v) := by
  induction h with
  | edge h => exact h.elim
  | refl => exact ⟨rfl, .law (.rfl _)⟩
  | symm _ ih =>
      obtain ⟨rfl, h⟩ := ih
      exact ⟨rfl, (BaseEqR.symm_congr h).tr
        (.tr (.sym (.law (.refl_trans _))) (.law (.trans_symm _)))⟩
  | trans _ _ ih ih' =>
      obtain ⟨rfl, h⟩ := ih
      obtain ⟨rfl, h'⟩ := ih'
      exact ⟨rfl, (BaseEqR.trans_congr h h').tr (.law (.refl_trans _))⟩

/-- The point at the end of a base path from `v₀`. -/
def Cover.term (R : Relations G) (v₀ v : G.Vertex) :
    R.Class v₀ v → ClosedPoint (Cover v₀) R ⟨⟩ v :=
  Quotient.lift (fun p => .mk _ (.carried p (Cover.pt v₀))) fun _ _ h => Quotient.sound
    (Connected.fam_congr (connected_of_baseEqR .nil h) (.point _ .nil))

theorem Cover.term_injective {v₀ v : G.Vertex} : Function.Injective (Cover.term R v₀ v) := by
  intro p q h
  induction p using Quotient.ind
  induction q using Quotient.ind
  obtain ⟨r, hr, e⟩ := transport_connected_transport_iff.1 (Quotient.exact h)
  obtain ⟨_, k⟩ := Cover.carries (R := R) hr
  exact Relations.Class.mk_eq_iff.2 (e.tr ((BaseEqR.trans_congr k (.law (.rfl _))).tr
    (.law (.refl_trans _))))

theorem Cover.term_surjective {v₀ v : G.Vertex} : Function.Surjective (Cover.term R v₀ v) := by
  intro t
  induction t using Quotient.ind with | _ t =>
  obtain ⟨u, p, ⟨⟨rfl⟩⟩, e⟩ := exists_connected_transport Cover.pairsOnly t.2
  exact ⟨.mk p, Quotient.sound e⟩

/-- **The universal cover.**  One given point over `v₀` and no rule for the edges:
then the closed points over `v` are the arrows of the presented groupoid from `v₀` to
`v`.  So a family can have closed points that are not connected to a given one. -/
noncomputable def coverEquivClosed (R : Relations G) (v₀ v : G.Vertex) :
    Path.SimpleEquiv (R.Class v₀ v) (ClosedPoint (Cover v₀) R ⟨⟩ v) where
  toFun := Cover.term R v₀ v
  invFun t := (Cover.term_surjective t).choose
  left_inv _ := Cover.term_injective (Cover.term_surjective _).choose_spec
  right_inv t := (Cover.term_surjective t).choose_spec

/-- The universal cover of the torus has `ℤ × ℤ` as closed points over the vertex. -/
noncomputable def torusCoverEquiv :
    Path.SimpleEquiv (ClosedPoint (Cover (G := figureEight) ()) TorusRel ⟨⟩ ()) (Int × Int) :=
  (coverEquivClosed TorusRel () ()).symm.comp torusClassEquiv

end ComputationalPaths.DependentPath
