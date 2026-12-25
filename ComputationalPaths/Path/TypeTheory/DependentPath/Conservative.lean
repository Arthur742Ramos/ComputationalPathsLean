/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Soundness
import ComputationalPaths.Path.TypeTheory.DependentPath.PresentedModel

/-!
# Dependent types identify no loops

The calculus has families over the base, dependent pairs and path induction for
every motive.  This file proves that it still separates base paths and points of
families, exactly as far as the presentation does.

* `connected_quote_iff`: in the empty context there is a path between the terms of
  two base paths exactly when they are equal in the presented groupoid.
* `connected_quote_iff_embed`: so the calculus and the simply typed one of
  `TypedPath` agree on base paths.
* `transport_connected_iff`: the transport of `x` along `p` is connected to `y`
  exactly when `p` equals a base path that carries `x` to `y`.
* `pair_connected_iff`: `(v, x)` and `(w, y)` are connected in `Σ b, F b` exactly
  when some base path carries `x` to `y`.
* `classPath`: the first result as a library `Path` between classes.

None of these needs a condition on the graph, the relations or the families.  The
context has to be empty, or to have a closed substitution (`connected_quote_iff_of_closed`):
a context may assume a path that the empty context does not have.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-! ## What a closed path says in a model -/

section Model

variable {M : Model S} (hM : M.Validates R)
include hM

/-- A closed term of a type is a point of its denotation. -/
theorem Derivable.closed_point {t : Tm S} {A : Ty S} (h : Derivable R (tm [] t A)) :
    ∃ x, (eval M A).Ob (.nil M) x :=
  ⟨_, (h.sound hM).2.2.ob rfl⟩

omit hM in
/-- Two paths in an identity type that are connected by a path are equal. -/
theorem GoodTy.path_eq {C : SemCtx M} (hC : GoodCtx C) {A : SemTy M} {a b : SemTm M}
    (hA : GoodTy C A) (ha : GoodTm C A a) (hb : GoodTm C A b) {γ : Env M} (hγ : C.Ob γ)
    {r : Arrow M} (hr : (SemTy.id A a b).Hom γ.one r) : r.src = r.tgt := by
  obtain ⟨⟨h, h₁⟩, ⟨h', h₂⟩, e, _⟩ := hr
  have e : A.mul γ.one γ.one (a.hom γ.one) (a.path b γ r.tgt) =
    A.mul γ.one γ.one (a.path b γ r.src) (b.hom γ.one) := e
  rw [ha.hom_one hγ, hb.hom_one hγ] at e
  have k := (hA.mul_one (hC.one hγ) h₁).symm.trans (e.symm.trans (hA.one_mul (hC.one hγ) h₂))
  rw [← Pt.toPt_toAr h, ← Pt.toPt_toAr h']
  exact congrArg (fun r => (Arrow.ar r).toPt) k

/-- Connected base paths have the same arrow in every model of the relations. -/
theorem Connected.arrow_eq {v w : G.Vertex} {p q : BasePath G v w}
    (h : Connected R [] (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q)) :
    M.arrow p = M.arrow q := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨x, _, e⟩ := ht.closed_point hM
  have e := GoodTy.path_eq .nil .base (.vertex v) (.vertex w) _root_.rfl e
  rw [eval_quote, eval_quote] at e
  exact Ar.ar_inj (Ar.toPt_inj e)

/-- If the transport of `x` along `p` is connected to `y`, then the arrow of `p`
carries `x` to `y` in every model of the relations. -/
theorem Connected.act_eq {F : S.Sym} {v w : G.Vertex} {p : BasePath G v w} {x : S.Pt F v}
    {y : S.Pt F w} (h : Connected R [] (.fam F (.vertex w))
      (Tm.transport (famTy F) (.vertex v) (.vertex w) (quote S p) (.point x)) (.point y)) :
    M.act (M.arrow p) (M.pt x) = M.pt y := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨z, _, _, _, e, _⟩ := ht.closed_point hM
  rw [eval_transport_point] at e
  have hx : M.Fib F (M.vertex w) (M.act (M.arrow p) (M.pt x)) :=
    M.tgt_arrow p ▸ M.act_fib ((M.src_arrow p).symm ▸ M.pt_fib x)
  exact (M.act_one hx).symm.trans (Pt.el_inj e)

/-- A path between pairs gives an arrow of the base that carries the one point to
the other. -/
theorem Connected.exists_act_eq {F : S.Sym} {v w : G.Vertex} {x : S.Pt F v} {y : S.Pt F w}
    (h : Connected R [] (.sig .base (famTy F)) (.pair (famTy F) (.vertex v) (.point x))
      (.pair (famTy F) (.vertex w) (.point y))) :
    ∃ p, M.B.src p = M.vertex v ∧ M.B.tgt p = M.vertex w ∧ M.act p (M.pt x) = M.pt y := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨z, _, _, ⟨p, hp⟩, _, _, e, _⟩ := ht.closed_point hM
  refine ⟨p, (Pt.ob_inj (congrArg Arrow.src hp)).symm, (Pt.ob_inj (congrArg Arrow.tgt hp)).symm,
    ?_⟩
  have e : z.toAr.fst.act (.el (M.pt x)) = .el (M.pt y) := e
  rw [show z.toAr.fst = .ar p from congrArg Arrow.ar hp] at e
  exact Pt.el_inj e

end Model

/-! ## Base paths -/

/-- **Dependent types and path induction identify no loops.**  The terms of two
base paths are connected in the empty context exactly when the base paths are
equal in the presented groupoid. -/
theorem connected_quote_iff {v w : G.Vertex} {p q : BasePath G v w} :
    Connected R [] (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q) ↔ BaseEqR R p q :=
  ⟨fun h => presentedModel_arrow_eq_iff.1 (h.arrow_eq presentedModel_validates),
    connected_of_baseEqR .nil⟩

/-- The same in every context that has a closed substitution. -/
theorem connected_quote_iff_of_closed {Γ : Ctx S} {σ : Nat → Tm S} (hΓ : Derivable R (ctx Γ))
    (hσ : SubOk R Γ [] σ) {v w : G.Vertex} {p q : BasePath G v w} :
    Connected R Γ (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q) ↔
      BaseEqR R p q := by
  refine ⟨fun ⟨t, ht⟩ => (connected_quote_iff (S := S)).1 ⟨t.subst σ, ?_⟩, connected_of_baseEqR hΓ⟩
  have := ht.subStable [] σ .nil hσ
  simpa only [Exp.subst, quote_subst] using this

/-- **The new calculus is conservative over `TypedPath` on base paths.**  Two base
paths are connected here exactly when the simply typed calculus identifies them. -/
theorem connected_quote_iff_embed {Δ : TypedPath.Ctx} {v w : G.Vertex} {p q : BasePath G v w} :
    Connected R [] (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q) ↔
      PathEqR R (embed (Γ := Δ) p) (embed q) :=
  connected_quote_iff.trans embedR_eq_iff.symm

/-- A path in the calculus between two base paths, as a library `Path` between
their classes.  It fails for base paths that the relations do not identify. -/
noncomputable def classPath {v w : G.Vertex} {p q : BasePath G v w}
    (h : Connected R [] (.id .base (.vertex v) (.vertex w)) (quote S p) (quote S q)) :
    Path (Relations.Class.mk p : R.Class v w) (.mk q) :=
  Path.stepChain (Relations.Class.mk_eq_iff.2 (connected_quote_iff.1 h))

/-! ## Points of families -/

/-- **Transport carries a point exactly where the edges carry it.** -/
theorem transport_connected_iff {F : S.Sym} {v w : G.Vertex} {p : BasePath G v w} {x : S.Pt F v}
    {y : S.Pt F w} :
    Connected R [] (.fam F (.vertex w))
        (Tm.transport (famTy F) (.vertex v) (.vertex w) (quote S p) (.point x)) (.point y) ↔
      ∃ r, Carries r x y ∧ BaseEqR R p r := by
  constructor
  · intro h
    have e := h.act_eq (M := presentedModel S R) presentedModel_validates
    rw [presentedModel_arrow] at e
    obtain ⟨r, hr, e⟩ := CarriedPt.mk_eq_iff.1 ((CarriedPt.act_mk _ x (.mk p)).symm.trans e)
    rw [Class.refl_trans, Class.trans_refl] at e
    exact ⟨r, hr, Relations.Class.mk_eq_iff.1 e⟩
  · rintro ⟨r, hr, e⟩
    have hb : Derivable R (ty ([] : Ctx S) .base) := .base .nil
    have hF : Derivable R (ty [.base] (famTy F)) := .fam F (.var (.cons .nil hb) .zero)
    have hq := fun p : BasePath G v w => Derivable.quote (R := R) (S := S) .nil p
    have t := fun p => Derivable.transport .nil hb hF (.vertex v .nil) (.vertex w .nil) (hq p)
      (.point x .nil)
    exact (Connected.transport_congr .nil hb hF (.vertex v .nil) (.vertex w .nil) (hq p) (hq r)
      (.point x .nil) (connected_of_baseEqR .nil e)).tr .nil (.fam F (.vertex w .nil)) (t p) (t r)
        (.point y .nil) (.of_carries .nil hr)

/-- **Paths in the total space of a family** are the base paths that carry the one
point to the other. -/
theorem pair_connected_iff {F : S.Sym} {v w : G.Vertex} {x : S.Pt F v} {y : S.Pt F w} :
    Connected R [] (.sig .base (famTy F)) (.pair (famTy F) (.vertex v) (.point x))
      (.pair (famTy F) (.vertex w) (.point y)) ↔ ∃ r : BasePath G v w, Carries r x y := by
  constructor
  · intro h
    obtain ⟨⟨v', w', p⟩, h₁, h₂, e⟩ :=
      h.exists_act_eq (M := presentedModel S R) presentedModel_validates
    cases h₁
    cases h₂
    obtain ⟨r, hr, _⟩ := CarriedPt.mk_eq_iff.1 ((CarriedPt.act_mk _ x p).symm.trans e)
    exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩
    have hb : Derivable R (ty ([] : Ctx S) .base) := .base .nil
    exact .pair .nil hb (.fam F (.var (.cons .nil hb) .zero)) (.vertex v .nil) (.vertex w .nil)
      (.point x .nil) (.point y .nil) (.quote .nil r) (.of_carries .nil hr)

end ComputationalPaths.DependentPath
