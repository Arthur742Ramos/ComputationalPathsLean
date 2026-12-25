/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Witness

/-!
# Points of a family that come from given points

A closed point `t` of the family `F` over `a` is *reached* if it is connected to the
transport of a given point along some path to `a`.

* `Reach R F a t`: the property.
* `Reach.move`: it moves along paths of the base and dependent paths over them.
* `Reach.iff`: a term of a family that depends on an end and a path to it is reached
  at one end exactly when it is reached at the other.

`Gluing.lean` uses this as the witness of a point of a family, and
`FamilyPoints.lean` draws the conclusion: every closed point of a family is reached.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement

universe u

variable {G : Graph.{u}} {S : Families.{u} G} {R : Relations G}

/-- The point `t` of `F` over `a` is connected to the transport of a given point. -/
def Reach (R : Relations G) (F : S.Sym) (a t : Tm S) : Prop :=
  ∃ (v : G.Vertex) (x : S.Pt F v) (p : Tm S), IsPath R (.vertex v) a p ∧
    Connected R [] (.fam F a) (Tm.transport (famTy F) (.vertex v) a p (.point x)) t

section Closed

variable {F : S.Sym} {a b c p q x y t : Tm S}

theorem famTy_ty : Derivable R (ty [.base] (famTy (S := S) F)) :=
  .fam F (.var (.cons .nil (.base .nil)) .zero)

/-- Transport in a family, for closed terms. -/
theorem IsPath.transport (hp : IsPath R a b p) (hx : Derivable R (tm [] x (.fam F a))) :
    Derivable R (tm [] (Tm.transport (famTy F) a b p x) (.fam F b)) :=
  .transport .nil (.base .nil) famTy_ty hp.left hp.right hp hx

/-- Transport along a composite. -/
theorem Connected.fam_trans (hp : IsPath R a b p) (hq : IsPath R b c q)
    (hx : Derivable R (tm [] x (.fam F a))) :
    Connected R [] (.fam F c) (Tm.transport (famTy F) a c (Tm.tr a b c p q) x)
      (Tm.transport (famTy F) b c q (Tm.transport (famTy F) a b p x)) :=
  .transport_trans (B := famTy F) .nil (.base .nil) famTy_ty hp.left hp.right hq.right hp hq hx

/-- Transport respects paths between points. -/
theorem Connected.fam_map (hp : IsPath R a b p) (hx : Derivable R (tm [] x (.fam F a)))
    (hy : Derivable R (tm [] y (.fam F a))) (h : Connected R [] (.fam F a) x y) :
    Connected R [] (.fam F b) (Tm.transport (famTy F) a b p x)
      (Tm.transport (famTy F) a b p y) :=
  .transport_map (B := famTy F) .nil (.base .nil) famTy_ty hp.left hp.right hp hx hy h

/-- Transport respects paths between paths. -/
theorem Connected.fam_congr (h : Same R a b p q) (hx : Derivable R (tm [] x (.fam F a))) :
    Connected R [] (.fam F b) (Tm.transport (famTy F) a b p x) (Tm.transport (famTy F) a b q x) :=
  let ⟨hp, hq⟩ := h.isPath
  .transport_congr (B := famTy F) .nil (.base .nil) famTy_ty hp.left hp.right hp hq hx h

/-- Transport along a trivial loop. -/
theorem Connected.fam_refl (h : Same R a a p (.refl a)) (hx : Derivable R (tm [] x (.fam F a))) :
    Connected R [] (.fam F a) (Tm.transport (famTy F) a a p x) x :=
  let ⟨hp, hr⟩ := h.isPath
  (fam_congr h hx).tr .nil (.fam F hp.left) (hp.transport hx) (hr.transport hx) hx
    (.transport_refl (B := famTy F) .nil (.base .nil) famTy_ty hp.left hx)

/-- The other direction of a dependent path. -/
theorem Connected.fam_sym (hp : IsPath R a b p) (hx : Derivable R (tm [] x (.fam F a)))
    (hy : Derivable R (tm [] y (.fam F b)))
    (h : Connected R [] (.fam F b) (Tm.transport (famTy F) a b p x) y) :
    Connected R [] (.fam F a) (Tm.transport (famTy F) b a (Tm.sy a b p) y) x := by
  have hF := Derivable.fam (R := R) F hp.left
  have hs := hp.sy
  have hpx := hp.transport hx
  have l : Same R a a (Tm.tr a b a p (Tm.sy a b p)) (.refl a) :=
    .trans_symm .nil (.base .nil) hp.left hp.right hp
  have e := (fam_trans hp hs hx).sym .nil hF ((hp.tr hs).transport hx) (hs.transport hpx)
  exact (fam_map hs hy hpx (h.sym .nil (.fam F hp.right) hpx hy)).tr .nil hF (hs.transport hy)
    (hs.transport hpx) hx (e.tr .nil hF (hs.transport hpx) ((hp.tr hs).transport hx) hx
      (fam_refl l hx))

/-- A given point is reached. -/
theorem Reach.point {v : G.Vertex} (x : S.Pt F v) : Reach R F (.vertex v) (.point x) :=
  ⟨v, x, .refl (.vertex v), .refl (.vertex v .nil),
    .fam_refl (.rfl (.refl (.vertex v .nil))) (.point x .nil)⟩

/-- Reached points move along dependent paths. -/
theorem Reach.move (h : Reach R F a t) (hp : IsPath R a b p) (ht : Derivable R (tm [] t (.fam F a)))
    (hy : Derivable R (tm [] y (.fam F b)))
    (e : Connected R [] (.fam F b) (Tm.transport (famTy F) a b p t) y) : Reach R F b y := by
  obtain ⟨v, x, q, hq, h⟩ := h
  have hx : Derivable R (tm [] (.point x) (.fam F (.vertex v))) := .point x .nil
  have hF := Derivable.fam (R := R) F hp.right
  have hqx := hq.transport hx
  exact ⟨v, x, _, hq.tr hp, (Connected.fam_trans hq hp hx).tr .nil hF ((hq.tr hp).transport hx)
    (hp.transport hqx) hy ((Connected.fam_map hp hqx ht h).tr .nil hF (hp.transport hqx)
      (hp.transport ht) hy e)⟩

end Closed

namespace ClosedTerms

/-- The dependent path that a term of a family gives over a path. -/
theorem Step.fam_path {A : Ty S} {a b p u c : Tm S} {F : S.Sym} (s : Step R A a b p)
    (hu : Derivable R (tm (pathCtx [] A a) u (.fam F c))) :
    Connected R [] (.fam F (c.subst (inst₂ b p)))
      (Tm.transport (famTy F) (c.subst (inst₂ a (.refl a))) (c.subst (inst₂ b p))
        (Tm.map .base c a b p) (u.subst (inst₂ a (.refl a)))) (u.subst (inst₂ b p)) := by
  have hA := s.start.regular.2
  have hc := hu.regular.1
  have tc : Derivable R (tm (pathCtx [] A a) c .base) := by
    cases hu.regular.2 with | fam _ h => exact h
  have hB := Derivable.base (R := R) (S := S) hc
  have u₀ := hu.subStable [] _ .nil s.sub_start
  have c₀ : Derivable R (tm [] (c.subst (inst₂ a (.refl a))) .base) :=
    tc.subStable [] _ .nil s.sub_start
  have hF : Derivable R (ty (.base :: pathCtx [] A a) (famTy F)) :=
    .fam F (.var (.cons hc hB) .zero)
  have := Connected.ind hA s.start s.stop s.path hu.regular.2
    (.transport hc hB hF (.wk₂_tm .nil hA s.start c₀) tc (.mapVar hA s.start tc)
      (.wk₂_tm .nil hA s.start u₀)) hu (by
      simp only [Tm.transport_subst, mapVar_inst₂, Exp.wk_wk_inst₂]
      exact .fam_refl (.map_refl .nil hA (.base .nil) s.start tc) u₀)
  simp only [Tm.transport_subst, mapVar_inst₂, Exp.wk_wk_inst₂] at this
  exact this

/-- A point that depends on an end and a path to it is reached at one end exactly
when it is reached at the other. -/
theorem _root_.ComputationalPaths.DependentPath.Reach.iff
    {A : Ty S} {a b p u c : Tm S} {F : S.Sym} (s : Step R A a b p)
    (hu : Derivable R (tm (pathCtx [] A a) u (.fam F c))) :
    Reach R F (c.subst (inst₂ a (.refl a))) (u.subst (inst₂ a (.refl a))) ↔
      Reach R F (c.subst (inst₂ b p)) (u.subst (inst₂ b p)) := by
  have u₀ := hu.subStable [] _ .nil s.sub_start
  have u₁ := hu.subStable [] _ .nil s.sub_stop
  have tc : Derivable R (tm (pathCtx [] A a) c .base) := by
    cases hu.regular.2 with | fam _ h => exact h
  have hm : IsPath R (c.subst (inst₂ a (.refl a))) (c.subst (inst₂ b p)) (Tm.map .base c a b p) :=
    .map .nil s.start.regular.2 (.base .nil) s.start s.stop s.path tc
  have e := s.fam_path hu
  exact ⟨fun h => h.move hm u₀ u₁ e, fun h => h.move hm.sy u₁ u₀ (.fam_sym hm u₀ u₁ e)⟩

end ClosedTerms

end ComputationalPaths.DependentPath
