/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.ConstantSound
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseUaLink

/-!
# The value of a univalence path

Let `f` be a function from `el a` to `el b` with an inverse.  The value of `ua a b f g h h'` is a
link in the universe.  Transport along it is given by `f`: this is what `uaBeta` says.  So a link is
the value of `ua` if transport along it sends every value `v` of an element `t` to the value of `f`
at `v`, moved back along `uaBeta` (`IsUa`).

* `FnData`: what the values of `f` satisfy.  They are a bijection for each element `t`.
* `backVal_isElMap`: so moving them back along `uaBeta` gives an arrow.
* `FnData.exists`, `FnData.unique`: **there is exactly one such link.**
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)
open Corners

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' c'' : Stage S}

/-- `Ψ` gives the values of the function `f` from the elements of `C` to the elements of `C'`. -/
structure FnData (C C' : SetsAt c) (f g h h' : Tm S)
    (Ψ : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Value c') : Prop where
  /-- The function has an inverse. -/
  data : EquivTerms c.world C.pt.1 C'.pt.1 f g h h'
  /-- The values are right. -/
  right : ∀ {c' : Stage S} (ρ : Map c' c) {t : Tm S} {v : Value c'},
    ((Code.el C).res ρ).Rt c' (.id c') t v →
      ((Code.el C').res ρ).Rt c' (.id c') (.app (f.subst ρ.sub) t) (Ψ c' ρ t v)
  /-- They commute with restriction. -/
  res : ∀ {c' : Stage S} (ρ : Map c' c) {t : Tm S} {v : Value c'},
    ((Code.el C).res ρ).Rt c' (.id c') t v → ∀ {c'' : Stage S} (τ : Map c'' c'),
      Ψ c'' (ρ.comp τ) (t.subst τ.sub) (v.res τ) = (Ψ c' ρ t v).res τ
  /-- The function is injective. -/
  inj : ∀ {c' : Stage S} (ρ : Map c' c) {t : Tm S} {v w : Value c'},
    ((Code.el C).res ρ).Rt c' (.id c') t v → ((Code.el C).res ρ).Rt c' (.id c') t w →
      Ψ c' ρ t v = Ψ c' ρ t w → v = w
  /-- The function is surjective. -/
  surj : ∀ {c' : Stage S} (ρ : Map c' c) {t : Tm S} {w : Value c'},
    c'.world.Has t (.el (C.pt.1.subst ρ.sub)) →
      ((Code.el C').res ρ).Rt c' (.id c') (.app (f.subst ρ.sub) t) w →
        ∃ v, ((Code.el C).res ρ).Rt c' (.id c') t v ∧ Ψ c' ρ t v = w

theorem el_good (C : SetsAt c) : (Code.el C).Good := trivial

theorem el_rigid (C : SetsAt c) : (Code.el C).Rigid := (el_good C).rigid trivial

/-- The value of the transport of `t` along `ua`, if `f t` has the value `Ψ t v`. -/
noncomputable def backVal (C C' : SetsAt c) (f g h h' : Tm S)
    (Ψ : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Value c') (c' : Stage S)
    (k : c'.corners → c.corners) (m : World.Hom c'.world (c.world.elems C.pt.2)) (v : Value c') :
    Value c' :=
  let σ := (dropMap C k m).sub
  (uaVals (C.pt.1.subst σ) (C'.pt.1.subst σ) (f.subst σ) (g.subst σ) (h.subst σ) (h'.subst σ)
    (m.sub 0) (.uni ((C'.res (dropMap C k m).map).along k))
      (Ψ c' (dropMap C k m) (m.sub 0) v)).1

namespace FnData

variable {C C' : SetsAt c} {f g h h' : Tm S}
  {Ψ : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Value c'} (H : FnData C C' f g h h' Ψ)
include H

/-- The computation rule at an element. -/
theorem beta (ρ : Map c' c) {t : Tm S} (ht : c'.world.Has t (.el (C.pt.1.subst ρ.sub))) :
    c'.world.Has (.uaBeta (C.pt.1.subst ρ.sub) (C'.pt.1.subst ρ.sub) (f.subst ρ.sub)
      (g.subst ρ.sub) (h.subst ρ.sub) (h'.subst ρ.sub) t) (.id ((Code.el C').res ρ).ty
        (Tm.uaMove (C.pt.1.subst ρ.sub) (C'.pt.1.subst ρ.sub) (f.subst ρ.sub) (g.subst ρ.sub)
          (h.subst ρ.sub) (h'.subst ρ.sub) t) (.app (f.subst ρ.sub) t)) :=
  (H.data.sub ρ.map).beta ht

/-- The value of the transport of `t`, moved along `uaBeta`, is the value of `f t`. -/
theorem uaVals_spec (ρ : Map c' c) {t : Tm S} {v : Value c'}
    (hv : ((Code.el C).res ρ).Rt c' (.id c') t v) :
    IsBack ((Code.el C').res ρ) (Tm.uaMove (C.pt.1.subst ρ.sub) (C'.pt.1.subst ρ.sub)
      (f.subst ρ.sub) (g.subst ρ.sub) (h.subst ρ.sub) (h'.subst ρ.sub) t) (.app (f.subst ρ.sub) t)
      (.uaBeta (C.pt.1.subst ρ.sub) (C'.pt.1.subst ρ.sub) (f.subst ρ.sub) (g.subst ρ.sub)
        (h.subst ρ.sub) (h'.subst ρ.sub) t) (Ψ c' ρ t v)
      (uaVals (C.pt.1.subst ρ.sub) (C'.pt.1.subst ρ.sub) (f.subst ρ.sub) (g.subst ρ.sub)
        (h.subst ρ.sub) (h'.subst ρ.sub) t (.uni ((C'.res ρ.map).along ρ.fn)) (Ψ c' ρ t v)).1
      (uaVals (C.pt.1.subst ρ.sub) (C'.pt.1.subst ρ.sub) (f.subst ρ.sub) (g.subst ρ.sub)
        (h.subst ρ.sub) (h'.subst ρ.sub) t (.uni ((C'.res ρ.map).along ρ.fn)) (Ψ c' ρ t v)).2 := by
  have ht := hv.has_id
  obtain ⟨x, l, B, -⟩ := IsBack.exists ((el_good C').res ρ).nice (H.beta ρ ht) (H.right ρ hv)
  exact Classical.epsilon_spec (p := fun r : Value c' × Value c'.sq =>
    IsBack ((Code.el C').res ρ) _ _ _ _ r.1 r.2) ⟨(x, l), B⟩

/-- The value of the transport of `t` commutes with restriction. -/
theorem uaVals_res (ρ : Map c' c) {t : Tm S} {v : Value c'}
    (hv : ((Code.el C).res ρ).Rt c' (.id c') t v) (τ : Map c'' c') :
    (uaVals (C.pt.1.subst (ρ.comp τ).sub) (C'.pt.1.subst (ρ.comp τ).sub) (f.subst (ρ.comp τ).sub)
      (g.subst (ρ.comp τ).sub) (h.subst (ρ.comp τ).sub) (h'.subst (ρ.comp τ).sub) (t.subst τ.sub)
      (.uni ((C'.res (ρ.comp τ).map).along (ρ.comp τ).fn))
        (Ψ c'' (ρ.comp τ) (t.subst τ.sub) (v.res τ))).1 =
      (uaVals (C.pt.1.subst ρ.sub) (C'.pt.1.subst ρ.sub) (f.subst ρ.sub) (g.subst ρ.sub)
        (h.subst ρ.sub) (h'.subst ρ.sub) t (.uni ((C'.res ρ.map).along ρ.fn)) (Ψ c' ρ t v)).1.res
          τ := by
  have hv' : ((Code.el C).res (ρ.comp τ)).Rt c'' (.id c'') (t.subst τ.sub) (v.res τ) := by
    rw [← Code.res_res]; exact ((el_good C).res ρ).res_right hv τ
  have K := (H.uaVals_spec ρ hv).res ((el_good C').res ρ).nice τ
  have K' := H.uaVals_spec (ρ.comp τ) hv'
  have et : (Tm.uaMove (C.pt.1.subst ρ.sub) (C'.pt.1.subst ρ.sub) (f.subst ρ.sub) (g.subst ρ.sub)
      (h.subst ρ.sub) (h'.subst ρ.sub) t).subst τ.sub = Tm.uaMove (C.pt.1.subst (ρ.comp τ).sub)
        (C'.pt.1.subst (ρ.comp τ).sub) (f.subst (ρ.comp τ).sub) (g.subst (ρ.comp τ).sub)
          (h.subst (ρ.comp τ).sub) (h'.subst (ρ.comp τ).sub) (t.subst τ.sub) := by
    simp only [Map.subst_comp]; exact Tm.moveEl_subst _ _ _ _ _
  rw [et, ← H.res ρ hv τ, Code.res_res] at K
  simp only [Exp.subst, ← Map.subst_comp] at K
  exact (K'.unique ((el_good C').res _).nice K).1

theorem backVal_isElMap {m : World.Hom (c.world.elems C.pt.2) (c.world.elems C'.pt.2)}
    (em : m.sub = H.data.move.sub) : IsElMap C C' m (backVal C C' f g h h' Ψ) := by
  rw [EquivTerms.move_sub] at em
  have hm : ∀ {c' : Stage S} {k : c'.corners → c.corners}
      {g' : World.Hom c'.world (c.world.elems C.pt.2)},
      (Tm.uaMove C.pt.1.wk C'.pt.1.wk f.wk g.wk h.wk h'.wk (.var 0)).subst g'.sub = Tm.uaMove
        (C.pt.1.subst (dropMap C k g').sub) (C'.pt.1.subst (dropMap C k g').sub)
          (f.subst (dropMap C k g').sub) (g.subst (dropMap C k g').sub)
            (h.subst (dropMap C k g').sub) (h'.subst (dropMap C k g').sub) (g'.sub 0) :=
    fun {c' k g'} => by
      refine (Tm.moveEl_subst _ _ _ _ _).trans ?_
      rw [sub_dropMap k g']
      simp only [Exp.subst, wk_subst_cons]; rfl
  have hr : ∀ {c' : Stage S} (ρ : Map c' c), ((Code.el C').res ρ).Rigid :=
    fun ρ => (el_rigid C').res ρ
  have hg : ∀ {c' : Stage S} (ρ : Map c' c), ((Code.el C').res ρ).Good :=
    fun ρ => (el_good C').res ρ
  refine ⟨fun hv => ?_, fun hv τ _ e => ?_, fun hv hw e => ?_, fun {c' k g' w} hw => ?_⟩
  · rw [at_image em, hm]
    have hv := at_iff.1 hv
    exact ((H.uaVals_spec _ hv).spec (hg _).nice (H.beta _ hv.has_id) (H.right _ hv)).1
  · subst e
    exact H.uaVals_res _ (at_iff.1 hv) τ
  · have hv := at_iff.1 hv
    have hw := at_iff.1 hw
    refine H.inj _ hv hw ?_
    have m₁ := (hr _).back_mv (hg _) (H.beta _ hv.has_id) (H.right _ hv) (H.uaVals_spec _ hv)
    have m₂ := (hr _).back_mv (hg _) (H.beta _ hw.has_id) (H.right _ hw) (H.uaVals_spec _ hw)
    have e : (uaVals _ _ _ _ _ _ _ _ _).1 = (uaVals _ _ _ _ _ _ _ _ _).1 := e
    rw [e] at m₁
    exact (hg _).mv_unique m₁ m₂
  · rw [at_image em, hm] at hw
    have ht := (World.Hom.eq_into C.pt.2 g').1
    have hβ := H.beta (dropMap C k g') ht
    have hy := (hg _).move_right hβ hw
    obtain ⟨v, hv, e⟩ := H.surj _ ht hy
    refine ⟨v, at_iff.2 hv, ?_⟩
    have m₁ := (hr _).back_mv (hg _) hβ (H.right _ hv) (H.uaVals_spec _ hv)
    have m₂ := (hg _).move_spec hβ hw
    rw [← e] at m₂
    exact (hr _).mv_inj (hg _) m₁ m₂

end FnData

/-! ## Links in the universe -/

/-- The right values of a path in the universe are the links with the given sides. -/
theorem univ_link {C C' C₁ : SetsAt c} {q : Tm S} {z : Value c.sq}
    (hq : c.world.Has q (.id .univ C.pt.1 C'.pt.1))
    (m : (Code.univ : Code c).Mv C.pt.1 C'.pt.1 q (.uni C) (.uni C₁)) :
    (Code.id .univ C.pt.1 C'.pt.1 (.uni C) (.uni C')).Rt c (.id c) q (.path z) ↔
      ∃ Z : SetsAt c.sq, z = .uni Z ∧ (Z.along fun k : c.corners => (k, false)) = C₁ ∧
        (Z.along fun k : c.corners => (k, true)) = C' := by
  have g : (Code.univ : Code c).Good := trivial
  rw [Code.right_id]
  constructor
  · rintro ⟨-, z', e, ⟨Z, rfl, -⟩, h₁, h₀⟩
    refine ⟨Z, Value.path.inj e, ?_, ?_⟩
    · exact Value.uni.inj ((Value.res_uni_side (c := c) false Z).symm.trans (g.mv_unique h₀ m))
    · exact Value.uni.inj ((Value.res_uni_side (c := c) true Z).symm.trans h₁)
  · rintro ⟨Z, rfl, h₀, h₁⟩
    refine ⟨hq, _, rfl, ⟨Z, rfl, ?_⟩, ?_, ?_⟩
    · have := congrArg (fun D : SetsAt c => D.pt.1) h₁
      exact this
    · exact (Value.res_uni_side (c := c) true Z).trans (congrArg _ h₁)
    · subst h₀; rw [Value.res_uni_side (c := c) false Z]; exact m

/-- The values of a transport for a link and for a constant link are joined by the link. -/
theorem moveVal_link {C C' C₁ : SetsAt c} {b q : Tm S} {Z : SetsAt c.sq}
    (hz : (Code.id .univ C.pt.1 b (.uni C) (.uni C')).Rt c (.id c) q (.path (.uni Z)))
    (hz₀ : (Code.id .univ C.pt.1 b (.uni C) (.uni C₁)).Rt c (.id c) q
      (.path ((Value.uni C₁).res c.pr)))
    {m : World.Hom (c.world.elems C.pt.2) (c.world.elems Z.pt.2)}
    (em : m.sub = cons (Tm.moveEl C.pt.1.wk b.wk q.wk (.var 0))
      (World.Hom.drop (World.el_ty C.pt.2.hasUniverse C.pt.2)).sub)
    {f : c'.corners → c.corners} {g : World.Hom c'.world (c.world.elems C.pt.2)} {v : Value c'}
    (hv : C.At f g v) : ∃ e : Value c'.sq,
      Corners.At (K := c.corners × Bool) (c := c'.sq) Z (IsElMap.both f) (m.comp g) e ∧
        e.res (c'.side false) = moveVal C b q ((Value.uni C₁).res c.pr) c' f g v ∧
          e.res (c'.side true) = moveVal C b q (.uni Z) c' f g v := by
  let ρ := dropMap C f g
  have hz' := univ_res hz ρ
  have hz₁ := univ_res hz₀ ρ
  have hv := at_iff.1 hv
  have I := (el_right (C := (C.res ρ.map).along ρ.fn) (C' := (C'.res ρ.map).along ρ.fn) hz' hv).1
  have I₀ := (el_right (C := (C.res ρ.map).along ρ.fn) (C' := (C₁.res ρ.map).along ρ.fn) hz₁ hv).1
  have e₀ : ((Value.uni C₁).res c.pr).res ρ.sq = ((Value.uni C₁).res ρ).res c'.pr := by
    rw [Value.res_res, Value.res_res, Stage.pr_comp]
  have hz₂ : (Code.id .univ (C.pt.1.subst ρ.sub) (b.subst ρ.sub) ((Value.uni C).res ρ)
      ((Value.uni C₁).res ρ)).Rt c' (.id c') (q.subst ρ.sub)
        (.path (((Value.uni C₁).res ρ).res c'.pr)) := by rw [← e₀]; exact hz₁
  have hs : ∀ {z}, IsInduction (elFamily ((C.res ρ.map).along ρ.fn).pt.1
      (.uni ((C.res ρ.map).along ρ.fn))) (g.sub 0) v (b.subst ρ.sub) (q.subst ρ.sub)
        (((Value.uni C₁).res c.pr).res ρ.sq) z → IsInduction (elFamily
          ((C.res ρ.map).along ρ.fn).pt.1 (.uni ((C.res ρ.map).along ρ.fn))) (g.sub 0) v
            (b.subst ρ.sub) (q.subst ρ.sub) (((Value.uni C₁).res ρ).res c'.pr) z := fun h => by
    rw [← e₀]; exact h
  obtain ⟨e, E, e₁⟩ := IsInduction.link (elFamily_good ((C.res ρ.map).along ρ.fn)) elFamily_code
    hz₂ (hs I₀) I
  refine ⟨e, ?_, E.side, e₁⟩
  have r : ((Code.el Z).res ρ.sq).Rt c'.sq (.id _) (Tm.moveEl (C.pt.1.subst ρ.sub)
    (b.subst ρ.sub) (q.subst ρ.sub) (g.sub 0)) e := E.right
  rw [Code.rt_res_id] at r
  refine At.of_rt (ρ := ρ.sq) r ?_
  have hm : (Tm.moveEl C.pt.1.wk b.wk q.wk (.var 0)).subst g.sub = Tm.moveEl (C.pt.1.subst ρ.sub)
      (b.subst ρ.sub) (q.subst ρ.sub) (g.sub 0) := by
    rw [Tm.moveEl_subst, sub_dropMap f g]
    simp only [wk_subst_cons]; rfl
  rw [← hm]
  funext i
  refine (congrArg (fun σ : Nat → Tm S => (σ i).subst g.sub) em).trans ?_
  cases i <;> rfl

/-- `z` is the value of `ua a b f g h h'`, if `Ψ` gives the values of `f`. -/
def IsUaLink (C C' : SetsAt c) (f g h h' : Tm S)
    (Ψ : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Value c') (z : Value c.sq) : Prop :=
  (Code.id .univ C.pt.1 C'.pt.1 (.uni C) (.uni C')).Rt c (.id c) (.ua C.pt.1 C'.pt.1 f g h h')
    (.path z) ∧ ∀ (c' : Stage S) (k : c'.corners → c.corners)
      (m : World.Hom c'.world (c.world.elems C.pt.2)) (v : Value c'), C.At k m v →
        moveVal C C'.pt.1 (.ua C.pt.1 C'.pt.1 f g h h') z c' k m v =
          backVal C C' f g h h' Ψ c' k m v

/-- Two values of an element of a link are equal if one side is. -/
theorem at_side_ext {Z : SetsAt c.sq} {f : c'.corners → c.corners}
    {g : World.Hom c'.world (c.world.elems Z.pt.2)} {e e' : Value c'.sq}
    (h : Corners.At (K := c.corners × Bool) (c := c'.sq) Z (IsElMap.both f) g e)
    (h' : Corners.At (K := c.corners × Bool) (c := c'.sq) Z (IsElMap.both f) g e') (i : Bool)
    (E : e.res (c'.side i) = e'.res (c'.side i)) : e = e' := by
  have r := (at_iff (C := Z) (c' := c'.sq) (f := IsElMap.both f)).1 h
  have r' := (at_iff (C := Z) (c' := c'.sq) (f := IsElMap.both f)).1 h'
  exact ((el_rigid Z).res _).side_ext i r r' E

namespace FnData

variable {C C' : SetsAt c} {f g h h' : Tm S}
  {Ψ : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Value c'} (H : FnData C C' f g h h' Ψ)
include H

/-- The map of worlds of the function `f`, into the elements of a point that is equal to `C'.pt`. -/
theorem exists_hom {K : Type} {Z : Points c.world K} (e : Z.pt = C'.pt) :
    ∃ m : World.Hom (c.world.elems C.pt.2) (c.world.elems Z.pt.2), m.sub = H.data.move.sub ∧
      (SetSystem.pull.{u, max u 1} m).IsEquivalence := by
  obtain ⟨p, o, n, nc⟩ := Z
  dsimp only at e
  subst e
  exact ⟨H.data.move, rfl, EquivTerms.pull_move_isEquivalence.{u, max u 1} H.data⟩

/-- The start of a link of `ua`, and transport along the constant link. -/
theorem exists_start : ∃ C₁ : SetsAt c, C₁.pt = C'.pt ∧
    (Code.univ : Code c).Mv C.pt.1 C'.pt.1 (.ua C.pt.1 C'.pt.1 f g h h') (.uni C) (.uni C₁) ∧
    (Code.id .univ C.pt.1 C'.pt.1 (.uni C) (.uni C₁)).Rt c (.id c) (.ua C.pt.1 C'.pt.1 f g h h')
      (.path ((Value.uni C₁).res c.pr)) := by
  have g : (Code.univ : Code c).Good := trivial
  have hq := H.data.path
  have hx : (Code.univ : Code c).Rt c (.id c) C.pt.1 (.uni C) := ⟨C, rfl, rfl⟩
  have m := g.move_spec hq hx
  have r := g.move_right hq hx
  obtain ⟨C₁, e, p⟩ := id r
  rw [e] at m r
  exact ⟨C₁, Subtype.ext p, m, g.const_path hq r m⟩

/-- The link of `ua` sends the values of one arrow to those of the other. -/
theorem sends_iff {C₁ : SetsAt c} (hz₀ : (Code.id .univ C.pt.1 C'.pt.1 (.uni C) (.uni C₁)).Rt c
      (.id c) (.ua C.pt.1 C'.pt.1 f g h h') (.path ((Value.uni C₁).res c.pr))) {Z : SetsAt c.sq}
    (hz : (Code.id .univ C.pt.1 C'.pt.1 (.uni C) (.uni C')).Rt c (.id c)
      (.ua C.pt.1 C'.pt.1 f g h h') (.path (.uni Z)))
    {m : World.Hom (c.world.elems C.pt.2) (c.world.elems Z.pt.2)} (em : m.sub = H.data.move.sub) :
    IsElMap.Sends (K := c.corners) C Z m
      (moveVal C C'.pt.1 (.ua C.pt.1 C'.pt.1 f g h h') ((Value.uni C₁).res c.pr))
      (backVal C C' f g h h' Ψ) ↔ IsUaLink C C' f g h h' Ψ (.uni Z) := by
  have em := em.trans H.data.move_sub
  constructor
  · intro s
    refine ⟨hz, fun c' k n v hv => ?_⟩
    obtain ⟨e, he, e₀, e₁⟩ := moveVal_link hz hz₀ em hv
    exact e₁.symm.trans (s hv he e₀)
  · rintro ⟨-, s⟩ c' k n v e hv he e₀
    obtain ⟨e', he', e₀', e₁'⟩ := moveVal_link hz hz₀ em hv
    obtain rfl := at_side_ext he he' false (e₀.trans e₀'.symm)
    exact e₁'.trans (s c' k n v hv)

/-- **There is a link of the path of `f`.** -/
theorem «exists» : ∃ z, IsUaLink C C' f g h h' Ψ z := by
  obtain ⟨C₁, hp, hm, hz₀⟩ := H.exists_start
  obtain ⟨p, o, n, nc⟩ := C₁
  dsimp only at hp
  subst hp
  have I₁ := moveVal_isElMap hz₀ (m := H.data.move) H.data.move_sub
  have I₂ := H.backVal_isElMap (m := H.data.move) rfl
  have := EquivTerms.pull_move_isEquivalence.{u, max u 1} H.data
  obtain ⟨Z, e₀, e₁, s⟩ := IsElMap.exists_cyl (K := c.corners) (m := H.data.move) I₁ I₂
  have hz := (univ_link H.data.path hm).2 ⟨Z, rfl, e₀, e₁⟩
  obtain ⟨m, em, -⟩ := H.exists_hom (Z := Z) (congrArg Corners.pt e₁ :)
  exact ⟨_, (H.sends_iff hz₀ hz em).1 (s m em)⟩

/-- **There is only one link of the path of `f`.** -/
theorem unique {z z' : Value c.sq} (h₁ : IsUaLink C C' f g h h' Ψ z)
    (h₂ : IsUaLink C C' f g h h' Ψ z') : z = z' := by
  obtain ⟨C₁, hp, hm, hz₀⟩ := H.exists_start
  obtain ⟨Z, rfl, e₀, e₁⟩ := (univ_link H.data.path hm).1 h₁.1
  obtain ⟨Z', rfl, e₀', e₁'⟩ := (univ_link H.data.path hm).1 h₂.1
  have p : Z.pt = C'.pt := congrArg Corners.pt e₁
  have p' : Z'.pt = C'.pt := congrArg Corners.pt e₁'
  obtain ⟨m, em, _⟩ := H.exists_hom p
  obtain ⟨m', em', _⟩ := H.exists_hom p'
  obtain ⟨m₁, em₁, _⟩ := H.exists_hom hp
  have I₁ := moveVal_isElMap hz₀ (m := m₁) (em₁.trans H.data.move_sub)
  have I₂ := H.backVal_isElMap (m := H.data.move) rfl
  refine congrArg Value.uni ?_
  exact (IsElMap.cyl_unique (K := c.corners) (m := m) (p'.trans p.symm) (em'.trans em.symm)
    (I₁.congr e₀.symm (em₁.trans em.symm)) (I₂.congr e₁.symm em.symm) (e₀'.trans e₀.symm)
    (e₁'.trans e₁.symm) ((H.sends_iff hz₀ h₁.1 em).2 h₁) ((H.sends_iff hz₀ h₂.1 em').2 h₂)).symm

end FnData

end ComputationalPaths.DependentPath
