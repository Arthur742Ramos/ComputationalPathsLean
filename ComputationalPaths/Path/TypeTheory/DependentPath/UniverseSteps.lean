/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Links

/-!
# The statements for the universe

The eight statements of `Below` for the code of the universe and for the code of the elements of a
point of it.  For the universe they are statements about sets at several corners
(`UniverseCorners.lean`), as for points of the base.  An element is determined by its value at one
corner (`IsElt.ext`), so for elements all statements follow from `IsElt.extend` and `IsElt.lift`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

namespace Code

/-! ## The universe -/

section Univ

variable {A : Ty S} {a b p : Tm S} {h : c.world.Has a A} {hp : c.world.Has p (.id A a b)}

theorem combExt_univ : (univ : Code c.sq).CombExt := by
  rintro t _ _ ⟨D, rfl, -⟩ ⟨D', rfl, -⟩ h h'
  refine congrArg Value.uni (Corners.comb_ext (K := c.corners) ?_ fun k => ?_)
  · exact Value.uni.inj ((Value.res_uni_side (c := c) false D).symm.trans
      (h.trans (Value.res_uni_side (c := c) false D')))
  · exact Value.uni.inj ((Value.res_uni_part (c := c.sq) (fun e : Bool => (k, e)) D).symm.trans
      ((h' k).trans (Value.res_uni_part (c := c.sq) (fun e : Bool => (k, e)) D')))

theorem comb_univ : (univ : Code c.sq).Comb := by
  rintro t _ E ⟨D, rfl, hD⟩ hE e
  choose F eF pF using hE
  obtain ⟨G, g, g'⟩ := Corners.exists_comb D F fun k => by
    have := e k
    rw [eF k, Stage.tip, Stage.dot, Stage.dot, Value.res_uni_part, Value.res_uni_part] at this
    exact Value.uni.inj this
  refine ⟨.uni G, ⟨G, rfl, ?_⟩, ?_, fun k => ?_⟩
  · exact (congrArg (fun D => D.pt.1) g).trans hD
  · exact (Value.res_uni_side (c := c) false G).trans (congrArg Value.uni g)
  · rw [eF k, ← g' k]; exact Value.res_uni_part (c := c.sq) _ _

theorem ext_univ : (univ : Code c.sq).Ext := by
  rintro e t _ ⟨D, rfl, hD⟩
  exact ⟨_, ⟨D.along Prod.fst, rfl, hD⟩, Value.res_uni_side (c := c) e (D.along Prod.fst),
    Value.flat_uni.2 rfl⟩

theorem extUnique_univ : (univ : Code c.sq).ExtUnique := by
  rintro e t _ _ ⟨D, rfl, -⟩ ⟨D', rfl, -⟩ f f' h
  have f := (Value.flat_uni (c := c)).1 f
  have f' := (Value.flat_uni (c := c)).1 f'
  have h := (Value.res_uni_side (c := c) e D).symm.trans
    (h.trans (Value.res_uni_side (c := c) e D'))
  refine congrArg Value.uni (f.symm.trans (Eq.trans ?_ f'))
  have := congrArg (Corners.along (Prod.fst : c.corners × Bool → c.corners)) (Value.uni.inj h)
  have k : ∀ {D : SetsAt c.sq},
      Corners.along (fun k : c.corners × Bool => (k.1, false)) D = D →
      Corners.along (fun k : c.corners × Bool => (k.1, false)) D =
        (Corners.along (fun k : c.corners => (k, e)) D).along Prod.fst := fun {D} f =>
    congrArg (Corners.along fun k : c.corners × Bool => (k.1, e)) f
  rw [k f, k f']; exact this

theorem pathExt_univ : (univ : Code (c.path h)).PathExt h hp := by
  rintro u _ _ ⟨D, rfl, -⟩ ⟨D', rfl, -⟩ e e'
  refine congrArg Value.uni (Corners.lift_unique h hp (Value.uni.inj e) fun k => ?_)
  have := e' k
  rw [Stage.dot, Value.res_uni_part, Value.res_uni_part] at this
  exact Value.uni.inj this

theorem full_univ : (univ : Code (c.path h)).Full h hp := by
  intro u x L H HL e
  obtain ⟨k₀⟩ := c.ne
  obtain ⟨D, rfl, hD⟩ := H
  choose E eE pE using HL
  obtain ⟨F, eF, eF'⟩ := Corners.lift_corners h hp D E
    (fun k => Subtype.ext ((pE k).trans (pE _).symm)) fun k => by
      have := e k
      rw [eE k, Stage.dot, Value.res_uni_part] at this
      exact Value.uni.inj this
  refine ⟨.uni F, ⟨F, rfl, ?_⟩, congrArg Value.uni eF, fun k => ?_⟩
  · exact (congrArg (fun D => D.pt.1) (eF' k₀)).trans (pE k₀)
  · rw [eE k, ← eF' k]; exact Value.res_uni_part (c := c.path h) _ _

theorem lift_univ : (univ : Code (c.path h)).Lift h hp := by
  intro u x hu H
  obtain ⟨D, rfl, hD⟩ := H
  obtain ⟨Y, κ, s⟩ := Corners.StdLift.exists (hp := hp) hu D hD
  exact ⟨.uni Y, .uni κ, ⟨Y, rfl, s.pt_lift⟩, ⟨κ, rfl, s.pt_cyl⟩,
    (Value.res_uni_side _ _).trans (congrArg _ s.start),
    (Value.res_uni_side _ _).trans (congrArg _ s.end), ⟨_, _, _, rfl, rfl, rfl, s⟩⟩

theorem unique_univ : (univ : Code (c.path h)).Unique h hp := by
  intro u x Y Y' κ κ' H H'
  obtain ⟨D, Z, μ, rfl, rfl, rfl, s⟩ := H.std
  obtain ⟨D', Z', μ', e, rfl, rfl, s'⟩ := H'.std
  obtain rfl := Value.uni.inj e
  exact ⟨congrArg _ (s.unique s').1, congrArg _ (s.unique s').2⟩

end Univ

/-! ## Elements -/

section El

variable {A : Ty S} {a b p : Tm S} {h : c.world.Has a A} {hp : c.world.Has p (.id A a b)}

/-- The right values of an element, for a restricted code. -/
theorem right_el {C : SetsAt c} {ρ : Map c' c} {t : Tm S} {x : Value c'} :
    ((el C).res ρ).Rt c' (.id c') t x ↔ ∃ y, x = .elt y ∧ IsElt C ρ.map ρ.fn t y := by
  rw [rt_res_id]; rfl

theorem elt_ext {C : SetsAt c.sq} {t : Tm S} {x y : Value c.sq}
    (hx : (el C).Rt _ (.id _) t x) (hy : (el C).Rt _ (.id _) t y) (e : Bool)
    (h : x.res (c.side e) = y.res (c.side e)) : x = y := by
  obtain ⟨x, rfl, hx⟩ := hx
  obtain ⟨y, rfl, hy⟩ := hy
  refine congrArg Value.elt (hx.ext hy (fun k : c.corners => (k, e)) ?_)
  exact Value.elt.inj h

theorem combExt_el {C : SetsAt c.sq} : (el C : Code c.sq).CombExt :=
  fun hx hy h _ => elt_ext hx hy false h

theorem extUnique_el {C : SetsAt c.sq} : (el C : Code c.sq).ExtUnique :=
  fun e _ _ _ hx hy _ _ h => elt_ext hx hy e h

theorem ext_el {C : SetsAt c.sq} : (el C : Code c.sq).Ext := by
  intro e t x H
  obtain ⟨x, rfl, hx⟩ := right_el.1 H
  obtain ⟨y, hy, e'⟩ := IsElt.extend (C := C) (ρ := .id _) (f := _root_.id)
    (g := fun k : c.corners => (k, e)) (t := t) (x := x) hx
  exact ⟨.elt y, ⟨y, rfl, hy⟩, congrArg Value.elt e', trivial⟩

theorem comb_el {C : SetsAt c.sq} : (el C : Code c.sq).Comb := by
  intro t x E hx hE h
  obtain ⟨y, hy, rfl, -⟩ := ext_el false hx
  refine ⟨y, hy, rfl, fun k => ?_⟩
  obtain ⟨y, rfl, hy⟩ := hy
  obtain ⟨z, e, hz⟩ := right_el.1 (hE k)
  have h := h k
  rw [e] at h ⊢
  have h := Value.elt.inj h
  refine congrArg Value.elt (IsElt.ext_at ?_ hz false fun Δ θ => ?_)
  · have := hy.res (.id _) (fun e : Bool => (k, e))
    rwa [show t.subst (World.Hom.id c.sq.world).sub = t from Exp.subst_var _] at this
  · exact (congrFun (congrFun (congrFun h Δ) θ) ()).symm

/-- Two elements over a path are equal if their restrictions to an end are. -/
theorem elt_path_ext {C : SetsAt (c.path h)} {u : Tm S} {x y : Value (c.path h)}
    (hx : (el C).Rt _ (.id _) u x) (hy : (el C).Rt _ (.id _) u y)
    (e : x.res (c.at h hp) = y.res (c.at h hp)) : x = y := by
  obtain ⟨x, rfl, hx⟩ := hx
  obtain ⟨y, rfl, hy⟩ := hy
  exact congrArg Value.elt (hx.path_ext hp hy (Value.elt.inj e))

theorem pathExt_el {C : SetsAt (c.path h)} : (el C).PathExt h hp :=
  fun hx hy e _ => elt_path_ext hx hy e

/-- An element at an end of a path comes from an element over the path. -/
theorem elt_lift {C : SetsAt (c.path h)} {u : Tm S} {x : Value c}
    (hu : (c.path h).world.Has u (el C).ty)
    (H : ((el C).res (c.at h hp)).Rt c (.id c) (u.subst (inst₂ b p)) x) :
    ∃ Y, (el C).Rt _ (.id _) u Y ∧ Y.res (c.at h hp) = x := by
  obtain ⟨x, rfl, hx⟩ := right_el.1 H
  obtain ⟨y, hy, e⟩ := hx.lift hp hu
  exact ⟨.elt y, ⟨y, rfl, hy⟩, congrArg Value.elt e⟩

theorem full_el {C : SetsAt (c.path h)} : (el C).Full h hp := by
  intro u x L H HL e
  have hu := (HL c.ne.some).has_var rfl
  obtain ⟨Y, hY, rfl⟩ := elt_lift hu H
  refine ⟨Y, hY, rfl, fun k => ?_⟩
  have g : (el C).Good := trivial
  have hY' := g.res_var hY (ρ := (c.path h).dot k) rfl
  refine elt_path_ext (c := c.on Unit) (h := h) (hp := hp) hY' (HL k) ?_
  refine Eq.trans ?_ (e k).symm
  refine (Value.res_res Y _ _).trans (Eq.trans ?_ (Value.res_res Y _ _).symm)
  exact congrArg Y.res (Map.ext (World.Hom.comp_id _).symm rfl)

theorem lift_el {C : SetsAt (c.path h)} : (el C).Lift h hp := by
  intro u x hu H
  obtain ⟨Y, hY, rfl⟩ := elt_lift hu H
  have g : (el C).Good := trivial
  refine ⟨Y, (Y.res (c.at h hp)).res c.pr, hY, ?_, ?_, ?_, ?_⟩
  · have := g.res_right hY ((c.at h hp).comp c.pr)
    rw [← Value.res_res, Map.subst_comp, Stage.sub_pr, Exp.subst_var] at this; exact this
  · rw [Value.res_res, Stage.pr_side, Value.res_id]
  · rw [Value.res_res, Stage.pr_side, Value.res_id]
  · trivial

theorem unique_el {C : SetsAt (c.path h)} : (el C).Unique h hp := by
  intro u x Y Y' κ κ' H H'
  have e : κ = κ' := elt_ext H.cyl H'.cyl true (H.end.trans H'.end.symm)
  refine ⟨?_, e⟩
  exact elt_path_ext H.right H'.right (H.start.symm.trans
    ((congrArg (Value.res · _) e).trans H'.start))

end El

end Code

end ComputationalPaths.DependentPath
