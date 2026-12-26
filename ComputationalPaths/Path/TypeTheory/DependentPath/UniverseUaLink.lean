/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseArrows
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseTransport
import ComputationalPaths.Path.TypeTheory.DependentPath.OperationValues

/-!
# Transport of the values of elements along a path in the universe

Let `z` be the value of a path `q` in the universe from the point `C` to the point `C'`.  Transport
along `q` sends the right values of an element `t` of `C` to right values of the transported
element.

* `el_right`, `el_inj`, `el_surj`: this is a bijection for each `t`.
* `Corners.dropMap`, `Corners.at_iff`: a map to the world with one more element of `C` is a map to
  the world and a value of an element over it.
* `moveVal`, `moveVal_isElMap`: **transport is a function on values that gives an arrow** from `C`
  to `C'`, in the sense of `UniverseArrows.lean`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' c'' : Stage S}

/-! ## Transport of elements -/

theorem elFamily_res (a : Tm S) (x : Value c) (ρ : Map c' c) :
    (elFamily a x).res ρ = elFamily (a.subst ρ.sub) (x.res ρ) := rfl

section Transport

variable {C C' : SetsAt c} {q t b : Tm S} {v w : Value c} {z : Value c.sq}

theorem elFamily_good (C : SetsAt c) : (elFamily C.pt.1 (.uni C)).Good where
  code := trivial
  ty := rfl
  val := ⟨C, rfl, rfl⟩
  mot h := .el C.pt.2.hasUniverse (World.Hom.end_ok h)
  fam := by
    rintro c' ρ y q vy vq ⟨⟨D, rfl, -⟩, -⟩
    trivial
  fam_ty := by
    rintro c' ρ y q vy vq ⟨⟨D, rfl, e⟩, -⟩
    exact congrArg Exp.el e
  fam_res := by
    intro c' ρ y q vy vq _ c'' τ
    exact Code.ofVal_res vy τ

theorem elFamily_code : (elFamily C.pt.1 (.uni C)).mot.HasCode := trivial

theorem el_start (hv : (Code.el C).Rt c (.id c) t v) : (elFamily C.pt.1 (.uni C)).Start t v := hv

variable (hz : (Code.id .univ C.pt.1 b (.uni C) (.uni C')).Rt c (.id c) q (.path z))
include hz

/-- The transport of a right value is right. -/
theorem el_right (hv : (Code.el C).Rt c (.id c) t v) :
    IsInduction (elFamily C.pt.1 (.uni C)) t v b q z (jVal (elFamily C.pt.1 (.uni C)) t v b q z) ∧
      (Code.el C').Rt c (.id c) (Tm.moveEl C.pt.1 b q t)
        (jVal (elFamily C.pt.1 (.uni C)) t v b q z) :=
  jVal_spec (elFamily_good C) hz (el_start hv)

theorem el_inj (hv : (Code.el C).Rt c (.id c) t v) (hw : (Code.el C).Rt c (.id c) t w)
    (e : jVal (elFamily C.pt.1 (.uni C)) t v b q z = jVal (elFamily C.pt.1 (.uni C)) t w b q z) :
    v = w := by
  have K := (el_right hz hw).1
  rw [← e] at K
  exact (el_right hz hv).1.inj (elFamily_good C) elFamily_code hz
    ((elFamily_good C).start_has (el_start hv)) K

theorem el_surj (ht : c.world.Has t (.el C.pt.1))
    (hw : (Code.el C').Rt c (.id c) (Tm.moveEl C.pt.1 b q t) w) :
    ∃ v, (Code.el C).Rt c (.id c) t v ∧ jVal (elFamily C.pt.1 (.uni C)) t v b q z = w := by
  have hD := elFamily_good C
  obtain ⟨Y, κ, R⟩ := IsRefl.exists (h := hD.has) hD.code hD.ty hD.val
  obtain ⟨v, hv, I⟩ := IsInduction.surj hD elFamily_code hz ht hw R
  exact ⟨v, hv, jVal_eq hD hz I⟩

end Transport

/-! ## Points of the world with one more element -/

namespace Corners

variable {C C' : SetsAt c}

/-- The map of stages that belongs to a map to the world with one more element. -/
abbrev dropMap (C : SetsAt c) (f : c'.corners → c.corners)
    (g : World.Hom c'.world (c.world.elems C.pt.2)) : Map c' c := ⟨(World.Hom.drop _).comp g, f⟩

theorem sub_dropMap (f : c'.corners → c.corners) (g : World.Hom c'.world (c.world.elems C.pt.2)) :
    g.sub = cons (g.sub 0) (dropMap C f g).sub := by
  funext i; cases i <;> rfl

/-- The right values of an element, for the restricted point. -/
theorem at_iff {f : c'.corners → c.corners} {g : World.Hom c'.world (c.world.elems C.pt.2)}
    {v : Value c'} : C.At f g v ↔ ((Code.el C).res (dropMap C f g)).Rt c' (.id c') (g.sub 0) v := by
  rw [Code.rt_res_id, rt_el]
  constructor
  · intro h; exact ⟨g, sub_dropMap f g, h⟩
  · rintro ⟨g', e, h⟩
    obtain rfl : g' = g := World.Hom.ext (e.trans (sub_dropMap f g).symm)
    exact h

/-- The right values of the image of an element. -/
theorem at_image {m : World.Hom (c.world.elems C.pt.2) (c.world.elems C'.pt.2)} {M : Tm S}
    (em : m.sub = cons M (World.Hom.drop (World.el_ty C.pt.2.hasUniverse C.pt.2)).sub)
    {f : c'.corners → c.corners} {g : World.Hom c'.world (c.world.elems C.pt.2)} {v : Value c'} :
    C'.At f (m.comp g) v ↔
      ((Code.el C').res (dropMap C f g)).Rt c' (.id c') (M.subst g.sub) v := by
  have es : (m.comp g).sub = cons (M.subst g.sub) (dropMap C f g).sub := by
    funext i
    refine (congrArg (fun σ : Nat → Tm S => (σ i).subst g.sub) em).trans ?_
    cases i <;> rfl
  rw [Code.rt_res_id, rt_el]
  constructor
  · intro h; exact ⟨_, es, h⟩
  · rintro ⟨g', e, h⟩
    obtain rfl : g' = m.comp g := World.Hom.ext (e.trans es.symm)
    exact h

theorem dropMap_comp {f : c'.corners → c.corners} {g : World.Hom c'.world (c.world.elems C.pt.2)}
    (τ : Map c'' c') : dropMap C (f ∘ τ.fn) (g.comp τ.map) = (dropMap C f g).comp τ := rfl

end Corners

open Corners

/-- The transport of values along `z`. -/
noncomputable def moveVal (C : SetsAt c) (b q : Tm S) (z : Value c.sq) (c' : Stage S)
    (f : c'.corners → c.corners) (g : World.Hom c'.world (c.world.elems C.pt.2)) (v : Value c') :
    Value c' :=
  jVal ((elFamily C.pt.1 (.uni C)).res (dropMap C f g)) (g.sub 0) v (b.subst (dropMap C f g).sub)
    (q.subst (dropMap C f g).sub) (z.res (dropMap C f g).sq)

/-- A right path in the universe, after restriction. -/
theorem univ_res {C C' : SetsAt c} {b q : Tm S} {z : Value c.sq}
    (hz : (Code.id .univ C.pt.1 b (.uni C) (.uni C')).Rt c (.id c) q (.path z)) (ρ : Map c' c) :
    (Code.id .univ (C.pt.1.subst ρ.sub) (b.subst ρ.sub) (.uni ((C.res ρ.map).along ρ.fn))
      (.uni ((C'.res ρ.map).along ρ.fn))).Rt c' (.id c') (q.subst ρ.sub) (.path (z.res ρ.sq)) :=
  ((elFamily_good C).id_good hz).res_right hz ρ

/-- **Transport is a function on values that gives an arrow.** -/
theorem moveVal_isElMap {C C' : SetsAt c} {b q : Tm S} {z : Value c.sq}
    (hz : (Code.id .univ C.pt.1 b (.uni C) (.uni C')).Rt c (.id c) q (.path z))
    {m : World.Hom (c.world.elems C.pt.2) (c.world.elems C'.pt.2)}
    (em : m.sub = cons (Tm.moveEl C.pt.1.wk b.wk q.wk (.var 0))
      (World.Hom.drop (World.el_ty C.pt.2.hasUniverse C.pt.2)).sub) :
    IsElMap C C' m (moveVal C b q z) := by
  have hz' := fun {c' : Stage S} (ρ : Map c' c) => univ_res hz ρ
  have hm : ∀ {c' : Stage S} {f : c'.corners → c.corners}
      {g : World.Hom c'.world (c.world.elems C.pt.2)},
      (Tm.moveEl C.pt.1.wk b.wk q.wk (.var 0)).subst g.sub = Tm.moveEl
        (C.pt.1.subst (dropMap C f g).sub) (b.subst (dropMap C f g).sub)
          (q.subst (dropMap C f g).sub)
          (g.sub 0) := fun {c' f g} => by
    rw [Tm.moveEl_subst, sub_dropMap f g]
    simp only [wk_subst_cons]; rfl
  refine ⟨fun h => ?_, fun h τ _ e => ?_, fun h h' e => ?_, fun {c' f g w} h => ?_⟩
  · rw [at_image em, hm]
    exact (el_right (hz' _) (at_iff.1 h)).2
  · subst e
    have := jVal_res ((elFamily_good C).res _) (hz' _) (at_iff.1 h) τ
    refine Eq.trans ?_ this
    rw [moveVal, dropMap_comp, elFamily_res, elFamily_res, elFamily_res, Map.subst_comp,
      Map.subst_comp, Map.subst_comp, Value.res_res, Value.res_res, ← Stage.sq_comp]
    rfl
  · exact el_inj (C := (C.res (dropMap C _ _).map).along (dropMap C _ _).fn) (hz' _)
      (at_iff.1 h) (at_iff.1 h') e
  · rw [at_image em, hm] at h
    obtain ⟨v, hv, e⟩ := el_surj (C := (C.res (dropMap C f g).map).along (dropMap C f g).fn)
      (hz' _) (World.Hom.eq_into C.pt.2 g).1 h
    exact ⟨v, at_iff.2 hv, e⟩

end ComputationalPaths.DependentPath
