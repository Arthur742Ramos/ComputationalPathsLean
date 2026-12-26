/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Triangle
import ComputationalPaths.Path.TypeTheory.DependentPath.Leaves
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseRigid

/-!
# Moving a value along the image of a path

Let `u` be a term that depends on the end of a path from `a` and on the path, and let `Z` be a right
value of `u` over the path variable, in a type whose values are sets.  Then the restrictions of `Z`
to the two ends of a path `q` are related by the image `Tm.map A u a b q` of `q`
(`Code.Rigid.mv_map`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

namespace Code.Rigid

variable {T : Code c} (hT : T.Rigid) (hg : T.Good)
include hT hg

/-- Nothing moves along a trivial path. -/
theorem mv_refl {a : Tm S} {x : Value c} (hx : T.Rt c (.id c) a x) : T.Mv a a (.refl a) x x := by
  have h : c.world.Has a T.ty := by have := hx.has; rwa [Map.subst_id] at this
  obtain ⟨Y, κ, I⟩ := IsRefl.exists (h := h) hg rfl hx
  have := I.mv rfl (.refl h.regular.2 h)
  rwa [← I.start, hT.link_ends hg I.cyl, I.end] at this

variable {B : Ty S} {a b q u : Tm S} (h : c.world.Has a B) (hq : c.world.Has q (.id B a b))
  (hu : (c.path h).world.Has u T.ty.wk.wk)
include hu

/-- **The values at the two ends of a path are related by the image of the path.** -/
theorem mv_map {Z : Value (c.path h)} (hZ : (T.res (c.back h)).Rt _ (.id _) u Z) :
    T.Mv (u.subst (inst₂ a (.refl a))) (u.subst (inst₂ b q)) (Tm.map T.ty u a b q)
      (Z.res (c.base h)) (Z.res (c.at h hq)) := by
  let P := c.path h
  let u₀ := u.subst (inst₂ a (.refl a))
  let M := Tm.map T.ty.wk.wk u.wkOver a.wk.wk (.var 1) (.var 0)
  have hA : Derivable X.rel (.ty c.world.ctx T.ty) := by
    have := (hu.sub (World.Hom.base h)).regular.2
    rwa [show T.ty.wk.wk.subst (World.Hom.base h).sub = _ from Exp.wk_wk_inst₂ _ _ _] at this
  have back : ∀ {k} (t : Exp S k), t.subst (c.back h).sub = t.wk.wk := fun t =>
    World.Hom.subst_back t h
  have gT := hg.res (c.back h)
  have rT := hT.res (c.back h)
  have hM : P.world.Has M (.id (T.res (c.back h)).ty (u₀.subst (c.back h).sub) u) := by
    rw [ty_res, back, back]
    exact Derivable.mapOver c.world.ok h.regular.2 h hA hu
  have r₀ : T.Rt c (.id c) u₀ (Z.res (c.base h)) := by
    have := gT.res_right hZ (c.base h)
    rwa [res_res, Stage.back_base, res_id] at this
  have r₁ := hg.res_right r₀ (c.back h)
  have m := gT.nice.move_spec hM r₁
  have r := gT.nice.move_right hM r₁
  set Z' := (T.res (c.back h)).move (u₀.subst (c.back h).sub) u M
    ((Z.res (c.base h)).res (c.back h))
  have m' : ∀ {b q : Tm S} (hq : c.world.Has q (.id B a b)),
      T.Mv u₀ (u.subst (inst₂ b q)) (Tm.map T.ty u a b q) (Z.res (c.base h))
        (Z'.res (c.at h hq)) := fun hq => by
    have := m.res gT (c.at h hq)
    rw [res_res, Stage.back_at, res_id, Value.res_res _ (c.back h), Stage.back_at, Value.res_id,
      back] at this
    rw [show M.subst (c.at h hq).sub = _ from mapOver_inst₂ _ _ _ _ _,
      show u₀.wk.wk.subst (c.at h hq).sub = _ from Exp.wk_wk_inst₂ _ _ _] at this
    exact this
  have k := Connected.map_refl c.world.ok h.regular.2 hA h hu
  obtain ⟨r', hr'⟩ := k
  have e := hT.mv_congr hg hr' (m' (.refl h.regular.2 h)) (hT.mv_refl hg r₀)
  have e' := rT.path_ext (.refl h.regular.2 h) gT r hZ e
  rw [← e'] ; rw [← e'] at m'
  exact m' hq

end Code.Rigid

end ComputationalPaths.DependentPath
