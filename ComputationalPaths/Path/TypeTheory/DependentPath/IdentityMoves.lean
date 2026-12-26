/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.IdentityFamily
import ComputationalPaths.Path.TypeTheory.DependentPath.SourceValue

/-!
# Values of paths, moved along connected paths

Two paths `q` and `q'` between the same terms that are connected move a value to two linked values
(`Code.Good.move_link`).  At an identity type linked values are equal, so there the moved value
depends on `q` only up to paths (`Code.Good.move_congr`), and the same holds for moving back
(`IsBack.congr`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

variable {T : Code c} {A : Ty S} {a b p q q' u : Tm S} {x x' y : Value c} {l : Value c.sq}

/-- The values of a constant term at the two ends of a path are linked. -/
theorem Code.Good.link_over (hT : T.Good) (h : c.world.Has a A) (hp : c.world.Has p (.id A a b))
    {Y : Value (c.path h)} (hY : (T.res (c.back h)).Rt _ (.id _) u.wk.wk Y) :
    ∃ r, (T.res c.pr).Rt _ (.id _) u r ∧ r.res (c.side false) = Y.res (c.base h) ∧
      r.res (c.side true) = Y.res (c.at h hp) := by
  let E := (T.res (c.back h)).res (c.path h).pr
  have hE : E.Nice := ((hT.res _).res _).nice
  have hy : T.Rt c (.id c) u (Y.res (c.at h hp)) := by
    have := (hT.res (c.back h)).res_right hY (c.at h hp)
    rw [Code.back_at] at this
    exact (congrArg (fun t => T.Rt c (.id c) t _) (Exp.wk_wk_inst₂ u _ _)).mp this
  have hW' : (T.res (c.back h)).Rt _ (.id _) u.wk.wk ((Y.res (c.at h hp)).res (c.back h)) := by
    have := hT.res_right hy (c.back h)
    rwa [show (c.back h).sub = (World.Hom.back h).sub from rfl, World.Hom.subst_back] at this
  have hr : (T.res c.pr).Rt _ (.id _) u ((Y.res (c.at h hp)).res c.pr) := hT.res_var hy rfl
  obtain ⟨Z, hZ, z₀, z₁, z⟩ := hE.full_link h hp (u := u.wk.wk) (W := Y)
    (W' := (Y.res (c.at h hp)).res (c.back h)) (r := (Y.res (c.at h hp)).res c.pr)
    (hY.cast (Code.pr_side _ _)) (hW'.cast (Code.pr_side _ _))
    (by rw [Exp.wk_wk_inst₂]; exact hr.cast (Code.back_pr_at _ _ _))
    (Value.pr_side _ _) ((Value.pr_side _ _).trans (by
      rw [Value.res_res, Stage.back_at, Value.res_id]))
  refine ⟨Z.res (c.base h).sq, ?_, ?_, ?_⟩
  · have := hE.good.res_right hZ (c.base h).sq
    rw [show E.res (c.base h).sq = T.res c.pr from
      Code.back_pr_at T h (.refl h.regular.2 h)] at this
    exact (congrArg (fun t => (T.res c.pr).Rt _ (.id _) t _) (Exp.wk_wk_inst₂ u _ _)).mp this
  · rw [← z₀, Value.res_res, Value.res_res, Stage.side_comp]
  · have : (Z.res (c.base h).sq).res (c.side true) =
        (Z.res ((c.path h).side true)).res (c.base h) := by
      rw [Value.res_res, Value.res_res, Stage.side_comp]
    rw [this, z₁, Value.res_res, show (c.back h).comp (c.base h) = .id c from Stage.back_at _ _,
      Value.res_id]

/-- **Connected paths move a value to linked values.** -/
theorem Code.Good.move_link (hT : T.Good)
    (e : Connected X.rel c.world.ctx (.id T.ty a b) q q') (hx : T.Rt c (.id c) a x) :
    ∃ r, (T.res c.pr).Rt _ (.id _) b r ∧ r.res (c.side false) = T.move a b q x ∧
      r.res (c.side true) = T.move a b q' x := by
  obtain ⟨p, hp⟩ := e
  have hp : c.world.Has p _ := hp
  have hq : c.world.Has q _ := hp.regular.2.id_inv.2.1
  have hv := World.Hom.end_ok hq
  have hv' : (c.path hq).world.Has (.var 1) (.id (T.res (c.back hq)).ty a.wk.wk b.wk.wk) := by
    rw [Code.ty_res, show (c.back hq).sub = (World.Hom.back hq).sub from rfl,
      World.Hom.subst_back]
    exact hv
  have hx' : (T.res (c.back hq)).Rt _ (.id _) a.wk.wk (x.res (c.back hq)) := by
    have := hT.res_right hx (c.back hq)
    rwa [show (c.back hq).sub = (World.Hom.back hq).sub from rfl, World.Hom.subst_back] at this
  have hG := hT.res (c.back hq)
  have at_ : ∀ {q'' p'' : Tm S} (h : c.world.Has p'' (.id (.id T.ty a b) q q'')),
      ((T.res (c.back hq)).move a.wk.wk b.wk.wk (.var 1) (x.res (c.back hq))).res (c.at hq h) =
        T.move a b q'' x := fun {q'' p''} h => by
    rw [← hG.move_res hv' hx' (c.at hq h), Code.back_at, Value.res_res, Stage.back_at,
      Value.res_id]
    change T.move (a.wk.wk.subst (inst₂ _ _)) (b.wk.wk.subst (inst₂ _ _)) _ x = _
    rw [Exp.wk_wk_inst₂, Exp.wk_wk_inst₂]; rfl
  obtain ⟨r, h, r₀, r₁⟩ := hT.link_over hq hp (hG.move_right hv' hx')
  exact ⟨r, h, r₀.trans (at_ _), r₁.trans (at_ hp)⟩

/-- Moving values along a path is injective, up to links. -/
theorem Code.Good.move_link_inj (hT : T.Good) (hq : c.world.Has q (.id T.ty a b))
    (hx : T.Rt c (.id c) a x) (hx' : T.Rt c (.id c) a x') (e : T.move a b q x = T.move a b q x') :
    ∃ r, (T.res c.pr).Rt _ (.id _) a r ∧ r.res (c.side false) = x ∧ r.res (c.side true) = x' := by
  have hq' : c.sq.world.Has q (.id (T.res c.pr).ty a b) := by
    rw [Code.ty_res, Stage.sub_pr, Exp.subst_var]; exact hq
  obtain ⟨r, hr, s, -⟩ := (hT.res c.pr).move_full hq' (x := fun i => bif i then x' else x)
    (r := (T.move a b q x).res c.pr)
    (by rintro (_ | _)
        · exact hx.cast (Code.pr_side _ _)
        · exact hx'.cast (Code.pr_side _ _))
    (hT.res_var (hT.move_right hq hx) rfl)
    (by rintro (_ | _)
        · rw [Value.pr_side, Code.pr_side]; rfl
        · rw [Value.pr_side, Code.pr_side]; exact e)
  exact ⟨r, hr, s false, s true⟩

section Identity

variable {T : Code c} {s t β β' : Tm S} {v w : Value c} (hT : (Code.id T s t v w).Good)
include hT

/-- **At an identity type a moved value depends on the path only up to paths.** -/
theorem Code.Good.move_congr (e : Connected X.rel c.world.ctx (.id (Code.id T s t v w).ty a b) q q')
    (hx : (Code.id T s t v w).Rt c (.id c) a x) :
    (Code.id T s t v w).move a b q x = (Code.id T s t v w).move a b q' x := by
  obtain ⟨r, hr, r₀, r₁⟩ := Code.Good.move_link hT e hx
  rw [← r₀, ← r₁]; exact hr.id_const hT

theorem Code.Good.move_inj (hq : c.world.Has q (.id (Code.id T s t v w).ty a b))
    (hx : (Code.id T s t v w).Rt c (.id c) a x) (hx' : (Code.id T s t v w).Rt c (.id c) a x')
    (e : (Code.id T s t v w).move a b q x = (Code.id T s t v w).move a b q x') : x = x' := by
  obtain ⟨r, hr, r₀, r₁⟩ := Code.Good.move_link_inj hT hq hx hx' e
  rw [← r₀, ← r₁]; exact hr.id_const hT

/-- At an identity type, moving back is the inverse of moving. -/
theorem IsBack.move_eq (hq : c.world.Has q (.id (Code.id T s t v w).ty a b))
    (hy : (Code.id T s t v w).Rt c (.id c) b y) (H : IsBack (Code.id T s t v w) a b q y x l) :
    (Code.id T s t v w).move a b q x = y := by
  obtain ⟨-, hl, l₀, l₁⟩ := H.spec (Code.Good.nice hT) hq hy
  rw [← l₀, ← l₁]; exact hl.id_const hT

/-- A value that moves to `y` is `y` moved back. -/
theorem IsBack.of_move (hq : c.world.Has q (.id (Code.id T s t v w).ty a b))
    (hx : (Code.id T s t v w).Rt c (.id c) a x) (e : (Code.id T s t v w).move a b q x = y) :
    ∃ l, IsBack (Code.id T s t v w) a b q y x l := by
  have hy : (Code.id T s t v w).Rt c (.id c) b y := e ▸ Code.Good.move_right hT hq hx
  obtain ⟨x', l, H, hx', -⟩ := IsBack.exists (Code.Good.nice hT) hq hy
  obtain rfl := Code.Good.move_inj hT hq hx hx' (e.trans (H.move_eq hT hq hy).symm)
  exact ⟨l, H⟩

/-- **Moving back depends on the path only up to paths**, at an identity type. -/
theorem IsBack.congr (e : Connected X.rel c.world.ctx (.id (Code.id T s t v w).ty a b) q q')
    (hy : (Code.id T s t v w).Rt c (.id c) b y) (H : IsBack (Code.id T s t v w) a b q y x l) :
    ∃ l', IsBack (Code.id T s t v w) a b q' y x l' := by
  have hx := (H.spec (Code.Good.nice hT) (Connected.has (Δ := c.world) e).1 hy).1
  exact IsBack.of_move hT (Connected.has (Δ := c.world) e).2 hx
    ((Code.Good.move_congr hT e hx).symm.trans (H.move_eq hT (Connected.has (Δ := c.world) e).1 hy))

end Identity

end ComputationalPaths.DependentPath
