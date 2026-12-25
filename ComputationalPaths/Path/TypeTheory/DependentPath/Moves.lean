/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Links

/-!
# Moving values and links

The value of the lift of a function at an argument comes from a value of the function by moves of
two kinds: along a path (`PathMove`) and from one side of a code to the other (`TurnMove`).  A link
to a value over the path, or over both sides, moves along (`PathLink`, `TurnLink`).  This file shows
that each move has exactly one result, that the result is right, and that the moves commute with
maps of stages.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

/-! ## Along a path -/

section PathMoves

variable {A : Ty S} {a b₀ p₀ b₁ p₁ u : Tm S} {h : c.world.Has a A}
  {hp₀ : c.world.Has p₀ (.id A a b₀)} {hp₁ : c.world.Has p₁ (.id A a b₁)} {E : Code (c.path h)}
  {y y' y'' : Value c} {l l' l'' : Value c.sq} {σ : Value (c.path h)}

theorem Code.pr_at_sq (E : Code (c.path h)) (hp : c.world.Has p₀ (.id A a b₀)) :
    (E.res (c.path h).pr).res (c.at h hp).sq = E.atEnd hp := by
  rw [Code.res_res, Stage.pr_at]

theorem pathMove_iff : PathMove h hp₀ hp₁ E.rel u y y' ↔
    ∃ Y κ, IsLift h hp₀ E (E.atEnd hp₀) u y Y κ ∧ Y.res (c.at h hp₁) = y' := by
  simp only [PathMove, IsLift, Code.rel_res]

theorem pathLink_iff : PathLink h hp₀ hp₁ E.rel u σ y l l' ↔
    ∃ Y κ, IsLift h hp₀ E (E.atEnd hp₀) u y Y κ ∧ ∃ Z : Value (c.path h).sq,
      (E.res (c.path h).pr).Rt _ (.id _) u Z ∧
      ((E.res (c.at h hp₀)).res c.pr₃).rel.Comp (u.subst (inst₂ b₀ p₀)) κ l
        (Z.res (c.at h hp₀).sq) ∧
      Z.res ((c.path h).side false) = Y ∧ Z.res ((c.path h).side true) = σ ∧
        Z.res (c.at h hp₁).sq = l' := by
  simp only [PathLink, IsLift, Code.Rt, Code.rel_res]

theorem PathMove.exists (hE : E.Nice) (hu : (c.path h).world.Has u E.ty)
    (hy : (E.res (c.at h hp₀)).Rt c (.id c) (u.subst (inst₂ b₀ p₀)) y) :
    ∃ y', PathMove h hp₀ hp₁ E.rel u y y' ∧
      (E.res (c.at h hp₁)).Rt c (.id c) (u.subst (inst₂ b₁ p₁)) y' := by
  obtain ⟨Y, κ, H⟩ := hE.lift h hp₀ hu hy
  exact ⟨_, pathMove_iff.2 ⟨Y, κ, H, rfl⟩, hE.good.res_right H.rt (c.at h hp₁)⟩

theorem PathMove.unique (hE : E.Nice) (H : PathMove h hp₀ hp₁ E.rel u y y')
    (H' : PathMove h hp₀ hp₁ E.rel u y y'') : y' = y'' := by
  obtain ⟨Y, κ, K, rfl⟩ := pathMove_iff.1 H
  obtain ⟨Y', κ', K', rfl⟩ := pathMove_iff.1 H'
  rw [(hE.lift_unique h hp₀ K K').1]

theorem PathMove.res (hE : E.Good) (H : PathMove h hp₀ hp₁ E.rel u y y') (ρ : Map c' c) :
    PathMove (h.sub ρ.map) (hp₀.sub' ρ.map) (hp₁.sub' ρ.map) (E.res (Stage.over h ρ)).rel
      (u.subst (lift (lift ρ.sub))) (y.res ρ) (y'.res ρ) := by
  obtain ⟨Y, κ, L, rfl⟩ := pathMove_iff.1 H
  have K := L.res hE (hE.res _) ρ
  rw [Code.atEnd_res] at K
  exact pathMove_iff.2 ⟨_, _, K, by rw [Value.res_res, Value.res_res, Stage.over_at]⟩

theorem PathLink.exists (hE : E.Nice) (hσ : E.Rt _ (.id _) u σ)
    (hl : (E.atEnd hp₀).Rt _ (.id _) (u.subst (inst₂ b₀ p₀)) l)
    (hy : l.res (c.side false) = y) (e : l.res (c.side true) = σ.res (c.at h hp₀)) :
    ∃ l', PathLink h hp₀ hp₁ E.rel u σ y l l' ∧
      (E.atEnd hp₁).Rt _ (.id _) (u.subst (inst₂ b₁ p₁)) l' := by
  have hy' : (E.res (c.at h hp₀)).Rt c (.id c) (u.subst (inst₂ b₀ p₀)) y :=
    ((hE.good.res _).res_var hl (ρ := c.side false) rfl).cast' hy.symm (E.atEnd_side hp₀ _).symm
  obtain ⟨Y, κ, H⟩ := hE.lift h hp₀ hσ.has_id hy'
  have s := H.end.trans hy.symm
  have t : E.atEnd hp₀ = (E.res (c.at h hp₀)).res c.pr := (Code.res_res _ _ _).symm
  obtain ⟨m, hc⟩ := ((hE.res (c.at h hp₀)).res c.pr₃).comp_exists
    (t := u.subst (inst₂ b₀ p₀)) (H.link.cast (by rw [t, Code.pr₃_fst]))
    (hl.cast (by rw [t, Code.pr₃_snd])) s
  have hr := (hc.right ((hE.good.res _).res _)).cast (T := E.atEnd hp₀) (by rw [t, Code.pr₃_out])
  obtain ⟨Z, hZ, z₀, z₁, z⟩ := (hE.res (c.path h).pr).full_link h hp₀ (W := Y) (W' := σ)
    (r := m) (H.rt.cast (Code.pr_side _ _)) (hσ.cast (Code.pr_side _ _))
    (hr.cast (Code.pr_at_sq E hp₀)) (hc.start.trans H.start) (hc.end.trans e)
  exact ⟨_, pathLink_iff.2 ⟨Y, κ, H, Z, hZ, z ▸ hc, z₀, z₁, rfl⟩,
    ((hE.good.res _).res_right hZ (c.at h hp₁).sq).cast (Code.pr_at_sq E hp₁).symm⟩

theorem PathLink.unique (hE : E.Nice) (H : PathLink h hp₀ hp₁ E.rel u σ y l l')
    (H' : PathLink h hp₀ hp₁ E.rel u σ y l l'') : l' = l'' := by
  obtain ⟨Y, κ, K, Z, hZ, z, z₀, z₁, rfl⟩ := pathLink_iff.1 H
  obtain ⟨Y', κ', K', Z', hZ', z', z₀', z₁', rfl⟩ := pathLink_iff.1 H'
  obtain ⟨rfl, rfl⟩ := hE.lift_unique h hp₀ K K'
  rw [(hE.res _).link_ext h hp₀ hZ hZ' (((hE.res _).res _).comp_unique z z') (by
    rintro (_ | _)
    · exact z₀.trans z₀'.symm
    · exact z₁.trans z₁'.symm)]

/-- The moved link goes from the moved value to the value over the path. -/
theorem PathLink.ends (H : PathLink h hp₀ hp₁ E.rel u σ y l l') :
    PathMove h hp₀ hp₁ E.rel u y (l'.res (c.side false)) ∧
      l'.res (c.side true) = σ.res (c.at h hp₁) := by
  obtain ⟨Y, κ, H, Z, -, z, z₀, z₁, rfl⟩ := H
  refine ⟨⟨Y, κ, H, ?_⟩, ?_⟩
  · rw [← z₀, Value.res_res, Value.res_res, Stage.side_comp]
  · rw [← z₁, Value.res_res, Value.res_res, Stage.side_comp]

theorem PathLink.res (hE : E.Good) (H : PathLink h hp₀ hp₁ E.rel u σ y l l') (ρ : Map c' c) :
    PathLink (h.sub ρ.map) (hp₀.sub' ρ.map) (hp₁.sub' ρ.map) (E.res (Stage.over h ρ)).rel
      (u.subst (lift (lift ρ.sub))) (σ.res (Stage.over h ρ)) (y.res ρ) (l.res ρ.sq)
      (l'.res ρ.sq) := by
  obtain ⟨Y, κ, L, Z, hZ, z, rfl, rfl, rfl⟩ := pathLink_iff.1 H
  have K := L.res hE (hE.res _) ρ
  rw [Code.atEnd_res] at K
  have o : ∀ {b p : Tm S} (hq : c.world.Has p (.id A a b)),
      (Z.res (Stage.over h ρ).sq).res (c'.at (h.sub ρ.map) (hq.sub' ρ.map)).sq =
        (Z.res (c.at h hq).sq).res ρ.sq := fun hq => by
    rw [Value.res_res, Value.res_res, ← Stage.sq_comp, ← Stage.sq_comp, Stage.over_at]
  refine pathLink_iff.2 ⟨_, _, K, Z.res (Stage.over h ρ).sq, ?_, ?_, ?_, ?_, o hp₁⟩
  · have := (hE.res (c.path h).pr).res_right hZ (Stage.over h ρ).sq
    rw [show (Stage.over h ρ).sq.sub = (Stage.over h ρ).sub from rfl, Stage.over_sub] at this
    refine this.cast ?_
    rw [Code.res_res, Code.res_res, Stage.pr_comp]
  · rw [o hp₀]
    have := z.res ((hE.res _).res _).stable ρ
    rw [← Code.rel_res, Tm.subst_inst₂] at this
    rw [Code.res_res _ (Stage.over h ρ), Stage.over_at h hp₀, ← Code.res_res _ (c.at h hp₀),
      Code.res_res _ ρ, Stage.pr₃_res, ← Code.res_res]
    exact this
  · rw [Value.res_res, Value.res_res, Stage.side_comp]
  · rw [Value.res_res, Value.res_res, Stage.side_comp]

theorem PathMove.cast {E E' : Code (c.path h)} {u' : Tm S} (H : PathMove h hp₀ hp₁ E.rel u y y')
    (e : E = E') (e' : u = u') : PathMove h hp₀ hp₁ E'.rel u' y y' := by subst e e'; exact H

theorem PathLink.cast {E E' : Code (c.path h)} {u' : Tm S} {σ' : Value (c.path h)}
    (H : PathLink h hp₀ hp₁ E.rel u σ y l l') (e : E = E') (e' : u = u') (e'' : σ = σ')
    (ey : y = y') : PathLink h hp₀ hp₁ E'.rel u' σ' y' l l' := by subst e e' e'' ey; exact H

end PathMoves

/-! ## From one side to the other -/

section TurnMoves

variable {E : Code c.sq} {u : Tm S} {y y' y'' : Value c} {l l' l'' : Value c.sq} {σ : Value c.sq}

theorem turnLink_iff : TurnLink E.rel u σ y l l' ↔
    ∃ Y, E.Rt _ (.id _) u Y ∧ Y.res (c.side false) = y ∧ Y.Flat ∧ ∃ Z : Value c.sq.sq,
      (E.res c.sq.pr).Rt _ (.id _) u Z ∧ Z.res (c.first false) = l ∧
      Z.res (c.sq.side false) = Y ∧ Z.res (c.sq.side true) = σ ∧ Z.res (c.first true) = l' := by
  simp only [TurnLink, Code.Rt, Code.rel_res]

theorem TurnMove.exists (hE : E.Nice) (hy : (E.res (c.side false)).Rt c (.id c) u y) :
    ∃ y', TurnMove E.rel u y y' ∧ (E.res (c.side true)).Rt c (.id c) u y' := by
  obtain ⟨Y, H, e, s⟩ := hE.ext false hy
  exact ⟨_, ⟨Y, H, e, s, rfl⟩, hE.good.res_var H rfl⟩

theorem TurnMove.unique (hE : E.Nice) (H : TurnMove E.rel u y y') (H' : TurnMove E.rel u y y'') :
    y' = y'' := by
  obtain ⟨Y, H, e, s, rfl⟩ := H
  obtain ⟨Y', H', e', s', rfl⟩ := H'
  rw [hE.ext_unique false H H' s s' (e.trans e'.symm)]

theorem TurnMove.res (hE : E.Good) (H : TurnMove E.rel u y y') (ρ : Map c' c) :
    TurnMove (E.res ρ.sq).rel (u.subst ρ.sub) (y.res ρ) (y'.res ρ) := by
  obtain ⟨Y, H, e, s, rfl⟩ := H
  refine ⟨_, hE.res_right H ρ.sq, ?_, s.res_sq ρ, ?_⟩
  · rw [Value.res_res, Stage.side_comp, ← Value.res_res, e]
  · rw [Value.res_res, Value.res_res, Stage.side_comp]

theorem Code.pr_first (E : Code c.sq) (e : Bool) :
    (E.res c.sq.pr).res (c.first e) = (E.res (c.side e)).res c.pr := by
  rw [Code.res_res, Code.res_res]; exact congrArg E.res (Stage.pr_comp (c.side e))

theorem TurnLink.exists (hE : E.Nice) (hσ : E.Rt _ (.id _) u σ)
    (hl : ((E.res (c.side false)).res c.pr).Rt _ (.id _) u l)
    (hy : l.res (c.side false) = y) (e : l.res (c.side true) = σ.res (c.side false)) :
    ∃ l', TurnLink E.rel u σ y l l' ∧ ((E.res (c.side true)).res c.pr).Rt _ (.id _) u l' := by
  have hy' : (E.res (c.side false)).Rt c (.id c) u y :=
    (((hE.good.res _).res _).res_var hl (ρ := c.side false) rfl).cast' hy.symm
      (Code.pr_side _ _).symm
  obtain ⟨Y, H, e', s⟩ := hE.ext false hy'
  obtain ⟨Z, hZ, z, z₀, z₁⟩ := (hE.res c.sq.pr).box false (z := l) (v := Y) (w := σ)
    (hl.cast (Code.pr_first E false)) (H.cast (Code.pr_side _ _)) (hσ.cast (Code.pr_side _ _))
    (hy.trans e'.symm) e
  exact ⟨_, turnLink_iff.2 ⟨Y, H, e', s, Z, hZ, z, z₀, z₁, rfl⟩,
    ((hE.good.res _).res_var hZ (ρ := c.first true) rfl).cast (Code.pr_first E true).symm⟩

theorem TurnLink.unique (hE : E.Nice) (H : TurnLink E.rel u σ y l l')
    (H' : TurnLink E.rel u σ y l l'') : l' = l'' := by
  obtain ⟨Y, K, e, s, Z, hZ, z, z₀, z₁, rfl⟩ := turnLink_iff.1 H
  obtain ⟨Y', K', e', s', Z', hZ', z', z₀', z₁', rfl⟩ := turnLink_iff.1 H'
  obtain rfl := hE.ext_unique false K K' s s' (e.trans e'.symm)
  rw [(hE.res _).box_ext false hZ hZ' (z.trans z'.symm) (z₀.trans z₀'.symm) (z₁.trans z₁'.symm)]

theorem TurnLink.ends (H : TurnLink E.rel u σ y l l') :
    TurnMove E.rel u y (l'.res (c.side false)) ∧ l'.res (c.side true) = σ.res (c.side true) := by
  obtain ⟨Y, H, e, s, Z, -, z, rfl, rfl, rfl⟩ := H
  refine ⟨⟨_, H, e, s, ?_⟩, ?_⟩
  · rw [Value.res_res, Value.res_res]; exact congrArg Z.res
      (Stage.side_comp (c.side true) false).symm
  · rw [Value.res_res, Value.res_res]; exact congrArg Z.res (Stage.side_comp (c.side true) true)

theorem TurnLink.res (hE : E.Good) (H : TurnLink E.rel u σ y l l') (ρ : Map c' c) :
    TurnLink (E.res ρ.sq).rel (u.subst ρ.sub) (σ.res ρ.sq) (y.res ρ) (l.res ρ.sq)
      (l'.res ρ.sq) := by
  obtain ⟨Y, K, e, s, Z, hZ, rfl, rfl, rfl, rfl⟩ := turnLink_iff.1 H
  have f : ∀ e, ρ.sq.sq.comp (c'.first e) = (c.first e).comp ρ.sq := fun e =>
    (Stage.sq_comp ρ.sq (c'.side e)).symm.trans ((congrArg Stage.Map.sq (Stage.side_comp ρ e)).trans
      (Stage.sq_comp (c.side e) ρ))
  refine turnLink_iff.2 ⟨_, hE.res_right K ρ.sq, ?_, s.res_sq ρ, Z.res ρ.sq.sq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Value.res_res, Stage.side_comp, ← Value.res_res, e]
  · have := (hE.res c.sq.pr).res_right hZ ρ.sq.sq
    refine this.cast ?_
    rw [Code.res_res, Code.res_res, Stage.pr_comp]
  · rw [Value.res_res, Value.res_res, f]
  · rw [Value.res_res, Value.res_res, Stage.side_comp]
  · rw [Value.res_res, Value.res_res, Stage.side_comp]
  · rw [Value.res_res, Value.res_res, f]

theorem TurnMove.cast {E E' : Code c.sq} {u' : Tm S} (H : TurnMove E.rel u y y') (e : E = E')
    (e' : u = u') : TurnMove E'.rel u' y y' := by subst e e'; exact H

theorem TurnLink.cast {E E' : Code c.sq} {u' : Tm S} {σ' : Value c.sq}
    (H : TurnLink E.rel u σ y l l') (e : E = E') (e' : u = u') (e'' : σ = σ') (ey : y = y') :
    TurnLink E'.rel u' σ' y' l l' := by subst e e' e'' ey; exact H

end TurnMoves

end ComputationalPaths.DependentPath
