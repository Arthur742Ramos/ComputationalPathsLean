/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.CodeCovers

/-!
# Links between values

A *link* from `x` to `y` is a value over two copies of the corners with these two sides.

* `Stage.bits i j`: choose one of the two copies for the start and one for the end.
* `Value.flip`, `Value.comp`: links can be reversed and composed.
* `Code.move`: the value `x` of `a`, moved along a path `q` from `a` to `b`.
* `IsBack T a b q y x l`: a value `x` of `a`, made from the value `y` of `b`, with a link `l` from
  the moved `x` to `y`.
* `Code.Good.full_link`: a link between the ends of two values over a path comes from a link over
  the path.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

namespace Value

/-- The link in the other direction. -/
noncomputable def flip (z : Value c.sq) : Value c.sq := z.res (c.bits true false)

theorem flip_side (z : Value c.sq) (e : Bool) : z.flip.res (c.side e) = z.res (c.side !e) := by
  rw [flip, res_res, Stage.bits_side]; cases e <;> rfl

theorem flip_res (z : Value c.sq) (ρ : Map c' c) : (z.res ρ.sq).flip = z.flip.res ρ.sq := by
  rw [flip, flip, res_res, res_res, Stage.bits_res]

end Value

/-! ## Composites of links -/

open Classical in
/-- The composite of two links between values of `t`, for a code over three copies of corners. -/
noncomputable def Code.comp (E : Code c.tri) (t : Tm S) (x y : Value c.sq) : Value c.sq :=
  if H : ∃ z, E.rel.Comp t x y z then H.choose else x

namespace Code

theorem pr₃_fst (T : Code c) : (T.res c.pr₃).res c.fst₃ = T.res c.pr := res_res _ _ _

theorem pr₃_snd (T : Code c) : (T.res c.pr₃).res c.snd₃ = T.res c.pr := res_res _ _ _

theorem pr₃_out (T : Code c) : (T.res c.pr₃).res c.out₃ = T.res c.pr := res_res _ _ _

theorem bits₃_fst (T : Code c.sq) (i j k : Bool) :
    (T.res (c.bits₃ i j k)).res c.fst₃ = T.res (c.bits i j) := by rw [res_res, Stage.bits_fst]

theorem bits₃_snd (T : Code c.sq) (i j k : Bool) :
    (T.res (c.bits₃ i j k)).res c.snd₃ = T.res (c.bits j k) := by rw [res_res, Stage.bits_snd]

theorem bits₃_out (T : Code c.sq) (i j k : Bool) :
    (T.res (c.bits₃ i j k)).res c.out₃ = T.res (c.bits i k) := by rw [res_res, Stage.bits_out]

end Code

namespace Code.Nice

section Comp

variable {E : Code c.tri} (hE : E.Nice) {t : Tm S} {x y z z' : Value c.sq}
include hE

theorem comp_exists (hx : (E.res c.fst₃).Rt _ (.id _) t x) (hy : (E.res c.snd₃).Rt _ (.id _) t y)
    (h : x.res (c.side true) = y.res (c.side false)) : ∃ z, E.rel.Comp t x y z := by
  obtain ⟨G, hG, g, g'⟩ := hE.glue (cover_three (K := c.corners) false) (x := x) (y := y) hx hy h
  exact ⟨_, G, hG, g, g', rfl⟩

theorem comp_unique (H : E.rel.Comp t x y z) (H' : E.rel.Comp t x y z') : z = z' := by
  obtain ⟨G, hG, g, g', rfl⟩ := H
  obtain ⟨G', hG', h, h', rfl⟩ := H'
  rw [hE.cover_ext (cover_three (K := c.corners) false) hG hG' (g.trans h.symm) (g'.trans h'.symm)]

omit hE in
/-- The composite of right links is right. -/
theorem _root_.ComputationalPaths.DependentPath.Rel.Comp.right (hE : E.Good)
    (H : E.rel.Comp t x y z) : (E.res c.out₃).Rt _ (.id _) t z := by
  obtain ⟨G, hG, -, -, rfl⟩ := H; exact hE.res_var hG rfl

theorem comp_eq (H : E.rel.Comp t x y z) : E.comp t x y = z := by
  have h : ∃ z, E.rel.Comp t x y z := ⟨z, H⟩
  rw [comp, dif_pos h]; exact hE.comp_unique h.choose_spec H

variable (hx : (E.res c.fst₃).Rt _ (.id _) t x) (hy : (E.res c.snd₃).Rt _ (.id _) t y)
  (h : x.res (c.side true) = y.res (c.side false))
include hx hy h

theorem comp_spec : E.rel.Comp t x y (E.comp t x y) := by
  obtain ⟨z, H⟩ := hE.comp_exists hx hy h; rw [hE.comp_eq H]; exact H

theorem comp_start : (E.comp t x y).res (c.side false) = x.res (c.side false) :=
  (hE.comp_spec hx hy h).start

theorem comp_end : (E.comp t x y).res (c.side true) = y.res (c.side true) :=
  (hE.comp_spec hx hy h).end

theorem comp_res (ρ : Map c' c) : (E.res ρ.tri).comp (t.subst ρ.sub) (x.res ρ.sq) (y.res ρ.sq) =
    (E.comp t x y).res ρ.sq := by
  refine (hE.res _).comp_eq ?_
  rw [rel_res]; exact (hE.comp_spec hx hy h).res hE.good.stable ρ

theorem comp_right : (E.res c.out₃).Rt _ (.id _) t (E.comp t x y) :=
  (hE.comp_spec hx hy h).right hE.good

end Comp

/-- The reversed link is right. -/
theorem _root_.ComputationalPaths.DependentPath.Code.Good.flip_right {E : Code c.sq} (hE : E.Good)
    {t : Tm S} {i j : Bool} {z : Value c.sq} (h : (E.res (c.bits i j)).Rt _ (.id _) t z) :
    (E.res (c.bits j i)).Rt _ (.id _) t z.flip := by
  refine ((hE.res _).res_var h (ρ := c.bits true false) rfl).cast ?_
  rw [Code.res_res, Stage.bits_comp]; rfl

end Code.Nice

/-! ## Moved values -/

open Classical in
/-- The value `x` of `a`, moved along the path `q` from `a` to `b`. -/
noncomputable def Code.move (T : Code c) (a b q : Tm S) (x : Value c) : Value c :=
  if H : ∃ y, T.Mv a b q x y then H.choose else x

section Move

variable {T : Code c} {a b q : Tm S} {x y : Value c}

theorem Code.Mv.eq (hT : T.Nice) (H : T.Mv a b q x y) : T.move a b q x = y := by
  have h : ∃ y, T.Mv a b q x y := ⟨y, H⟩
  rw [Code.move, dif_pos h]; exact hT.mv_unique h.choose_spec H

namespace Code.Nice

variable (hT : T.Nice) (hq : c.world.Has q (.id T.ty a b)) (hx : T.Rt c (.id c) a x)
include hT hq hx

theorem move_spec : T.Mv a b q x (T.move a b q x) := by
  obtain ⟨y, H, -⟩ := hT.mv_exists hq hx; rw [H.eq hT]; exact H

/-- The moved value is right. -/
theorem move_right : T.Rt c (.id c) b (T.move a b q x) := by
  obtain ⟨y, H, h⟩ := hT.mv_exists hq hx; rw [H.eq hT]; exact h

/-- Moving commutes with restriction. -/
theorem move_res (ρ : Map c' c) : (T.res ρ).move (a.subst ρ.sub) (b.subst ρ.sub) (q.subst ρ.sub)
    (x.res ρ) = (T.move a b q x).res ρ :=
  ((hT.move_spec hq hx).res hT.good ρ).eq (hT.res ρ)

theorem move_res_var {ρ : Map c' c} (e : ρ.sub = .var) :
    (T.res ρ).move a b q (x.res ρ) = (T.move a b q x).res ρ := by
  have := hT.move_res hq hx ρ
  rwa [e, Exp.subst_var, Exp.subst_var, Exp.subst_var] at this

end Code.Nice

end Move

/-- The ends of a moved link are the moved ends. -/
theorem Code.Nice.move_side {T : Code c} (hT : T.Nice) {a b q : Tm S} {z : Value c.sq}
    (hq : c.world.Has q (.id T.ty a b)) (hz : (T.res c.pr).Rt _ (.id _) a z) (e : Bool) :
    ((T.res c.pr).move a b q z).res (c.side e) = T.move a b q (z.res (c.side e)) := by
  have hq' : c.sq.world.Has q (.id (T.res c.pr).ty a b) := by
    rw [Code.ty_res, Stage.sub_pr, Exp.subst_var]; exact hq
  have := (hT.res c.pr).move_res_var hq' hz (ρ := c.side e) rfl
  rw [Code.pr_side] at this; exact this.symm

/-! ## Moving back -/

theorem Code.back_pr_at (T : Code c) {A : Ty S} {a b p : Tm S} (h : c.world.Has a A)
    (hp : c.world.Has p (.id A a b)) :
    ((T.res (c.back h)).res (c.path h).pr).res (c.at h hp).sq = T.res c.pr := by
  rw [res_res, Stage.pr_at, ← res_res, Code.back_at]

/-- `IsBack` for a code of the type `A`. -/
def IsBackIn (T : Code c) (A : Ty S) (a b q : Tm S) (y x : Value c) (l : Value c.sq) : Prop :=
  ∃ (h : c.world.Has a A) (hq : c.world.Has q (.id A a b)) (Y Y' : Value (c.path h))
    (κ κ' : Value c.sq) (Z : Value (c.path h).sq),
    IsLift h hq (T.res (c.back h)) (T.res c.pr) (.var 1) y Y κ ∧
    IsLift h (.refl h.regular.2 h) (T.res (c.back h)) (T.res c.pr) (.var 1) x Y' κ' ∧
    Y.res (c.base h) = x ∧ Z.res (c.base h).sq = κ' ∧ Z.res ((c.path h).side false) = Y' ∧
    Z.res ((c.path h).side true) = Y ∧
    ((T.res (c.back h)).res (c.path h).pr).Rt _ (.id _) (.var 1) Z ∧
    (T.res c.pr₃).rel.Comp b (Z.res (c.at h hq).sq) κ l

/-- The value `y` of `b` gives the value `x` of `a`: lift `y` along the path `q` and take the start
of the lift.  The link `l` goes from the moved `x` to `y`. -/
def IsBack (T : Code c) (a b q : Tm S) (y x : Value c) (l : Value c.sq) : Prop :=
  IsBackIn T T.ty a b q y x l

namespace IsBack

variable {T : Code c} {a b q : Tm S} {y x x' : Value c} {l l' : Value c.sq}

theorem «exists» (hT : T.Nice) (hq : c.world.Has q (.id T.ty a b)) (hy : T.Rt c (.id c) b y) :
    ∃ x l, IsBack T a b q y x l ∧ T.Rt c (.id c) a x ∧ (T.res c.pr).Rt _ (.id _) b l ∧
      l.res (c.side false) = T.move a b q x ∧ l.res (c.side true) = y := by
  have h : c.world.Has a T.ty := hq.regular.2.id_inv.2.1
  have hu : (c.world.path h).Has (.var 1) (T.res (c.back h)).ty := by
    rw [Code.ty_res]
    have := World.Hom.end_ok h
    rwa [← World.Hom.subst_back _ h] at this
  obtain ⟨Y, κ, H⟩ := (hT.res (c.back h)).lift h hq (u := .var 1) (x := y) hu
    (hy.cast (Code.back_at _ _ _))
  have hx : T.Rt c (.id c) a (Y.res (c.base h)) :=
    ((hT.res (c.back h)).good.res_right H.right (c.base h)).cast (Code.back_at _ _ _).symm
  obtain ⟨Y', κ', H'⟩ := (hT.res (c.back h)).lift h (.refl h.regular.2 h) (u := .var 1)
    (x := Y.res (c.base h)) hu (hx.cast (Code.back_at _ _ _))
  rw [Code.atEnd_back] at H H'
  have hE : ((T.res (c.back h)).res (c.path h).pr).Nice := (hT.res _).res _
  obtain ⟨Z, hZ, z₀, z₁, z⟩ := hE.full_link h (.refl h.regular.2 h) (W := Y') (W' := Y) (r := κ')
    (H'.rt.cast (Code.pr_side _ _)) (H.rt.cast (Code.pr_side _ _))
    (H'.link.cast (Code.back_pr_at _ _ _)) H'.start H'.end
  have m : T.move a b q (Y.res (c.base h)) = Y'.res (c.at h hq) :=
    Code.Mv.eq hT (Code.mv_iff.2 ⟨h, hq, Y', κ', H', rfl⟩)
  have s₀ : (Z.res (c.at h hq).sq).res (c.side false) = Y'.res (c.at h hq) := by
    rw [← z₀, Value.res_res, Value.res_res, Stage.side_comp]
  have s₁ : (Z.res (c.at h hq).sq).res (c.side true) = κ.res (c.side false) := by
    rw [H.start, ← z₁, Value.res_res, Value.res_res, Stage.side_comp]
  have hz : (T.res c.pr).Rt _ (.id _) b (Z.res (c.at h hq).sq) := by
    have := hE.good.res_right hZ (c.at h hq).sq
    exact this.cast (Code.back_pr_at _ _ _).symm
  have hl := (hT.res c.pr₃).comp_spec (hz.cast (Code.pr₃_fst T)) (H.link.cast (Code.pr₃_snd T)) s₁
  refine ⟨_, _, ⟨h, hq, Y, Y', κ, κ', Z, H, H', rfl, z, z₀, z₁, hZ, hl⟩, hx, ?_, ?_, ?_⟩
  · exact (hl.right (hT.good.res _)).cast (Code.pr₃_out T).symm
  · rw [hl.start, s₀, m]
  · rw [hl.end, H.end]

theorem unique (hT : T.Nice) (H : IsBack T a b q y x l) (H' : IsBack T a b q y x' l') :
    x = x' ∧ l = l' := by
  obtain ⟨h, hq, Y, V, κ, μ, Z, H₁, H₂, rfl, z, z₀, z₁, hZ, hl⟩ := H
  obtain ⟨_, _, Y', V', κ', μ', Z', H₁', H₂', rfl, z', z₀', z₁', hZ', hl'⟩ := H'
  rw [← Code.atEnd_back T h hq] at H₁ H₁'
  rw [← Code.atEnd_back T h (.refl h.regular.2 h)] at H₂ H₂'
  obtain ⟨rfl, rfl⟩ := (hT.res _).lift_unique h hq H₁ H₁'
  obtain ⟨rfl, rfl⟩ := (hT.res _).lift_unique h _ H₂ H₂'
  obtain rfl : Z = Z' := ((hT.res _).res _).link_ext h (.refl h.regular.2 h) hZ hZ'
    (z.trans z'.symm) (by
      rintro (_ | _)
      · exact z₀.trans z₀'.symm
      · exact z₁.trans z₁'.symm)
  exact ⟨rfl, (hT.res _).comp_unique hl hl'⟩

theorem spec (hT : T.Nice) (hq : c.world.Has q (.id T.ty a b)) (hy : T.Rt c (.id c) b y)
    (H : IsBack T a b q y x l) : T.Rt c (.id c) a x ∧ (T.res c.pr).Rt _ (.id _) b l ∧
      l.res (c.side false) = T.move a b q x ∧ l.res (c.side true) = y := by
  obtain ⟨x', l', H', h⟩ := IsBack.exists hT hq hy
  obtain ⟨rfl, rfl⟩ := H.unique hT H'
  exact h

theorem res (hT : T.Nice) (H : IsBack T a b q y x l) (ρ : Map c' c) :
    IsBack (T.res ρ) (a.subst ρ.sub) (b.subst ρ.sub) (q.subst ρ.sub) (y.res ρ) (x.res ρ)
      (l.res ρ.sq) := by
  rw [IsBack, Code.ty_res]
  obtain ⟨h, hq, Y, Y', κ, κ', Z, H₁, H₂, rfl, z, z₀, z₁, hZ, hl⟩ := H
  have e₁ : (T.res (c.back h)).res (Stage.over h ρ) = (T.res ρ).res (c'.back (h.sub ρ.map)) := by
    rw [Code.res_res, Stage.back_over, Code.res_res]
  have e₂ : (T.res c.pr).res ρ.sq = (T.res ρ).res c'.pr := by
    rw [Code.res_res, Stage.pr_comp, Code.res_res]
  have K₁ := H₁.res (hT.good.res _) (hT.good.res _) ρ
  have K₂ := H₂.res (hT.good.res _) (hT.good.res _) ρ
  rw [e₁, e₂] at K₁ K₂
  have o : ∀ {b q : Tm S} (hq : c.world.Has q (.id T.ty a b)),
      (Z.res (Stage.over h ρ).sq).res (c'.at (h.sub ρ.map) (hq.sub' ρ.map)).sq =
        (Z.res (c.at h hq).sq).res ρ.sq := fun hq => by
    rw [Value.res_res, Value.res_res, ← Stage.sq_comp, ← Stage.sq_comp, Stage.over_at]
  refine ⟨h.sub ρ.map, hq.sub' ρ.map, _, _, _, _, Z.res (Stage.over h ρ).sq, K₁, K₂, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [Value.res_res, Value.res_res, Stage.over_base]
  · exact (o (.refl h.regular.2 h)).trans (congrArg (Value.res · ρ.sq) z)
  · rw [← z₀, Value.res_res, Value.res_res, Stage.side_comp]
  · rw [← z₁, Value.res_res, Value.res_res, Stage.side_comp]
  · have := ((hT.res (c.back h)).res (c.path h).pr).good.res_right hZ (Stage.over h ρ).sq
    rw [show (Stage.over h ρ).sq.sub = (Stage.over h ρ).sub from rfl, Stage.over_sub] at this
    refine this.cast ?_
    rw [← e₁, Code.res_res, Code.res_res (T.res _) (c.path h).pr, Stage.pr_comp]
  · rw [o hq]
    have := hl.res (hT.good.res _).stable ρ
    rwa [← Code.rel_res, Code.res_res, ← Stage.pr₃_res, ← Code.res_res] at this

end IsBack

end ComputationalPaths.DependentPath
