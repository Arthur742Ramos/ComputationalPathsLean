/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.CodeLemmas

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

/-! ## Maps between two copies of the corners -/

namespace Stage

/-- The copy `i` at the start and the copy `j` at the end. -/
def bits (c : Stage S) (i j : Bool) : Map c.sq c.sq :=
  ⟨.id _, fun x => (x.1, bif x.2 then j else i)⟩

theorem bits_id : c.bits false true = .id c.sq :=
  Map.ext rfl (by funext ⟨k, x⟩; cases x <;> rfl)

theorem bits_same (i : Bool) : c.bits i i = (c.side i).comp c.pr :=
  Map.ext rfl (by funext ⟨k, x⟩; cases x <;> rfl)

theorem bits_side (i j e : Bool) : (c.bits i j).comp (c.side e) = c.side (bif e then j else i) := by
  cases e <;> rfl

theorem bits_comp (i j k l : Bool) :
    (c.bits i j).comp (c.bits k l) = c.bits (bif k then j else i) (bif l then j else i) :=
  Map.ext rfl (by funext ⟨k, x⟩; cases x <;> rfl)

theorem bits_res (i j : Bool) (ρ : Map c' c) : ρ.sq.comp (c'.bits i j) = (c.bits i j).comp ρ.sq :=
  Map.ext (World.Hom.comp_id _) rfl

theorem pr_bits (i j : Bool) : c.pr.comp (c.bits i j) = c.pr := rfl

/-- Three copies of each corner. -/
abbrev tri (c : Stage S) : Stage S := c.on (c.corners × Three)

/-- The first two copies. -/
def fst₃ (c : Stage S) : Map c.sq c.tri := ⟨.id _, Prod.map _root_.id Three.one⟩

/-- The last two copies. -/
def snd₃ (c : Stage S) : Map c.sq c.tri := ⟨.id _, Prod.map _root_.id (Three.two false)⟩

/-- The first and the last copy. -/
def out₃ (c : Stage S) : Map c.sq c.tri := ⟨.id _, Three.ends c.corners⟩

/-- A map of stages on all three copies. -/
def Map.tri (ρ : Map c' c) : Map c'.tri c.tri := ⟨ρ.map, Prod.map ρ.fn _root_.id⟩

theorem tri_fst (ρ : Map c' c) : ρ.tri.comp c'.fst₃ = c.fst₃.comp ρ.sq :=
  Map.ext (World.Hom.comp_id _) rfl

theorem tri_snd (ρ : Map c' c) : ρ.tri.comp c'.snd₃ = c.snd₃.comp ρ.sq :=
  Map.ext (World.Hom.comp_id _) rfl

theorem tri_out (ρ : Map c' c) : ρ.tri.comp c'.out₃ = c.out₃.comp ρ.sq :=
  Map.ext (World.Hom.comp_id _) rfl

theorem fst_snd : c.fst₃.comp (c.side true) = c.snd₃.comp (c.side false) := rfl

theorem out_start : c.out₃.comp (c.side false) = c.fst₃.comp (c.side false) := rfl

theorem out_end : c.out₃.comp (c.side true) = c.snd₃.comp (c.side true) := rfl

/-- The three copies, sent to the copies `i`, `j` and `k` of two. -/
def bits₃ (c : Stage S) (i j k : Bool) : Map c.tri c.sq :=
  ⟨.id _, fun x => (x.1, match x.2 with
    | .mid => i
    | .end => j
    | .far => k)⟩

theorem bits_fst (i j k : Bool) : (c.bits₃ i j k).comp c.fst₃ = c.bits i j :=
  Map.ext rfl (by funext ⟨k, x⟩; cases x <;> rfl)

theorem bits_snd (i j k : Bool) : (c.bits₃ i j k).comp c.snd₃ = c.bits j k :=
  Map.ext rfl (by funext ⟨k, x⟩; cases x <;> rfl)

theorem bits_out (i j k : Bool) : (c.bits₃ i j k).comp c.out₃ = c.bits i k :=
  Map.ext rfl (by funext ⟨k, x⟩; cases x <;> rfl)

end Stage

namespace Value

/-- The link in the other direction. -/
noncomputable def flip (z : Value c.sq) : Value c.sq := z.res (c.bits true false)

theorem flip_side (z : Value c.sq) (e : Bool) : z.flip.res (c.side e) = z.res (c.side !e) := by
  rw [flip, res_res, Stage.bits_side]; cases e <;> rfl

theorem flip_res (z : Value c.sq) (ρ : Map c' c) : (z.res ρ.sq).flip = z.flip.res ρ.sq := by
  rw [flip, flip, res_res, res_res, Stage.bits_res]

/-- `z` is the composite of the links `x` and `y`: over three corners there is a value with `x`
and `y` as sides, and `z` is its third side. -/
def IsComp (x y z : Value c.sq) : Prop :=
  ∃ G : Value c.tri, G.res c.fst₃ = x ∧ G.res c.snd₃ = y ∧ G.res c.out₃ = z

theorem tri_ext {G G' : Value c.tri} (h : G.res c.fst₃ = G'.res c.fst₃)
    (h' : G.res c.snd₃ = G'.res c.snd₃) : G = G' :=
  cover_ext G (cover_three (K := c.corners) false) h h'

theorem tri_exists {x y : Value c.sq} (h : x.res (c.side true) = y.res (c.side false)) :
    ∃ G : Value c.tri, G.res c.fst₃ = x ∧ G.res c.snd₃ = y :=
  Value.glue (c := c.tri) (cover_three (K := c.corners) false) (x := x) (y := y) h

theorem IsComp.unique {x y z z' : Value c.sq} (H : IsComp x y z) (H' : IsComp x y z') : z = z' := by
  obtain ⟨G, g, g', rfl⟩ := H
  obtain ⟨G', h, h', rfl⟩ := H'
  rw [tri_ext (g.trans h.symm) (g'.trans h'.symm)]

theorem IsComp.exists {x y : Value c.sq} (h : x.res (c.side true) = y.res (c.side false)) :
    ∃ z, IsComp x y z := by
  obtain ⟨G, g, g'⟩ := tri_exists h; exact ⟨_, G, g, g', rfl⟩

theorem IsComp.start {x y z : Value c.sq} (H : IsComp x y z) :
    z.res (c.side false) = x.res (c.side false) := by
  obtain ⟨G, rfl, -, rfl⟩ := H
  rw [res_res, res_res, Stage.out_start]

theorem IsComp.end {x y z : Value c.sq} (H : IsComp x y z) :
    z.res (c.side true) = y.res (c.side true) := by
  obtain ⟨G, -, rfl, rfl⟩ := H
  rw [res_res, res_res, Stage.out_end]

theorem IsComp.res {x y z : Value c.sq} (H : IsComp x y z) (ρ : Map c' c) :
    IsComp (x.res ρ.sq) (y.res ρ.sq) (z.res ρ.sq) := by
  obtain ⟨G, rfl, rfl, rfl⟩ := H
  exact ⟨G.res ρ.tri, by simp only [res_res, Stage.tri_fst], by simp only [res_res, Stage.tri_snd],
    by simp only [res_res, Stage.tri_out]⟩

open Classical in
/-- The composite of two links. -/
noncomputable def comp (x y : Value c.sq) : Value c.sq :=
  if H : ∃ z, IsComp x y z then H.choose else x

theorem IsComp.eq {x y z : Value c.sq} (H : IsComp x y z) : x.comp y = z := by
  have h : ∃ z, IsComp x y z := ⟨z, H⟩
  rw [comp, dif_pos h]; exact h.choose_spec.unique H

variable {x y : Value c.sq} (h : x.res (c.side true) = y.res (c.side false))
include h

theorem comp_spec : IsComp x y (x.comp y) := by
  obtain ⟨z, H⟩ := IsComp.exists h; rw [H.eq]; exact H

theorem comp_start : (x.comp y).res (c.side false) = x.res (c.side false) := (comp_spec h).start

theorem comp_end : (x.comp y).res (c.side true) = y.res (c.side true) := (comp_spec h).end

theorem comp_res (ρ : Map c' c) : (x.res ρ.sq).comp (y.res ρ.sq) = (x.comp y).res ρ.sq :=
  ((comp_spec h).res ρ).eq

end Value

/-! ## Right links -/

namespace Code.Good

variable {t : Tm S}

/-- The reversed link is right. -/
theorem flip_right {E : Code c.sq} (hE : E.Good) {i j : Bool} {z : Value c.sq}
    (h : (E.res (c.bits i j)).Rt _ (.id _) t z) :
    (E.res (c.bits j i)).Rt _ (.id _) t z.flip := by
  refine ((hE.res _).res_var h (ρ := c.bits true false) rfl).cast ?_
  rw [Code.res_res, Stage.bits_comp]; rfl

/-- The composite of right links is right. -/
theorem comp_right {E : Code c.sq} (hE : E.Good) {i j k : Bool} {x y : Value c.sq}
    (h : (E.res (c.bits i j)).Rt _ (.id _) t x) (h' : (E.res (c.bits j k)).Rt _ (.id _) t y)
    (e : x.res (c.side true) = y.res (c.side false)) :
    (E.res (c.bits i k)).Rt _ (.id _) t (x.comp y) := by
  obtain ⟨G, g, g', H⟩ := Value.comp_spec e
  have hG : (E.res (c.bits₃ i j k)).Rt _ (.id _) t G := by
    refine (hE.res _).glue (cover_three (K := c.corners) false) (h.cast' g ?_) (h'.cast' g' ?_)
    · exact (Code.res_res _ _ _).trans (congrArg _ (Stage.bits_fst i j k))
    · exact (Code.res_res _ _ _).trans (congrArg _ (Stage.bits_snd i j k))
  exact ((hE.res _).res_var hG (ρ := c.out₃) rfl).cast' H.symm
    ((Code.res_res _ _ _).trans (congrArg _ (Stage.bits_out i j k))).symm

/-- The composite of right links for a constant code is right. -/
theorem comp_const {T : Code c} (hT : T.Good) {x y : Value c.sq}
    (h : (T.res c.pr).Rt _ (.id _) t x) (h' : (T.res c.pr).Rt _ (.id _) t y)
    (e : x.res (c.side true) = y.res (c.side false)) :
    (T.res c.pr).Rt _ (.id _) t (x.comp y) := by
  have := (hT.res c.pr).comp_right (i := false) (j := false) (k := false) (x := x) (y := y)
    (h.cast (Code.res_res _ _ _)) (h'.cast (Code.res_res _ _ _)) e
  exact this.cast (Code.res_res T c.pr (c.bits false false)).symm

end Code.Good

/-! ## Links over a path -/

section Path

variable {A : Ty S} {a b p u : Tm S} (h : c.world.Has a A) (hp : c.world.Has p (.id A a b))

/-- A link over a path is determined by its two sides and its restriction to an end. -/
theorem Value.link_ext {Z Z' : Value (c.path h).sq}
    (H : Z.res (c.at h hp).sq = Z'.res (c.at h hp).sq)
    (H' : ∀ e, Z.res ((c.path h).side e) = Z'.res ((c.path h).side e)) : Z = Z' := by
  refine Value.lift_ext (c := c.sq) h hp H ?_
  rintro ⟨k, e⟩
  have := congrArg (fun x => x.res ((c.path h).part fun _ : Unit => k)) (H' e)
  exact (Value.res_res Z _ _).symm.trans (this.trans (Value.res_res Z' _ _))

/-- **A link between the ends of two values over a path comes from a link over the path.** -/
theorem Code.Good.full_link {E : Code (c.path h).sq} (hE : E.Good) {W W' : Value (c.path h)}
    {r : Value c.sq} (hW : (E.res ((c.path h).side false)).Rt _ (.id _) u W)
    (hW' : (E.res ((c.path h).side true)).Rt _ (.id _) u W')
    (hr : (E.res (c.at h hp).sq).Rt _ (.id _) (u.subst (inst₂ b p)) r)
    (e : r.res (c.side false) = W.res (c.at h hp)) (e' : r.res (c.side true) = W'.res (c.at h hp)) :
    ∃ Z, E.Rt _ (.id _) u Z ∧ Z.res ((c.path h).side false) = W ∧
      Z.res ((c.path h).side true) = W' ∧ Z.res (c.at h hp).sq = r := by
  let L : c.sq.corners → Value ((c.sq.path h).on Unit) := fun x =>
    bif x.2 then W'.res ((c.path h).part fun _ => x.1) else W.res ((c.path h).part fun _ => x.1)
  obtain ⟨Z, hZ, e₁, e₂⟩ : ∃ Z, E.Rt _ (.id _) u Z ∧ Z.res (Stage.at c.sq h hp) = r ∧
      ∀ x, Z.res ((c.sq.path h).part fun _ : Unit => x) = L x := by
    refine Code.Good.full (c := c.sq) h hp hE hr ?_ ?_
    · rintro ⟨k, _ | _⟩
      · exact ((hE.res _).res_var hW (ρ := (c.path h).part fun _ : Unit => k) rfl).cast
          (Code.res_res E ((c.path h).side false) ((c.path h).part fun _ : Unit => k)).symm
      · exact ((hE.res _).res_var hW' (ρ := (c.path h).part fun _ : Unit => k) rfl).cast
          (Code.res_res E ((c.path h).side true) ((c.path h).part fun _ : Unit => k)).symm
    · rintro ⟨k, _ | _⟩
      · have := congrArg (fun x => x.res (c.part fun _ : Unit => k)) e
        exact (Value.res_res W _ _).trans ((congrArg W.res (Stage.part_at h hp fun _ => k)).trans
          (((Value.res_res W _ _).symm.trans this.symm).trans (Value.res_res r _ _)))
      · have := congrArg (fun x => x.res (c.part fun _ : Unit => k)) e'
        exact (Value.res_res W' _ _).trans ((congrArg W'.res (Stage.part_at h hp fun _ => k)).trans
          (((Value.res_res W' _ _).symm.trans this.symm).trans (Value.res_res r _ _)))
  refine ⟨Z, hZ, ?_, ?_, e₁⟩
  · refine Value.lift_ext h hp ?_ fun k => (Value.res_res Z _ _).trans (e₂ (k, false))
    refine (Value.res_res Z _ _).trans (Eq.trans ?_ e)
    rw [← e₁]
    exact (congrArg Z.res (Stage.side_at h hp _)).trans (Value.res_res Z _ _).symm
  · refine Value.lift_ext h hp ?_ fun k => (Value.res_res Z _ _).trans (e₂ (k, true))
    refine (Value.res_res Z _ _).trans (Eq.trans ?_ e')
    rw [← e₁]
    exact (congrArg Z.res (Stage.side_at h hp _)).trans (Value.res_res Z _ _).symm

end Path

/-! ## Moved values -/

open Classical in
/-- The value `x` of `a`, moved along the path `q` from `a` to `b`. -/
noncomputable def Code.move (T : Code c) (a b q : Tm S) (x : Value c) : Value c :=
  if H : ∃ y, T.Mv a b q x y then H.choose else x

section Move

variable {T : Code c} {a b q : Tm S} {x y : Value c}

theorem Code.Mv.eq (hT : T.Good) (H : T.Mv a b q x y) : T.move a b q x = y := by
  have h : ∃ y, T.Mv a b q x y := ⟨y, H⟩
  rw [Code.move, dif_pos h]; exact hT.mv_unique h.choose_spec H

namespace Code.Good

variable (hT : T.Good) (hq : c.world.Has q (.id T.ty a b)) (hx : T.Rt c (.id c) a x)
include hT hq hx

theorem move_spec : T.Mv a b q x (T.move a b q x) := by
  obtain ⟨y, H, -⟩ := hT.mv_exists hq hx; rw [H.eq hT]; exact H

/-- The moved value is right. -/
theorem move_right : T.Rt c (.id c) b (T.move a b q x) := by
  obtain ⟨y, H, h⟩ := hT.mv_exists hq hx; rw [H.eq hT]; exact h

/-- Moving commutes with restriction. -/
theorem move_res (ρ : Map c' c) : (T.res ρ).move (a.subst ρ.sub) (b.subst ρ.sub) (q.subst ρ.sub)
    (x.res ρ) = (T.move a b q x).res ρ :=
  ((hT.move_spec hq hx).res hT ρ).eq (hT.res ρ)

theorem move_res_var {ρ : Map c' c} (e : ρ.sub = .var) :
    (T.res ρ).move a b q (x.res ρ) = (T.move a b q x).res ρ := by
  have := hT.move_res hq hx ρ
  rwa [e, Exp.subst_var, Exp.subst_var, Exp.subst_var] at this

end Code.Good

end Move

/-- The ends of a moved link are the moved ends. -/
theorem Code.Good.move_side {T : Code c} (hT : T.Good) {a b q : Tm S} {z : Value c.sq}
    (hq : c.world.Has q (.id T.ty a b)) (hz : (T.res c.pr).Rt _ (.id _) a z) (e : Bool) :
    ((T.res c.pr).move a b q z).res (c.side e) = T.move a b q (z.res (c.side e)) := by
  have hq' : c.sq.world.Has q (.id (T.res c.pr).ty a b) := by
    rw [Code.ty_res, Stage.sub_pr, Exp.subst_var]; exact hq
  have := (hT.res c.pr).move_res_var hq' hz (ρ := c.side e) rfl
  rw [Code.pr_side] at this; exact this.symm

/-! ## Moving back -/

theorem Stage.pr_at {A : Ty S} {a b p : Tm S} (h : c.world.Has a A)
    (hp : c.world.Has p (.id A a b)) :
    (c.path h).pr.comp (c.at h hp).sq = (c.at h hp).comp c.pr :=
  Map.ext (World.Hom.comp_id _).symm rfl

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
    Z.res ((c.path h).side true) = Y ∧ Value.IsComp (Z.res (c.at h hq).sq) κ l

/-- The value `y` of `b` gives the value `x` of `a`: lift `y` along the path `q` and take the start
of the lift.  The link `l` goes from the moved `x` to `y`. -/
def IsBack (T : Code c) (a b q : Tm S) (y x : Value c) (l : Value c.sq) : Prop :=
  IsBackIn T T.ty a b q y x l

namespace IsBack

variable {T : Code c} {a b q : Tm S} {y x x' : Value c} {l l' : Value c.sq}

theorem «exists» (hT : T.Good) (hq : c.world.Has q (.id T.ty a b)) (hy : T.Rt c (.id c) b y) :
    ∃ x l, IsBack T a b q y x l ∧ T.Rt c (.id c) a x ∧ (T.res c.pr).Rt _ (.id _) b l ∧
      l.res (c.side false) = T.move a b q x ∧ l.res (c.side true) = y := by
  have h : c.world.Has a T.ty := hq.regular.2.id_inv.2.1
  have hu : (c.world.path h).Has (.var 1) (T.res (c.back h)).ty := by
    rw [Code.ty_res]
    have := World.Hom.end_ok h
    rwa [← World.Hom.subst_back _ h] at this
  have e : ∀ {b q : Tm S} (hq : c.world.Has q (.id T.ty a b)),
      (T.res (c.back h)).atEnd hq = T.res c.pr := fun hq => by
    rw [Code.atEnd, ← Code.res_res, Code.back_at]
  obtain ⟨Y, κ, H⟩ := (hT.res (c.back h)).lift h hq (u := .var 1) (x := y) hu
    (hy.cast (Code.back_at _ _ _))
  have hx : T.Rt c (.id c) a (Y.res (c.base h)) :=
    ((hT.res (c.back h)).res_right H.right (c.base h)).cast (Code.back_at _ _ _).symm
  obtain ⟨Y', κ', H'⟩ := (hT.res (c.back h)).lift h (.refl h.regular.2 h) (u := .var 1)
    (x := Y.res (c.base h)) hu (hx.cast (Code.back_at _ _ _))
  rw [e] at H H'
  have hE : ((T.res (c.back h)).res (c.path h).pr).Good := (hT.res _).res _
  obtain ⟨Z, hZ, z₀, z₁, z⟩ := hE.full_link h (.refl h.regular.2 h) (W := Y') (W' := Y) (r := κ')
    (H'.right.cast (Code.pr_side _ _)) (H.right.cast (Code.pr_side _ _))
    (H'.cyl.cast (Code.back_pr_at _ _ _)) H'.start H'.end
  have m : T.move a b q (Y.res (c.base h)) = Y'.res (c.at h hq) :=
    Code.Mv.eq hT ⟨h, hq, Y', κ', H', rfl⟩
  have s₀ : (Z.res (c.at h hq).sq).res (c.side false) = Y'.res (c.at h hq) := by
    rw [← z₀, Value.res_res, Value.res_res, Stage.side_comp]
  have s₁ : (Z.res (c.at h hq).sq).res (c.side true) = κ.res (c.side false) := by
    rw [H.start, ← z₁, Value.res_res, Value.res_res, Stage.side_comp]
  have hl := Value.comp_spec s₁
  refine ⟨_, _, ⟨h, hq, Y, Y', κ, κ', Z, H, H', rfl, z, z₀, z₁, hl⟩, hx, ?_, ?_, ?_⟩
  · refine hT.comp_const ?_ H.cyl s₁
    have := hE.res_right hZ (c.at h hq).sq
    exact this.cast (Code.back_pr_at _ _ _).symm
  · rw [hl.start, s₀, m]
  · rw [hl.end, H.end]

theorem unique (hT : T.Good) (H : IsBack T a b q y x l) (H' : IsBack T a b q y x' l') :
    x = x' ∧ l = l' := by
  obtain ⟨h, hq, Y, V, κ, μ, Z, H₁, H₂, rfl, z, z₀, z₁, hl⟩ := H
  obtain ⟨_, _, Y', V', κ', μ', Z', H₁', H₂', rfl, z', z₀', z₁', hl'⟩ := H'
  have e : ∀ {b q : Tm S} (hq : c.world.Has q (.id T.ty a b)),
      (T.res (c.back h)).res (c.at h hq) = (T.res c.pr).res (c.side false) := fun hq => by
    rw [Code.back_at, Code.pr_side]
  obtain ⟨rfl, rfl⟩ := (hT.res _).lift_unique h hq (hT.res c.pr) (e _) H₁ H₁'
  obtain ⟨rfl, rfl⟩ := (hT.res _).lift_unique h _ (hT.res c.pr) (e _) H₂ H₂'
  obtain rfl : Z = Z' := Value.link_ext h (.refl h.regular.2 h) (z.trans z'.symm) (by
    rintro (_ | _)
    · exact z₀.trans z₀'.symm
    · exact z₁.trans z₁'.symm)
  exact ⟨rfl, hl.unique hl'⟩

theorem spec (hT : T.Good) (hq : c.world.Has q (.id T.ty a b)) (hy : T.Rt c (.id c) b y)
    (H : IsBack T a b q y x l) : T.Rt c (.id c) a x ∧ (T.res c.pr).Rt _ (.id _) b l ∧
      l.res (c.side false) = T.move a b q x ∧ l.res (c.side true) = y := by
  obtain ⟨x', l', H', h⟩ := IsBack.exists hT hq hy
  obtain ⟨rfl, rfl⟩ := H.unique hT H'
  exact h

theorem res (hT : T.Good) (H : IsBack T a b q y x l) (ρ : Map c' c) :
    IsBack (T.res ρ) (a.subst ρ.sub) (b.subst ρ.sub) (q.subst ρ.sub) (y.res ρ) (x.res ρ)
      (l.res ρ.sq) := by
  rw [IsBack, Code.ty_res]
  obtain ⟨h, hq, Y, Y', κ, κ', Z, H₁, H₂, rfl, z, z₀, z₁, hl⟩ := H
  have e₁ : (T.res (c.back h)).res (Stage.over h ρ) = (T.res ρ).res (c'.back (h.sub ρ.map)) := by
    rw [Code.res_res, Stage.back_over, Code.res_res]
  have e₂ : (T.res c.pr).res ρ.sq = (T.res ρ).res c'.pr := by
    rw [Code.res_res, Stage.pr_comp, Code.res_res]
  have K₁ := H₁.res (hT.res _) (hT.res _) ρ
  have K₂ := H₂.res (hT.res _) (hT.res _) ρ
  rw [e₁, e₂] at K₁ K₂
  have o : ∀ {b q : Tm S} (hq : c.world.Has q (.id T.ty a b)),
      (Z.res (Stage.over h ρ).sq).res (c'.at (h.sub ρ.map) (hq.sub' ρ.map)).sq =
        (Z.res (c.at h hq).sq).res ρ.sq := fun hq => by
    rw [Value.res_res, Value.res_res, ← Stage.sq_comp, ← Stage.sq_comp, Stage.over_at]
  refine ⟨h.sub ρ.map, hq.sub' ρ.map, _, _, _, _, Z.res (Stage.over h ρ).sq, K₁, K₂, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [Value.res_res, Value.res_res, Stage.over_base]
  · exact (o (.refl h.regular.2 h)).trans (congrArg (Value.res · ρ.sq) z)
  · rw [← z₀, Value.res_res, Value.res_res, Stage.side_comp]
  · rw [← z₁, Value.res_res, Value.res_res, Stage.side_comp]
  · rw [o hq]; exact hl.res ρ

end IsBack

end ComputationalPaths.DependentPath
