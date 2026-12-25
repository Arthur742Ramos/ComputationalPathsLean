/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.CodeParts

/-!
# Covers, squares and moved values

What follows for a code from the statements in `CodeParts.lean`, for right values.

* `Code.Nice.cover_ext`, `Code.Nice.glue`: a right value over a cover of the corners is given by its
  two parts.
* `Code.Nice.box_ext`, `Code.Nice.box`: a right value over a square is given by three sides.
* `Code.Nice.pick_exists`, `Code.Nice.pick_unique`: extension by constant data from one copy of each
  corner, which may depend on the corner.
* `Code.Nice.mv_exists`, `Code.Nice.mv_unique`: a right value moves along a path in one way.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

/-! ## One copy of each corner -/

/-- The copy `β k` of each corner `k`. -/
def Stage.pick (c : Stage S) (β : c.corners → Bool) : Map c c.sq := ⟨.id _, fun k => (k, β k)⟩

/-- Exchange the two copies of the corners `k` with `β k`. -/
def Stage.turn (c : Stage S) (β : c.corners → Bool) : Map c.sq c.sq :=
  ⟨.id _, fun x => (x.1, xor x.2 (β x.1))⟩

theorem Stage.turn_turn (β : c.corners → Bool) : (c.turn β).comp (c.turn β) = .id c.sq :=
  Map.ext rfl (funext fun ⟨k, e⟩ => by
    change (k, xor (xor e (β k)) (β k)) = (k, e)
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false])

theorem Stage.turn_side (β : c.corners → Bool) : (c.turn β).comp (c.side false) = c.pick β :=
  Map.ext rfl (funext fun k => congrArg (Prod.mk k) (Bool.false_xor (β k)))

theorem Stage.turn_pick (β : c.corners → Bool) : (c.turn β).comp (c.pick β) = c.side false :=
  Map.ext rfl (funext fun k => congrArg (Prod.mk k) (Bool.xor_self (β k)))

theorem Stage.pr_turn (β : c.corners → Bool) : c.pr.comp (c.turn β) = (Map.id c).comp c.pr := rfl

namespace Code.Nice

section Pick

variable {T : Code c.sq} (hT : T.Nice) (β : c.corners → Bool) {t : Tm S}
include hT

/-- A right value on one copy of each corner extends to both by constant data. -/
theorem pick_exists {x : Value c} (hx : (T.res (c.pick β)).Rt c (.id c) t x) :
    ∃ y, T.Rt _ (.id _) t y ∧ y.res (c.pick β) = x ∧ y.Flat := by
  obtain ⟨y, h, e, f⟩ := (hT.res (c.turn β)).ext false (t := t) (x := x)
    (hx.cast (by rw [res_res, Stage.turn_side]))
  refine ⟨y.res (c.turn β), ?_, ?_, f.res (Stage.pr_turn β)⟩
  · exact ((hT.res _).good.res_var h rfl).cast (by rw [res_res, Stage.turn_turn, res_id])
  · rw [Value.res_res, Stage.turn_pick, e]

/-- This extension is unique. -/
theorem pick_unique {x y : Value c.sq} (hx : T.Rt _ (.id _) t x) (hy : T.Rt _ (.id _) t y)
    (fx : x.Flat) (fy : y.Flat) (e : x.res (c.pick β) = y.res (c.pick β)) : x = y := by
  have := (hT.res (c.turn β)).ext_unique false (hT.good.res_var hx rfl) (hT.good.res_var hy rfl)
    (fx.res (Stage.pr_turn β)) (fy.res (Stage.pr_turn β))
    (by rw [Value.res_res, Value.res_res, Stage.turn_side, e])
  have := congrArg (Value.res · (c.turn β)) this
  rwa [Value.res_res, Value.res_res, Stage.turn_turn, Value.res_id, Value.res_id] at this

end Pick

/-! ## Covers -/

section Cover

variable {T : Code c} (hT : T.Nice) {U U' W : Type} [Nonempty U] [Nonempty U'] {i : U → c.corners}
  {j : U' → c.corners} {a : W → U} {b : W → U'} (C : CornerCover i j a b) {t : Tm S}
include hT C

/-- **A right value over a cover is determined by its two parts.** -/
theorem cover_ext {x y : Value c} (hx : T.Rt c (.id c) t x) (hy : T.Rt c (.id c) t y)
    (h : x.res (c.part i) = y.res (c.part i)) (h' : x.res (c.part j) = y.res (c.part j)) :
    x = y := by
  classical
  obtain ⟨w⟩ := C.nonempty
  -- each corner, together with a corner in the first part
  let r : c.corners → U := fun k => if H : ∃ u, i u = k then H.choose else a w
  let m : Map c.sq c := ⟨.id _, fun x => bif x.2 then x.1 else i (r x.1)⟩
  have key : x.res m = y.res m := by
    refine (hT.res m).comb_ext (hT.good.res_var hx rfl) (hT.good.res_var hy rfl) ?_ fun k => ?_
    · have e : m.comp (c.side false) = (c.part i).comp ((c.on U).part r) := rfl
      rw [Value.res_res, Value.res_res, e, ← Value.res_res, ← Value.res_res, h]
    · rw [Value.res_res, Value.res_res]
      by_cases H : ∃ u, i u = k
      · have e : m.comp (c.tooth k) = (c.part i).comp ((c.on U).part (fun _ : Bool => r k)) := by
          refine Map.ext rfl (funext fun e => ?_)
          have : i (r k) = k := by simp only [r, dif_pos H]; exact H.choose_spec
          cases e
          · rfl
          · exact this.symm
        rw [e, ← Value.res_res, ← Value.res_res, h]
      · obtain ⟨u', hu'⟩ : ∃ u', j u' = k := (C.cover k).resolve_left H
        have e : m.comp (c.tooth k) =
            (c.part j).comp ((c.on U').part (fun e : Bool => bif e then u' else b w)) := by
          refine Map.ext rfl (funext fun e => ?_)
          cases e
          · have : r k = a w := by simp only [r, dif_neg H]
            exact (congrArg i this).trans (C.comm w)
          · exact hu'.symm
        rw [e, ← Value.res_res, ← Value.res_res, h']
  have := congrArg (Value.res · (c.side true)) key
  rwa [Value.res_res, Value.res_res, show m.comp (c.side true) = .id c from rfl, Value.res_id,
    Value.res_id] at this

/-- **Right values over the two parts of a cover come from a right value if they agree on the common
part.** -/
theorem glue [Nonempty W] {x : Value (c.on U)} {y : Value (c.on U')}
    (hx : (T.res (c.part i)).Rt _ (.id _) t x) (hy : (T.res (c.part j)).Rt _ (.id _) t y)
    (h : x.res ((c.on U).part a) = y.res ((c.on U').part b)) :
    ∃ z, T.Rt c (.id c) t z ∧ z.res (c.part i) = x ∧ z.res (c.part j) = y := by
  classical
  obtain ⟨w⟩ := C.nonempty
  let r : c.corners → U := fun k => if H : ∃ u, i u = k then H.choose else a w
  have hr : ∀ u, r (i u) = u := fun u => by
    have H : ∃ v, i v = i u := ⟨u, rfl⟩
    exact C.inj (by simp only [r, dif_pos H]; exact H.choose_spec)
  have hr' : ∀ k, (¬ ∃ u, i u = k) → r k = a w := fun k H => by simp only [r, dif_neg H]
  let r' : c.corners → U' := fun k => if H : ∃ u, j u = k then H.choose else b w
  have hr₂ : ∀ u, r' (j u) = u := fun u => by
    have H : ∃ v, j v = j u := ⟨u, rfl⟩
    exact C.inj' (by simp only [r', dif_pos H]; exact H.choose_spec)
  have cov : ∀ k, (¬ ∃ u, i u = k) → j (r' k) = k := fun k H => by
    obtain ⟨u, rfl⟩ := (C.cover k).resolve_left H; rw [hr₂]
  let m : Map c.sq c := ⟨.id _, fun x => bif x.2 then x.1 else i (r x.1)⟩
  let E : c.corners → Value (c.on Bool) := fun k =>
    if ∃ u, i u = k then x.res ((c.on U).part fun _ : Bool => r k)
    else y.res ((c.on U').part fun e : Bool => bif e then r' k else b w)
  have E₁ : ∀ {k}, (∃ u, i u = k) → E k = x.res ((c.on U).part fun _ : Bool => r k) := fun H =>
    if_pos H
  have E₂ : ∀ {k}, (¬ ∃ u, i u = k) → E k =
      y.res ((c.on U').part fun e : Bool => bif e then r' k else b w) := fun H => if_neg H
  obtain ⟨z, hz, z₀, zE⟩ := (hT.res m).comb (t := t) (x := x.res ((c.on U).part r)) (E := E)
    (((hT.res _).good.res_var hx (ρ := (c.on U).part r) rfl).cast (by rw [res_res, res_res]; rfl))
    (fun k => by
      by_cases H : ∃ u, i u = k
      · rw [E₁ H]
        refine ((hT.res _).good.res_var hx (ρ := (c.on U).part fun _ : Bool => r k) rfl).cast ?_
        rw [res_res, res_res]
        refine congrArg T.res (Map.ext rfl (funext fun e => ?_))
        obtain ⟨u, rfl⟩ := H
        cases e
        · rfl
        · exact (congrArg i (hr u)).symm
      · rw [E₂ H]
        refine ((hT.res _).good.res_var hy
          (ρ := (c.on U').part fun e : Bool => bif e then r' k else b w) rfl).cast ?_
        rw [res_res, res_res]
        refine congrArg T.res (Map.ext rfl (funext fun e => ?_))
        cases e
        · exact (congrArg i (hr' k H)).trans (C.comm w)
        · exact (cov k H).symm)
    (fun k => by
      by_cases H : ∃ u, i u = k
      · rw [E₁ H, Value.res_res, Value.res_res]; rfl
      · rw [E₂ H, Value.res_res, Value.res_res]
        have := congrArg (Value.res · ((c.on W).part fun _ : Unit => w)) h
        rw [Value.res_res, Value.res_res] at this
        refine this.symm.trans (congrArg x.res (Map.ext rfl (funext fun _ => ?_)))
        exact (hr' k H).symm)
  refine ⟨z.res (c.side true), ?_, ?_, ?_⟩
  · exact ((hT.res m).good.res_var hz (ρ := c.side true) rfl).cast (by
      rw [res_res]; exact (res_id T).symm)
  · have hm : m.comp (c.part i).sq = (c.part i).comp (c.on U).pr :=
      Map.ext rfl (funext fun ⟨u, e⟩ => by
        cases e
        · exact congrArg i (hr u)
        · rfl)
    have key : z.res (c.part i).sq = x.res (c.on U).pr := by
      refine ((hT.res (c.part i)).res (c.on U).pr).comb_ext (t := t) ?_
        ((hT.res _).good.res_var hx rfl) ?_ fun u => ?_
      · exact ((hT.res m).good.res_var hz (ρ := (c.part i).sq) rfl).cast (by
          rw [res_res, res_res, hm])
      · rw [Value.res_res, Stage.side_comp, ← Value.res_res, z₀, Value.res_res, Value.res_res]
        exact congrArg x.res (Map.ext rfl (funext hr))
      · refine (Value.res_res z _ _).trans ((zE (i u)).trans ((E₁ ⟨u, rfl⟩).trans ?_))
        rw [Value.res_res]
        exact congrArg x.res (Map.ext rfl (funext fun _ => hr u))
    have := congrArg (Value.res · ((c.on U).side true)) key
    rw [Value.res_res, Value.res_res, Stage.pr_side, Value.res_id, Stage.side_comp] at this
    rw [Value.res_res]; exact this
  · have hω : ∀ u' : U', ∃ w', r (j u') = a w' ∧
        ((∃ u, i u = j u') → b w' = u') ∧ ((¬ ∃ u, i u = j u') → b w' = b w) := fun u' => by
      by_cases H : ∃ u, i u = j u'
      · obtain ⟨u, hu⟩ := H
        obtain ⟨w', e, e'⟩ := C.pull u u' hu
        exact ⟨w', by rw [← hu, hr, e], fun _ => e', fun H => (H ⟨u, hu⟩).elim⟩
      · exact ⟨w, hr' _ H, fun h => (H h).elim, fun _ => rfl⟩
    choose ω ω₁ ω₂ ω₃ using hω
    let m' : Map (c.on U').sq (c.on U') := ⟨.id _, fun x => bif x.2 then x.1 else b (ω x.1)⟩
    have hm : m.comp (c.part j).sq = (c.part j).comp m' :=
      Map.ext rfl (funext fun ⟨u, e⟩ => by
        cases e
        · exact (congrArg i (ω₁ u)).trans (C.comm _)
        · rfl)
    have key : z.res (c.part j).sq = y.res m' := by
      refine ((hT.res (c.part j)).res m').comb_ext (t := t) ?_
        ((hT.res _).good.res_var hy rfl) ?_ fun u => ?_
      · exact ((hT.res m).good.res_var hz (ρ := (c.part j).sq) rfl).cast (by
          rw [res_res, res_res, hm])
      · rw [Value.res_res, Stage.side_comp, ← Value.res_res, z₀, Value.res_res, Value.res_res]
        have := congrArg (Value.res · ((c.on W).part ω)) h
        rw [Value.res_res, Value.res_res] at this
        have e : ((c.on U).part r).comp (c.part j) = ((c.on U).part a).comp ((c.on W).part ω) :=
          Map.ext rfl (funext ω₁)
        exact (congrArg x.res e).trans this
      · refine (Value.res_res z _ _).trans ((zE (j u)).trans ?_)
        by_cases H : ∃ v, i v = j u
        · refine (E₁ H).trans ?_
          have := congrArg (Value.res · ((c.on W).part fun _ : Bool => ω u)) h
          rw [Value.res_res, Value.res_res] at this
          have e : ((c.on U).part fun _ : Bool => r (j u)) =
              ((c.on U).part a).comp ((c.on W).part fun _ : Bool => ω u) :=
            Map.ext rfl (funext fun _ => ω₁ u)
          refine (congrArg x.res e).trans (this.trans ?_)
          rw [Value.res_res]
          refine congrArg y.res (Map.ext rfl (funext fun e => ?_))
          cases e
          · rfl
          · exact ω₂ u H
        · refine (E₂ H).trans ?_
          rw [Value.res_res]
          refine congrArg y.res (Map.ext rfl (funext fun e => ?_))
          cases e
          · exact (ω₃ u H).symm
          · exact hr₂ u
    have := congrArg (Value.res · ((c.on U').side true)) key
    rw [Value.res_res, Value.res_res, show m'.comp ((c.on U').side true) = .id _ from rfl,
      Value.res_id, Stage.side_comp] at this
    rw [Value.res_res]; exact this

end Cover

/-! ## Squares -/

section Square

variable {T : Code c.sq.sq} (hT : T.Nice) (e : Bool) {t : Tm S}
include hT

/-- **A right value over a square is determined by three sides.** -/
theorem box_ext {x y : Value c.sq.sq} (hx : T.Rt _ (.id _) t x) (hy : T.Rt _ (.id _) t y)
    (h : x.res (c.first e) = y.res (c.first e))
    (h₀ : x.res (c.sq.side false) = y.res (c.sq.side false))
    (h₁ : x.res (c.sq.side true) = y.res (c.sq.side true)) : x = y := by
  refine hT.cover_ext (cover_square (K := c.corners) e) hx hy ?_ h₀
  refine (hT.res (c.corner e)).cover_ext (cover_three (K := c.corners) e) (hT.good.res_var hx rfl)
    (hT.good.res_var hy rfl) ?_ ?_
  · have := c.corner_one e
    exact (Value.res_res x _ _).trans ((congrArg x.res this).trans (h.trans
      ((congrArg y.res this).symm.trans (Value.res_res y _ _).symm)))
  · have := c.corner_two e
    exact (Value.res_res x _ _).trans ((congrArg x.res this).trans (h₁.trans
      ((congrArg y.res this).symm.trans (Value.res_res y _ _).symm)))

/-- **Three sides of a square can be filled with a right value.** -/
theorem box {z v w : Value c.sq} (hz : (T.res (c.first e)).Rt _ (.id _) t z)
    (hv : (T.res (c.sq.side false)).Rt _ (.id _) t v)
    (hw : (T.res (c.sq.side true)).Rt _ (.id _) t w)
    (ev : z.res (c.side false) = v.res (c.side e)) (ew : z.res (c.side true) = w.res (c.side e)) :
    ∃ Z, T.Rt _ (.id _) t Z ∧ Z.res (c.first e) = z ∧ Z.res (c.sq.side false) = v ∧
      Z.res (c.sq.side true) = w := by
  have e₁ := c.corner_one e
  have e₂ := c.corner_two e
  obtain ⟨G, hG, g, g'⟩ := (hT.res (c.corner e)).glue (cover_three (K := c.corners) e)
    (x := z) (y := w) (hz.cast ((res_res _ _ _).trans (congrArg T.res e₁)))
    (hw.cast ((res_res _ _ _).trans (congrArg T.res e₂))) ew
  have em : G.res ((c.on (c.corners × Three)).part fun k => (k, Three.mid)) = v.res (c.side e) := by
    have := congrArg (fun x : Value c.sq => x.res (c.side false)) g
    exact ((Value.res_res G _ _).symm.trans this).trans ev
  obtain ⟨Z, hZ, h, h'⟩ := hT.glue (cover_square (K := c.corners) e) (x := G) (y := v) hG hv em
  refine ⟨Z, hZ, ?_, h', ?_⟩
  · exact (congrArg Z.res e₁).symm.trans ((Value.res_res Z _ _).symm.trans
      ((congrArg (Value.res · _) h).trans g))
  · exact (congrArg Z.res e₂).symm.trans ((Value.res_res Z _ _).symm.trans
      ((congrArg (Value.res · _) h).trans g'))

/-- A right value over a square is determined by three sides, of which two are opposite sides in the
first direction. -/
theorem box_ext₂ {x y : Value c.sq.sq} (hx : T.Rt _ (.id _) t x) (hy : T.Rt _ (.id _) t y)
    (h : x.res (c.sq.side e) = y.res (c.sq.side e))
    (h' : ∀ i, x.res (c.first i) = y.res (c.first i)) : x = y := by
  have : x.res c.swap = y.res c.swap := (hT.res c.swap).box_ext e (hT.good.res_var hx rfl)
    (hT.good.res_var hy rfl)
    (by rw [Value.res_res, Value.res_res, Stage.swap_first, h])
    (by rw [Value.res_res, Value.res_res, Stage.swap_side, h'])
    (by rw [Value.res_res, Value.res_res, Stage.swap_side, h'])
  have e₁ := congrArg (Value.res · c.swap) this
  rwa [Value.res_res, Value.res_res, show c.swap.comp c.swap = .id c.sq.sq from rfl, Value.res_id,
    Value.res_id] at e₁

/-- **Three sides of a square can be filled**, of which two are opposite in the first
direction. -/
theorem box₂ {w : Value c.sq} {z : Bool → Value c.sq} (hw : (T.res (c.sq.side e)).Rt _ (.id _) t w)
    (hz : ∀ i, (T.res (c.first i)).Rt _ (.id _) t (z i))
    (h : ∀ i, w.res (c.side i) = (z i).res (c.side e)) :
    ∃ Z, T.Rt _ (.id _) t Z ∧ Z.res (c.sq.side e) = w ∧ ∀ i, Z.res (c.first i) = z i := by
  obtain ⟨Z, r, e₁, e₂, e₃⟩ := (hT.res c.swap).box e (z := w) (v := z false) (w := z true)
    (hw.cast (by rw [res_res, Stage.swap_first]))
    ((hz false).cast (by rw [res_res, Stage.swap_side]))
    ((hz true).cast (by rw [res_res, Stage.swap_side])) (h false) (h true)
  refine ⟨Z.res c.swap, ?_, ?_, ?_⟩
  · have := (hT.res c.swap).good.res_var r (ρ := c.swap) rfl
    exact this.cast (by rw [res_res, show c.swap.comp c.swap = .id c.sq.sq from rfl, res_id])
  · rw [Value.res_res, Stage.swap_side, e₁]
  · rintro (_ | _)
    · rw [Value.res_res, Stage.swap_first, e₂]
    · rw [Value.res_res, Stage.swap_first, e₃]

end Square

/-! ## Moved values -/

section Moved

variable {T : Code c} (hT : T.Nice) {a b q : Tm S} {x y y' : Value c}
include hT

/-- **A right value moves along every path that ends at another term of the same type.** -/
theorem mv_exists (hq : c.world.Has q (.id T.ty a b)) (hx : T.Rt c (.id c) a x) :
    ∃ y, T.Mv a b q x y ∧ T.Rt c (.id c) b y := by
  have h : c.world.Has a T.ty := hq.regular.2.id_inv.2.1
  have hu : (c.world.path h).Has (.var 1) (T.res (c.back h)).ty := by
    rw [ty_res]
    have := World.Hom.end_ok h
    rwa [← World.Hom.subst_back _ h] at this
  obtain ⟨Y, κ, H⟩ := (hT.res (c.back h)).lift h (.refl h.regular.2 h) (u := .var 1) (x := x) hu
    (by rw [back_at]; exact hx)
  rw [atEnd_back] at H
  refine ⟨_, mv_iff.2 ⟨h, hq, Y, κ, H, rfl⟩, ?_⟩
  have := (hT.res (c.back h)).good.res_right H.right (c.at h hq)
  rwa [back_at] at this

/-- **The moved value is unique.** -/
theorem mv_unique (H : T.Mv a b q x y) (H' : T.Mv a b q x y') : y = y' := by
  obtain ⟨h, hq, Y, κ, K, rfl⟩ := mv_iff.1 H
  obtain ⟨_, _, Y', κ', K', rfl⟩ := mv_iff.1 H'
  rw [← atEnd_back T h (.refl h.regular.2 h)] at K K'
  rw [((hT.res (c.back h)).lift_unique h _ K K').1]

end Moved

/-! ## Links over a path -/

section Path

variable {A : Ty S} {a b p u : Tm S} (h : c.world.Has a A) (hp : c.world.Has p (.id A a b))

/-- A right link over a path is determined by its two sides and its restriction to an end. -/
theorem link_ext {E : Code (c.path h).sq} (hE : E.Nice) {Z Z' : Value (c.path h).sq}
    (r : E.Rt _ (.id _) u Z) (r' : E.Rt _ (.id _) u Z')
    (H : Z.res (c.at h hp).sq = Z'.res (c.at h hp).sq)
    (H' : ∀ e, Z.res ((c.path h).side e) = Z'.res ((c.path h).side e)) : Z = Z' := by
  refine path_ext (c := c.sq) h hp hE r r' H ?_
  rintro ⟨k, e⟩
  have := congrArg (fun x => x.res ((c.path h).dot k)) (H' e)
  exact (Value.res_res Z _ _).symm.trans (this.trans (Value.res_res Z' _ _))

/-- **A link between the ends of two values over a path comes from a link over the path.** -/
theorem full_link {E : Code (c.path h).sq} (hE : E.Nice) {W W' : Value (c.path h)}
    {r : Value c.sq} (hW : (E.res ((c.path h).side false)).Rt _ (.id _) u W)
    (hW' : (E.res ((c.path h).side true)).Rt _ (.id _) u W')
    (hr : (E.res (c.at h hp).sq).Rt _ (.id _) (u.subst (inst₂ b p)) r)
    (e : r.res (c.side false) = W.res (c.at h hp)) (e' : r.res (c.side true) = W'.res (c.at h hp)) :
    ∃ Z, E.Rt _ (.id _) u Z ∧ Z.res ((c.path h).side false) = W ∧
      Z.res ((c.path h).side true) = W' ∧ Z.res (c.at h hp).sq = r := by
  let L : c.sq.corners → Value ((c.sq.path h).on Unit) := fun x =>
    bif x.2 then W'.res ((c.path h).dot x.1) else W.res ((c.path h).dot x.1)
  obtain ⟨Z, hZ, e₁, e₂⟩ : ∃ Z, E.Rt _ (.id _) u Z ∧ Z.res (Stage.at c.sq h hp) = r ∧
      ∀ x, Z.res ((c.sq.path h).dot x) = L x := by
    refine full (c := c.sq) h hp hE hr ?_ ?_
    · rintro ⟨k, _ | _⟩
      · exact ((hE.res _).good.res_var hW (ρ := (c.path h).dot k) rfl).cast
          (Code.res_res E ((c.path h).side false) ((c.path h).dot k)).symm
      · exact ((hE.res _).good.res_var hW' (ρ := (c.path h).dot k) rfl).cast
          (Code.res_res E ((c.path h).side true) ((c.path h).dot k)).symm
    · rintro ⟨k, _ | _⟩
      · have := congrArg (fun x => x.res (c.dot k)) e
        exact (Value.res_res W _ _).trans ((congrArg W.res (Stage.part_at h hp fun _ => k)).trans
          (((Value.res_res W _ _).symm.trans this.symm).trans (Value.res_res r _ _)))
      · have := congrArg (fun x => x.res (c.dot k)) e'
        exact (Value.res_res W' _ _).trans ((congrArg W'.res (Stage.part_at h hp fun _ => k)).trans
          (((Value.res_res W' _ _).symm.trans this.symm).trans (Value.res_res r _ _)))
  refine ⟨Z, hZ, ?_, ?_, e₁⟩
  · refine (hE.res _).path_ext h hp (hE.good.res_var hZ rfl) hW ?_ fun k =>
      (Value.res_res Z _ _).trans (e₂ (k, false))
    refine (Value.res_res Z _ _).trans (Eq.trans ?_ e)
    rw [← e₁]
    exact (congrArg Z.res (Stage.side_at h hp _)).trans (Value.res_res Z _ _).symm
  · refine (hE.res _).path_ext h hp (hE.good.res_var hZ rfl) hW' ?_ fun k =>
      (Value.res_res Z _ _).trans (e₂ (k, true))
    refine (Value.res_res Z _ _).trans (Eq.trans ?_ e')
    rw [← e₁]
    exact (congrArg Z.res (Stage.side_at h hp _)).trans (Value.res_res Z _ _).symm

end Path

end Code.Nice

end ComputationalPaths.DependentPath
