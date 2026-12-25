/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.CodeParts

/-!
# Right values can be glued, extended and lifted

The right values of a term, for a good code, behave like points of a fibration.

* `Code.Good.glue`: a value is right if its two parts over a cover of the corners are right.
* `Code.Good.box`: three sides of a square can be filled.
* `Code.Good.ext`, `Code.Good.ext_unique`: a right value on one side of a code over `K × Bool`
  extends to both sides, by constant data, in exactly one way.
* `IsLift`, `Code.Good.lift`, `Code.Good.lift_unique`: a right value at the end `(b, p)` of a path
  lifts to `Δ.path a`, in exactly one way.
* `Code.Mv`, `Code.Good.mv_exists`, `Code.Good.mv_unique`: a right value of `a` moves along a path
  from `a` to `b`, in exactly one way.

The code of the second component of a pair is not a part of the code of the pair, and it depends on
the value of the first component.  So the proof is by induction on the number of type formers
(`Exp.rank`), for all statements at once (`Below`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

/-! ## Lifts and moved values -/

section Lifts

variable {A : Ty S} {a b p u : Tm S}

/-- `Y` is a lift of the value `x` of `u[b, p]` to a value of `u` over `Δ.path a`, for the code
`T`, and `κ` goes from the end of `Y` to `x`, for the code `Q`. -/
structure IsLift (h : c.world.Has a A) (hp : c.world.Has p (.id A a b)) (T : Code (c.path h))
    (Q : Code c.sq) (u : Tm S) (x : Value c) (Y : Value (c.path h)) (κ : Value c.sq) : Prop where
  /-- The lift is right. -/
  right : T.Rt _ (.id _) u Y
  /-- The connection is right. -/
  cyl : Q.Rt _ (.id _) (u.subst (inst₂ b p)) κ
  /-- The connection starts at the end of the lift. -/
  start : κ.res (c.side false) = Y.res (c.at h hp)
  /-- The connection ends at the given value. -/
  «end» : κ.res (c.side true) = x
  /-- The data come from the formula. -/
  std : StdValue h hp u x Y κ

namespace Code

/-- The code `T` at the end `(b, p)` of the path, with two copies of each corner. -/
noncomputable abbrev atEnd {h : c.world.Has a A} (T : Code (c.path h))
    (hp : c.world.Has p (.id A a b)) : Code c.sq := T.res ((c.at h hp).comp c.pr)

/-- The value `y` of `b` is the value `x` of `a`, moved along the path `q`. -/
def Mv (T : Code c) (a b q : Tm S) (x y : Value c) : Prop :=
  ∃ (h : c.world.Has a T.ty) (hq : c.world.Has q (.id T.ty a b)) (Y : Value (c.path h))
    (κ : Value c.sq),
      IsLift h (.refl h.regular.2 h) (T.res (c.back h)) (T.res c.pr) (.var 1) x Y κ ∧
        Y.res (c.at h hq) = y

theorem Good.res_right {T : Code c} (hT : T.Good) {t : Tm S} {x : Value c}
    (hx : T.Rt c (.id c) t x) (ρ : Map c' c) :
    (T.res ρ).Rt c' (.id c') (t.subst ρ.sub) (x.res ρ) := by
  rw [rt_res_id]; exact hT.mono hx ρ

end Code

end Lifts

theorem Code.Good.res_var {T : Code c} (hT : T.Good) {t : Tm S} {x : Value c}
    (hx : T.Rt c (.id c) t x) {ρ : Map c' c} (h : ρ.sub = .var) :
    (T.res ρ).Rt c' (.id c') t (x.res ρ) := by
  have := hT.res_right hx ρ
  rwa [h, Exp.subst_var] at this

theorem Stage.side_at {A : Ty S} {a b p : Tm S} (h : c.world.Has a A)
    (hp : c.world.Has p (.id A a b)) (e : Bool) :
    ((c.path h).side e).comp (c.at h hp) = (Stage.at c.sq h hp).comp (c.side e) :=
  Map.ext (World.Hom.comp_id _).symm rfl

theorem Code.Rt.has_var {T : Code c} {t : Tm S} {ρ : Map c' c} {x : Value c'}
    (h : (T.res ρ).Rt c' (.id c') t x) (e : ρ.sub = .var) : c'.world.Has t T.ty := by
  have := h.has
  rwa [ty_res, e, Exp.subst_var, Map.subst_id] at this

theorem Stage.part_at {A : Ty S} {a b p : Tm S} (h : c.world.Has a A)
    (hp : c.world.Has p (.id A a b)) {K : Type} [Nonempty K] (i : K → c.corners) :
    ((c.path h).part i).comp (Stage.at (c.on K) h hp) = (c.at h hp).comp (c.part i) :=
  Map.ext (World.Hom.comp_id _).symm rfl

theorem Code.Rt.cast {T T' : Code c} {t : Tm S} {x : Value c} (h : T'.Rt c (.id c) t x)
    (e : T = T') : T.Rt c (.id c) t x := e ▸ h

theorem Code.Rt.cast' {T T' : Code c} {t : Tm S} {x x' : Value c} (h : T'.Rt c (.id c) t x)
    (e' : x' = x) (e : T = T') : T.Rt c (.id c) t x' := e ▸ e' ▸ h

theorem Code.res_pr_at {A : Ty S} {a b p : Tm S} (h : c.world.Has a A)
    (hp : c.world.Has p (.id A a b)) (T : Code (c.path h)) :
    (T.res (c.path h).pr).res (Stage.at c.sq h hp) = T.res ((c.at h hp).comp c.pr) :=
  (res_res T _ _).trans (congrArg T.res (Map.ext (World.Hom.comp_id _).symm rfl))

theorem Stage.sub_side (e : Bool) : (c.side e).sub = (.var : Nat → Tm S) := rfl

theorem Stage.sub_pr : c.pr.sub = (.var : Nat → Tm S) := rfl

theorem Stage.sub_id : (Map.id c).sub = (.var : Nat → Tm S) := rfl

theorem Stage.sub_part {K : Type} [Nonempty K] (i : K → c.corners) :
    (c.part i).sub = (.var : Nat → Tm S) := rfl

namespace Code

theorem moved_iff {T : Code c} {a b q : Tm S} {x y : Value c} :
    Moved T.Rt T.ty (.id c) a b q x y ↔ T.Mv a b q x y := by
  constructor
  · rintro ⟨h, hq, Y, κ, hY, hκ, s, e, st, rfl⟩
    exact ⟨h, hq, Y, κ, ⟨(rt_res_id _ _).2 hY, (rt_res_id _ _).2 hκ, s, e, st⟩, rfl⟩
  · rintro ⟨h, hq, Y, κ, H, rfl⟩
    exact ⟨h, hq, Y, κ, (rt_res_id _ _).1 H.right, (rt_res_id _ _).1 H.cyl, H.start, H.end, H.std,
      rfl⟩

/-- The right values of a path. -/
theorem right_id {A : Code c} {a b q : Tm S} {x y z : Value c} :
    (Code.id A a b x y).Rt c (.id c) q z ↔ c.world.Has q (.id A.ty a b) ∧ ∃ z', z = .path z' ∧
      (A.res c.pr).Rt c.sq (.id _) b z' ∧ z'.res (c.side true) = y ∧
        A.Mv a b q x (z'.res (c.side false)) := by
  simp only [Rt, rt_res_id, Map.id_comp, Map.subst_id, Value.res_id, moved_iff]

/-- The right values of a pair. -/
theorem right_sig {A : Code c} {B₀ : Ty S} {B} {t : Tm S} {x : Value c} :
    (Code.sig A B₀ B).Rt c (.id c) t x ↔ c.world.Has t (.sig A.ty B₀) ∧ ∃ y z, x = .pair y z ∧
      A.Rt c (.id c) (.fst t) y ∧ (B c (.id c) (.fst t) y).Rt c (.id c) (.snd t) z := by
  have hl : lift (Map.id c).sub = (.var : Nat → Tm S) := by funext i; cases i <;> rfl
  simp only [Rt, Map.subst_id, hl, Exp.subst_var]

/-- The code of the second component, after restriction. -/
theorem Good.snd_res {A : Code c} {B₀ : Ty S} {B} (h : (Code.sig A B₀ B).Good) {t : Tm S}
    {x : Value c} (hx : A.Rt c (.id c) t x) (ρ : Map c' c) :
    B c' (ρ.comp (.id c')) (t.subst ρ.sub) (x.res ρ) = (B c (.id c) t x).res ρ := by
  rw [Map.comp_id]; exact (h.2 _ _ _ _ hx).2.2 _ ρ

/-- The right values of a pair, for a restricted code. -/
theorem Good.right_sig_res {A : Code c} {B₀ : Ty S} {B} (_ : (Code.sig A B₀ B).Good)
    (ρ : Map c' c) {t : Tm S} {x : Value c'} : ((Code.sig A B₀ B).res ρ).Rt c' (.id c') t x ↔
      c'.world.Has t ((Exp.sig A.ty B₀).subst ρ.sub) ∧ ∃ y z, x = .pair y z ∧
        (A.res ρ).Rt c' (.id c') (.fst t) y ∧ (B c' ρ (.fst t) y).Rt c' (.id c') (.snd t) z := by
  rw [Code.res, right_sig, ty_res]; simp only [Map.comp_id]; rfl

end Code

section Mono

variable {A : Ty S} {a b p u : Tm S}

theorem IsLift.res {h : c.world.Has a A} {hp : c.world.Has p (.id A a b)} {T : Code (c.path h)}
    {Q : Code c.sq} {x : Value c} {Y : Value (c.path h)} {κ : Value c.sq} (hT : T.Good)
    (hQ : Q.Good) (H : IsLift h hp T Q u x Y κ) (ρ : Map c' c) :
    IsLift (h.sub ρ.map) (hp.sub' ρ.map) (T.res (Stage.over h ρ)) (Q.res ρ.sq)
      (u.subst (lift (lift ρ.sub))) (x.res ρ) (Y.res (Stage.over h ρ)) (κ.res ρ.sq) where
  right := by
    have := hT.res_right H.right (Stage.over h ρ)
    rwa [Stage.over_sub] at this
  cyl := by
    have := hQ.res_right H.cyl ρ.sq
    rwa [show (u.subst (inst₂ b p)).subst ρ.sq.sub = _ from Tm.subst_inst₂ u b p ρ.sub] at this
  start := by
    rw [Value.res_res, Stage.side_comp, ← Value.res_res, H.start, Value.res_res, Value.res_res,
      Stage.over_at]
  «end» := by rw [Value.res_res, Stage.side_comp, ← Value.res_res, H.end]
  std := H.std.res ρ

theorem Code.Mv.res {T : Code c} (hT : T.Good) {q : Tm S} {x y : Value c} (H : T.Mv a b q x y)
    (ρ : Map c' c) : (T.res ρ).Mv (a.subst ρ.sub) (b.subst ρ.sub) (q.subst ρ.sub) (x.res ρ)
      (y.res ρ) := by
  rw [← moved_iff] at H ⊢
  have := H.mono hT.mono ρ
  rw [Map.id_comp] at this
  rw [ty_res, rt_res, Moved.comp, Map.comp_id]; exact this

end Mono

/-! ## The size of a code -/

/-- The number of type formers in a type, without those in its terms. -/
def Exp.rank : {k : Kind} → Exp S k → Nat
  | _, .sig A B => A.rank + B.rank + 1
  | _, .id A _ _ => A.rank + 1
  | _, _ => 0

theorem Exp.rank_subst {k : Kind} (t : Exp S k) : ∀ σ : Nat → Tm S, (t.subst σ).rank = t.rank := by
  induction t <;> intro σ <;> simp_all only [Exp.subst, Exp.rank]

/-! ## The properties -/

/-- A value is right if its two parts over a cover are right. -/
def Code.Glue (T : Code c) : Prop := ∀ {U U' W : Type} [Nonempty U] [Nonempty U']
  {i : U → c.corners} {j : U' → c.corners} {a : W → U} {b : W → U'}, CornerCover i j a b →
    ∀ {t : Tm S} {y : Value c}, (T.res (c.part i)).Rt _ (.id _) t (y.res (c.part i)) →
      (T.res (c.part j)).Rt _ (.id _) t (y.res (c.part j)) → T.Rt c (.id c) t y

/-- A right value on one side of a code over two copies of the corners extends to both. -/
def Code.Ext (T : Code c.sq) : Prop := ∀ (e : Bool) {t : Tm S} {x : Value c},
  (T.res (c.side e)).Rt c (.id c) t x →
    ∃ y, T.Rt _ (.id _) t y ∧ y.res (c.side e) = x ∧ StdExt x y

section Path

variable {A : Ty S} {a b p : Tm S}

/-- A value of the end of a path lifts if it lifts at each corner. -/
def Code.Full (h : c.world.Has a A) (hp : c.world.Has p (.id A a b)) (T : Code (c.path h)) : Prop :=
  ∀ {u : Tm S} {x : Value c} {L : c.corners → Value ((c.path h).on Unit)},
    (T.res (c.at h hp)).Rt c (.id c) (u.subst (inst₂ b p)) x →
    (∀ k, (T.res ((c.path h).part fun _ : Unit => k)).Rt _ (.id _) u (L k)) →
    (∀ k, (L k).res ((c.on Unit).at h hp) = x.res (c.part fun _ => k)) →
      ∃ Y, T.Rt _ (.id _) u Y ∧ Y.res (c.at h hp) = x ∧
        ∀ k, Y.res ((c.path h).part fun _ : Unit => k) = L k

/-- A value of the end of a path lifts. -/
def Code.Lift (h : c.world.Has a A) (hp : c.world.Has p (.id A a b)) (T : Code (c.path h)) : Prop :=
  ∀ {u : Tm S} {x : Value c}, (c.path h).world.Has u T.ty →
    (T.res (c.at h hp)).Rt c (.id c) (u.subst (inst₂ b p)) x →
      ∃ Y κ, IsLift h hp T (T.atEnd hp) u x Y κ

/-- There is at most one lift. -/
def Code.Unique (h : c.world.Has a A) (hp : c.world.Has p (.id A a b)) (T : Code (c.path h)) :
    Prop :=
  ∀ {Q : Code c.sq}, Q.Good → T.res (c.at h hp) = Q.res (c.side false) →
    ∀ {u : Tm S} {x : Value c} {Y Y' : Value (c.path h)} {κ κ' : Value c.sq},
      IsLift h hp T Q u x Y κ → IsLift h hp T Q u x Y' κ' → Y = Y' ∧ κ = κ'

end Path

/-- The statements of this file, for all good codes of rank below `n`. -/
structure Below (S : Families.{u} X.graph) (n : Nat) : Prop where
  glue : ∀ {c : Stage S} {T : Code c}, T.Good → T.ty.rank < n → T.Glue
  ext : ∀ {c : Stage S} {T : Code c.sq}, T.Good → T.ty.rank < n → T.Ext
  full : ∀ {c : Stage S} {A : Ty S} {a b p : Tm S} (h : c.world.Has a A)
    (hp : c.world.Has p (.id A a b)) {T : Code (c.path h)}, T.Good → T.ty.rank < n → T.Full h hp
  lift : ∀ {c : Stage S} {A : Ty S} {a b p : Tm S} (h : c.world.Has a A)
    (hp : c.world.Has p (.id A a b)) {T : Code (c.path h)}, T.Good → T.ty.rank < n → T.Lift h hp
  unique : ∀ {c : Stage S} {A : Ty S} {a b p : Tm S} (h : c.world.Has a A)
    (hp : c.world.Has p (.id A a b)) {T : Code (c.path h)}, T.Good → T.ty.rank < n →
      T.Unique h hp

/-! ## Moved values -/

variable {n : Nat}

theorem Code.back_at (T : Code c) {A : Ty S} {a b p : Tm S} (h : c.world.Has a A)
    (hp : c.world.Has p (.id A a b)) : (T.res (c.back h)).res (c.at h hp) = T := by
  rw [res_res, Stage.back_at, res_id]

theorem Code.pr_side (T : Code c) (e : Bool) : (T.res c.pr).res (c.side e) = T := by
  rw [res_res, Stage.pr_side, res_id]

theorem Code.rank_res (T : Code c) (ρ : Map c' c) : (T.res ρ).ty.rank = T.ty.rank := by
  rw [ty_res, Exp.rank_subst]

namespace Below

variable (N : Below S n) {T : Code c} {a b q t : Tm S} {x y y' : Value c}
include N

theorem mv_exists (hT : T.Good) (hn : T.ty.rank < n) (hq : c.world.Has q (.id T.ty a b))
    (hx : T.Rt c (.id c) a x) : ∃ y, T.Mv a b q x y ∧ T.Rt c (.id c) b y := by
  have h : c.world.Has a T.ty := hq.regular.2.id_inv.2.1
  have hu : (c.world.path h).Has (.var 1) (T.res (c.back h)).ty := by
    rw [Code.ty_res]
    have := World.Hom.end_ok h
    rwa [← World.Hom.subst_back _ h] at this
  obtain ⟨Y, κ, H⟩ := N.lift h (.refl h.regular.2 h) (hT.res (c.back h))
    (by rwa [Code.rank_res]) (u := .var 1) (x := x) hu (by rw [Code.back_at]; exact hx)
  have e : (T.res (c.back h)).atEnd (.refl h.regular.2 h) = T.res c.pr := by
    rw [Code.atEnd, ← Code.res_res, Code.back_at]
  rw [e] at H
  refine ⟨_, ⟨h, hq, Y, κ, H, rfl⟩, ?_⟩
  have := (hT.res (c.back h)).res_right H.right (c.at h hq)
  rwa [Code.back_at] at this

theorem mv_unique (hT : T.Good) (hn : T.ty.rank < n) (H : T.Mv a b q x y) (H' : T.Mv a b q x y') :
    y = y' := by
  obtain ⟨h, hq, Y, κ, H, rfl⟩ := H
  obtain ⟨_, _, Y', κ', H', rfl⟩ := H'
  rw [(N.unique h _ (hT.res (c.back h)) (by rwa [Code.rank_res]) (hT.res c.pr)
    (by rw [Code.back_at, Code.pr_side]) H H').1]

end Below

theorem Value.res_dots_side (e : Bool) (D : Dots c.world (c.corners × Bool)) :
    (Value.dots D : Value c.sq).res (c.side e) = (.dots (D.along fun k => (k, e)) : Value c) :=
  congrArg (fun D : Dots c.world (c.corners × Bool) =>
    (.dots (D.along fun k => (k, e)) : Value c)) D.res_id

/-- The two ends of three corners. -/
def Three.ends (K : Type) (x : K × Bool) : K × Three := (x.1, if x.2 then .far else .mid)

theorem StdValue.change {A : Ty S} {a b p : Tm S} {h : c.world.Has a A}
    {hp : c.world.Has p (.id A a b)} {x : Value c} {e : Value c.sq} (E : StdExt x e) :
    ∀ {u : Tm S} {Y : Value (c.path h)} {κ : Value c.sq} {G : Value (c.on (c.corners × Three))},
      StdValue h hp u (e.res (c.side false)) Y κ →
      G.res ((c.on (c.corners × Three)).part (Prod.map _root_.id Three.one)) = κ →
      G.res ((c.on (c.corners × Three)).part (Prod.map _root_.id (Three.two false))) = e →
      StdValue h hp u x Y (G.res ((c.on (c.corners × Three)).part (Three.ends c.corners))) := by
  induction E with
  | star =>
      intro u Y κ G H g g'
      cases H
      cases G <;> first | exact .star _ | cases g
  | path z z' =>
      intro u Y κ G H g g'
      cases H
      cases G <;> first | exact .path _ _ _ _ | cases g
  | dots D =>
      intro u Y κ G H g g'
      have e₀ := Value.res_dots_side (c := c) false (D.along Prod.fst)
      have H' : StdValue h hp u (.dots D) Y κ := e₀ ▸ H
      clear H
      cases H' with | @dots _ _ Y κ H =>
      cases G with
      | dots G =>
          rw [Value.res_dots_part] at g g'
          have g := Value.dots.inj g
          have g' := Value.dots.inj g'
          have eG : G = κ.along (fun x => (x.1, match x.2 with | .mid => false | _ => true)) := by
            refine (cover_three (K := c.corners) false).dots_ext (g.trans ?_) (g'.trans ?_)
            · refine Eq.trans κ.along_id.symm (congrArg (Dots.along · κ) (funext ?_))
              rintro ⟨k, _ | _⟩ <;> rfl
            · refine (congrArg (Dots.along Prod.fst) H.end.symm).trans
                (congrArg (Dots.along · κ) (funext ?_))
              rintro ⟨k, _ | _⟩ <;> rfl
          have : (fun x : c.corners × Three => (x.1, match x.2 with | .mid => false | _ => true)) ∘
              Three.ends c.corners = _root_.id := by
            funext ⟨k, x⟩; cases x <;> rfl
          have e : (Value.dots G).res ((c.on (c.corners × Three)).part (Three.ends c.corners)) =
              (.dots κ : Value c.sq) :=
            (Value.res_dots_part _ _).trans (congrArg Value.dots
              ((congrArg _ eG).trans (congrArg (Dots.along · κ) this)))
          exact e.symm ▸ .dots H
      | _ => cases g
  | pair _ _ ih ih' =>
      intro u Y κ G H g g'
      cases H with | pair H H' =>
      cases G with
      | pair G G' =>
          exact .pair (ih H (Value.pair.inj g).1 (Value.pair.inj g').1)
            (ih' H' (Value.pair.inj g).2 (Value.pair.inj g').2)
      | _ => cases g

/-! ## Gluing -/


theorem Code.part_pr (T : Code c) {K : Type} [Nonempty K] (i : K → c.corners) :
    (T.res (c.part i)).res (c.on K).pr = (T.res c.pr).res (c.sq.part (Prod.map i _root_.id)) := by
  rw [res_res, res_res]; rfl

theorem Code.res_id_sub (T : Code c) {ρ : Map c' c} (h : ρ.sub = .var) :
    (T.res ρ).ty = T.ty := by rw [ty_res, h, Exp.subst_var]

namespace Below

variable (N : Below S n)
include N

theorem glue_step {T : Code c} (hT : T.Good) (hn : T.ty.rank ≤ n) : T.Glue := by
  intro U U' W _ _ i j a b C t y H H'
  cases T with
  | base =>
      obtain ⟨D, e, rfl⟩ := H
      cases y with
      | dots E =>
          rw [Value.res_dots_part] at e
          cases e
          exact ⟨E, rfl, rfl⟩
      | _ => cases e
  | fam F a =>
      obtain ⟨h, e⟩ := H
      cases y with
      | star =>
          refine ⟨?_, rfl⟩
          simpa only [Stage.sub_id, Stage.sub_part, Exp.subst_var] using h
      | _ => cases e
  | sig A B₀ B =>
      rw [hT.right_sig_res] at H H'
      obtain ⟨h, y₁, y₂, e, H₁, H₂⟩ := H
      obtain ⟨h', y₁', y₂', e', H₁', H₂'⟩ := H'
      cases y with
      | pair z₁ z₂ =>
          obtain ⟨rfl, rfl⟩ := Value.pair.inj e
          obtain ⟨rfl, rfl⟩ := Value.pair.inj e'
          simp only [Code.ty, Exp.rank] at hn
          have hz := N.glue hT.1 (by omega) C H₁ H₁'
          obtain ⟨g, et, -⟩ := hT.2 _ _ _ _ hz
          refine Code.right_sig.2 ⟨?_, _, _, rfl, hz, ?_⟩
          · rwa [Stage.sub_part, Exp.subst_var] at h
          · refine N.glue g ?_ C ?_ ?_
            · rw [et, Exp.rank_subst]; omega
            · rw [← hT.snd_res hz, Map.comp_id]
              rwa [Stage.sub_part, Exp.subst_var]
            · rw [← hT.snd_res hz, Map.comp_id]
              rwa [Stage.sub_part, Exp.subst_var]
      | _ => cases e
  | id A a b x y' =>
      rw [Code.res, Code.right_id] at H H'
      obtain ⟨h, z, e, H₁, H₂, H₃⟩ := H
      obtain ⟨-, z', e', H₁', H₂', H₃'⟩ := H'
      simp only [Code.ty, Exp.rank] at hn
      have hA : A.ty.rank < n := by omega
      cases y with
      | path y =>
          obtain rfl := Value.path.inj e
          obtain rfl := Value.path.inj e'
          simp only [Code.ty_res, Stage.sub_part, Exp.subst_var] at h H₁ H₁' H₃ H₃'
          obtain ⟨m, hm, -⟩ := N.mv_exists hT.1 hA h hT.2.1
          have hi := hm.res hT.1 (c.part i)
          have hj := hm.res hT.1 (c.part j)
          simp only [Stage.sub_part, Exp.subst_var] at hi hj
          have ei := N.mv_unique (hT.1.res _) (by rwa [Code.rank_res]) H₃ hi
          have ej := N.mv_unique (hT.1.res _) (by rwa [Code.rank_res]) H₃' hj
          rw [Value.res_res, Stage.side_comp, ← Value.res_res] at ei ej H₂ H₂'
          refine Code.right_id.2 ⟨h, _, rfl, ?_, Value.cover_ext _ C H₂ H₂', ?_⟩
          · refine N.glue (hT.1.res c.pr) (by rwa [Code.rank_res]) (C.prod Bool) ?_ ?_
            · rw [Code.part_pr] at H₁; exact H₁
            · rw [Code.part_pr] at H₁'; exact H₁'
          · rw [Value.cover_ext _ C ei ej]; exact hm
      | _ => cases e

/-- **Three sides of a square can be filled with a right value.** -/
theorem box {T : Code c.sq.sq} (hT : T.Good) (hn : T.ty.rank < n) (e : Bool) {t : Tm S}
    {z v w : Value c.sq} (hz : (T.res (c.first e)).Rt _ (.id _) t z)
    (hv : (T.res (c.sq.side false)).Rt _ (.id _) t v)
    (hw : (T.res (c.sq.side true)).Rt _ (.id _) t w)
    (ev : z.res (c.side false) = v.res (c.side e)) (ew : z.res (c.side true) = w.res (c.side e)) :
    ∃ Z, T.Rt _ (.id _) t Z ∧ Z.res (c.first e) = z ∧ Z.res (c.sq.side false) = v ∧
      Z.res (c.sq.side true) = w := by
  obtain ⟨G, g, g'⟩ := Value.glue (c := c.on (c.corners × Three)) (cover_three (K := c.corners) e)
    (x := z) (y := w) ew
  have e₁ := c.corner_one e
  have e₂ := c.corner_two e
  have hG : (T.res (c.corner e)).Rt _ (.id _) t G := by
    refine N.glue (hT.res _) (by rwa [Code.rank_res]) (cover_three (K := c.corners) e) ?_ ?_
    · rw [Code.res_res, g]; exact e₁ ▸ hz
    · rw [Code.res_res, g']; exact e₂ ▸ hw
  have em : G.res ((c.on (c.corners × Three)).part fun k => (k, Three.mid)) = v.res (c.side e) := by
    have := congrArg (fun x : Value c.sq => x.res (c.side false)) g
    exact ((Value.res_res G _ _).symm.trans this).trans ev
  obtain ⟨Z, h, h'⟩ := Value.glue (c := c.sq.sq) (cover_square (K := c.corners) e) (x := G)
    (y := v) em
  refine ⟨Z, ?_, ?_, h', ?_⟩
  · refine N.glue hT hn (cover_square (K := c.corners) e) ?_ ?_
    · rw [h]; exact hG
    · rw [h']; exact hv
  · exact (congrArg Z.res e₁).symm.trans ((Value.res_res Z _ _).symm.trans
      ((congrArg (Value.res · _) h).trans g))
  · exact (congrArg Z.res e₂).symm.trans ((Value.res_res Z _ _).symm.trans
      ((congrArg (Value.res · _) h).trans g'))

theorem ext_step {T : Code c.sq} (hT : T.Good) (hn : T.ty.rank ≤ n) : T.Ext := by
  intro e t x H
  cases T with
  | base =>
      obtain ⟨D, rfl, hD⟩ := H
      exact ⟨_, ⟨D.along Prod.fst, rfl, hD⟩, Value.res_dots_side (c := c) e (D.along Prod.fst),
        .dots D⟩
  | fam F a =>
      obtain ⟨h, rfl⟩ := H
      refine ⟨.star, ⟨?_, rfl⟩, rfl, .star⟩
      simp only [Stage.sub_id, Stage.sub_side, Exp.subst_var] at h ⊢
      exact h
  | sig A B₀ B =>
      rw [hT.right_sig_res] at H
      obtain ⟨h, x₁, x₂, rfl, H₁, H₂⟩ := H
      simp only [Code.ty, Exp.rank] at hn
      obtain ⟨y₁, r₁, rfl, s₁⟩ := N.ext hT.1 (by omega) e H₁
      obtain ⟨g, et, -⟩ := hT.2 _ _ _ _ r₁
      have := hT.snd_res r₁ (c.side e)
      rw [Map.comp_id, Stage.sub_side, Exp.subst_var] at this
      rw [this] at H₂
      obtain ⟨y₂, r₂, rfl, s₂⟩ := N.ext g (by rw [et, Exp.rank_subst]; omega) e H₂
      refine ⟨_, Code.right_sig.2 ⟨?_, _, _, rfl, r₁, r₂⟩, rfl, .pair s₁ s₂⟩
      rwa [Stage.sub_side, Exp.subst_var] at h
  | id A a b v w =>
      rw [Code.res, Code.right_id] at H
      obtain ⟨h, z, rfl, H₁, H₂, H₃⟩ := H
      simp only [Code.ty, Exp.rank] at hn
      have hA : A.ty.rank < n := by omega
      simp only [Code.ty_res, Stage.sub_side, Exp.subst_var] at h H₁ H₃
      obtain ⟨m, hm, rm⟩ := N.mv_exists hT.1 hA h hT.2.1
      have hi := hm.res hT.1 (c.side e)
      simp only [Stage.sub_side, Exp.subst_var] at hi
      have ei := N.mv_unique (hT.1.res _) (by rwa [Code.rank_res]) H₃ hi
      obtain ⟨Z, r, e₁, e₂, e₃⟩ := N.box (hT.1.res c.sq.pr) (by rwa [Code.rank_res]) e (t := b)
        (z := z) (v := m) (w := w)
        (by rw [Code.res_res] at H₁ ⊢; exact H₁) (by rw [Code.pr_side]; exact rm)
        (by rw [Code.pr_side]; exact hT.2.2) ei H₂
      exact ⟨.path Z, Code.right_id.2 ⟨h, Z, rfl, r, e₃, e₂ ▸ hm⟩, congrArg Value.path e₁,
        .path _ _⟩

/-! ### Values over a path -/

section Path

variable {A₀ : Ty S} {a₀ b₀ p : Tm S} (h₀ : c.world.Has a₀ A₀) (hp : c.world.Has p (.id A₀ a₀ b₀))

/-- Two right values of a path are equal if their restrictions to an end are. -/
theorem path_unique {A : Code (c.path h₀)} {a b u : Tm S} {v w Y Y' : Value (c.path h₀)}
    (hT : (Code.id A a b v w).Good) (hA : A.ty.rank < n) (H : (Code.id A a b v w).Rt _ (.id _) u Y)
    (H' : (Code.id A a b v w).Rt _ (.id _) u Y') (e : Y.res (c.at h₀ hp) = Y'.res (c.at h₀ hp)) :
    Y = Y' := by
  obtain ⟨h, z, rfl, H₁, H₂, H₃⟩ := Code.right_id.1 H
  obtain ⟨-, z', rfl, H₁', H₂', H₃'⟩ := Code.right_id.1 H'
  have e₂ : z.res ((c.path h₀).side false) = z'.res ((c.path h₀).side false) :=
    N.mv_unique hT.1 hA H₃ H₃'
  refine congrArg Value.path (Value.lift_ext (c := c.sq) h₀ hp (Value.path.inj e) ?_)
  rintro ⟨k, _ | _⟩
  · have := congrArg (fun x => x.res ((c.path h₀).part fun _ : Unit => k)) e₂
    exact (Value.res_res z _ _).symm.trans (this.trans (Value.res_res z' _ _))
  · have := congrArg (fun x => x.res ((c.path h₀).part fun _ : Unit => k)) (H₂.trans H₂'.symm)
    exact (Value.res_res z _ _).symm.trans (this.trans (Value.res_res z' _ _))

/-- A right value of a path lifts. -/
theorem path_exists {A : Code (c.path h₀)} {a b u : Tm S} {v w : Value (c.path h₀)} {x : Value c}
    (hT : (Code.id A a b v w).Good) (hA : A.ty.rank < n)
    (h : (c.path h₀).world.Has u (.id A.ty a b))
    (H : ((Code.id A a b v w).res (c.at h₀ hp)).Rt c (.id c) (u.subst (inst₂ b₀ p)) x) :
    ∃ Y, (Code.id A a b v w).Rt _ (.id _) u Y ∧ Y.res (c.at h₀ hp) = x := by
  rw [Code.res, Code.right_id] at H
  obtain ⟨-, z, rfl, H₁, H₂, H₃⟩ := H
  obtain ⟨m, hm, rm⟩ := N.mv_exists hT.1 hA h hT.2.1
  have em := N.mv_unique (hT.1.res _) (by rwa [Code.rank_res]) H₃ (hm.res hT.1 (c.at h₀ hp))
  let L : c.sq.corners → Value ((c.sq.path h₀).on Unit) := fun x =>
    bif x.2 then w.res ((c.path h₀).part fun _ => x.1) else m.res ((c.path h₀).part fun _ => x.1)
  have r : ∀ {y : Value (c.path h₀)}, A.Rt _ (.id _) b y → ∀ k : c.corners,
      (A.res ((c.path h₀).part fun _ : Unit => k)).Rt _ (.id _) b
        (y.res ((c.path h₀).part fun _ : Unit => k)) := fun hy k =>
    hT.1.res_var hy rfl
  obtain ⟨Z, rZ, e, e'⟩ : ∃ Z, (A.res (c.path h₀).pr).Rt _ (.id _) b Z ∧
      Z.res (Stage.at c.sq h₀ hp) = z ∧
        ∀ x, Z.res ((c.sq.path h₀).part fun _ : Unit => x) = L x := by
    refine N.full (c := c.sq) h₀ hp (T := A.res (c.path h₀).pr) (hT.1.res _)
      ((Code.rank_res _ _).trans_lt hA) ?_ ?_ ?_
    · rw [Code.res_res] at H₁; exact H₁.cast (Code.res_pr_at h₀ hp A)
    · rintro ⟨k, _ | _⟩
      · exact (r rm k).cast (Code.res_res A _ _)
      · exact (r hT.2.2 k).cast (Code.res_res A _ _)
    · rintro ⟨k, _ | _⟩
      · have := congrArg (fun x => x.res (c.part fun _ : Unit => k)) em
        exact (Value.res_res m _ _).trans ((congrArg m.res (Stage.part_at h₀ hp fun _ => k)).trans
          (((Value.res_res m _ _).symm.trans this.symm).trans
            (Value.res_res z _ _)))
      · have := congrArg (fun x => x.res (c.part fun _ : Unit => k)) H₂
        exact (Value.res_res w _ _).trans ((congrArg w.res (Stage.part_at h₀ hp fun _ => k)).trans
          (((Value.res_res w _ _).symm.trans this.symm).trans
            (Value.res_res z _ _)))
  refine ⟨.path Z, Code.right_id.2 ⟨h, Z, rfl, rZ, ?_, ?_⟩, congrArg Value.path e⟩
  · refine Value.lift_ext h₀ hp ?_ fun k => ?_
    · refine (Value.res_res Z _ _).trans (Eq.trans ?_ H₂)
      rw [← e]
      exact (congrArg Z.res (Stage.side_at h₀ hp _)).trans (Value.res_res Z _ _).symm
    · exact (Value.res_res Z _ _).trans (e' (k, true))
  · convert hm using 1
    refine Value.lift_ext h₀ hp ?_ fun k => ?_
    · refine (Value.res_res Z _ _).trans (Eq.trans ?_ em)
      rw [← e]
      exact (congrArg Z.res (Stage.side_at h₀ hp _)).trans (Value.res_res Z _ _).symm
    · exact (Value.res_res Z _ _).trans (e' (k, false))

theorem full_step {T : Code (c.path h₀)} (hT : T.Good) (hn : T.ty.rank ≤ n) : T.Full h₀ hp := by
  intro u x L H HL e
  obtain ⟨k₀⟩ := c.ne
  cases T with
  | base =>
      obtain ⟨D, rfl, hD⟩ := H
      choose E eE pE using HL
      obtain ⟨F, eF, eF'⟩ := Dots.lift_dots (.at h₀ hp) D E
        (fun k => Subtype.ext ((pE k).trans (pE _).symm)) fun k => by
          have := e k
          rw [eE k, Value.res_dots_part] at this
          exact Value.dots.inj this
      refine ⟨.dots F, ⟨F, rfl, ?_⟩, congrArg Value.dots eF, fun k => ?_⟩
      · exact (congrArg (fun D => D.pt.1) (eF' k₀)).trans (pE k₀)
      · rw [eE k, ← eF' k]; exact Value.res_dots_part _ _
  | fam F a =>
      obtain ⟨h, rfl⟩ := H
      refine ⟨.star, ⟨?_, rfl⟩, rfl, fun k => (HL k).2.symm⟩
      rw [Map.subst_id]; exact (HL k₀).has_var rfl
  | sig A B₀ B =>
      rw [hT.right_sig_res] at H
      obtain ⟨h, x₁, x₂, rfl, H₁, H₂⟩ := H
      simp only [Code.ty, Exp.rank] at hn
      have HL' := fun k => (hT.right_sig_res _).1 (HL k)
      choose hL L₁ L₂ eL R₁ R₂ using HL'
      obtain ⟨Y₁, r₁, e₁, e₁'⟩ := N.full h₀ hp hT.1 (by omega) (u := .fst u)
        (x := x₁) (L := L₁) H₁ R₁ fun k => by
        have := e k; rw [eL k] at this; exact (Value.pair.inj this).1
      obtain ⟨g, et, -⟩ := hT.2 _ _ _ _ r₁
      have n₁ := hT.snd_res r₁ (c.at h₀ hp)
      rw [Map.comp_id, e₁] at n₁
      have n₂ := fun k => hT.snd_res r₁ ((c.path h₀).part fun _ : Unit => k)
      obtain ⟨Y₂, r₂, e₂, e₂'⟩ := N.full h₀ hp g (by rw [et, Exp.rank_subst]; omega) (u := .snd u)
        (x := x₂) (L := L₂) (H₂.cast n₁.symm) (fun k => (R₂ k).cast (by
          rw [← n₂ k, e₁' k, Map.comp_id, Stage.sub_part, Exp.subst_var])) fun k => by
        have := e k; rw [eL k] at this; exact (Value.pair.inj this).2
      exact ⟨.pair Y₁ Y₂, Code.right_sig.2 ⟨(HL k₀).has_var rfl, _, _, rfl, r₁, r₂⟩,
        congrArg₂ _ e₁ e₂, fun k => (congrArg₂ Value.pair (e₁' k) (e₂' k)).trans (eL k).symm⟩
  | id A a b v w =>
      simp only [Code.ty, Exp.rank] at hn
      have hA : A.ty.rank < n := by omega
      have h : (c.path h₀).world.Has u (.id A.ty a b) := (HL k₀).has_var rfl
      obtain ⟨Y, r, eY⟩ := N.path_exists h₀ hp hT hA h H
      refine ⟨Y, r, eY, fun k => ?_⟩
      have r' := hT.res_var r (ρ := (c.path h₀).part fun _ : Unit => k) rfl
      refine N.path_unique (c := c.on Unit) h₀ hp (hT.res _) ((Code.rank_res _ _).trans_lt hA)
        r' (HL k) ?_
      refine Eq.trans ?_ (e k).symm
      rw [← eY]
      exact (Value.res_res Y _ _).trans ((congrArg Y.res (Stage.part_at h₀ hp _)).trans
        (Value.res_res Y _ _).symm)

theorem unique_step {T : Code (c.path h₀)} (hT : T.Good) (hn : T.ty.rank ≤ n) : T.Unique h₀ hp := by
  intro Q hQ eQ u x Y Y' κ κ' H H'
  cases T with
  | base =>
      obtain ⟨D, rfl, hD⟩ := H.right
      obtain ⟨D', rfl, hD'⟩ := H'.right
      have s := H.std
      have s' := H'.std
      cases s with | dots s =>
      cases s' with | dots s' =>
      exact ⟨congrArg _ (s.unique s').1, congrArg _ (s.unique s').2⟩
  | fam F a =>
      obtain ⟨-, rfl⟩ := H.right
      obtain ⟨-, rfl⟩ := H'.right
      have s := H.std
      have s' := H'.std
      cases s
      cases s'
      exact ⟨rfl, rfl⟩
  | sig A B₀ B =>
      cases Q with
      | sig A' B₀' B' =>
          simp only [Code.ty, Exp.rank] at hn
          simp only [Code.res, Code.sig.injEq] at eQ
          obtain ⟨e₁, -, e₂⟩ := eQ
          obtain ⟨r, c₀, s, e, d⟩ := H
          obtain ⟨r', c₀', s', e', d'⟩ := H'
          obtain ⟨h, Y₁, Y₂, rfl, r₁, r₂⟩ := Code.right_sig.1 r
          obtain ⟨-, Y₁', Y₂', rfl, r₁', r₂'⟩ := Code.right_sig.1 r'
          obtain ⟨hκ, κ₁, κ₂, rfl, k₁, k₂⟩ := Code.right_sig.1 c₀
          obtain ⟨-, κ₁', κ₂', rfl, k₁', k₂'⟩ := Code.right_sig.1 c₀'
          cases d with | @pair _ x₁ x₂ _ _ _ _ d₁ d₂ =>
          cases d' with | pair d₁' d₂' =>
          obtain ⟨rfl, rfl⟩ := N.unique h₀ hp hT.1 (by omega) hQ.1 e₁ (u := .fst u)
            ⟨r₁, k₁, (Value.pair.inj s).1, (Value.pair.inj e).1, d₁⟩
            ⟨r₁', k₁', (Value.pair.inj s').1, (Value.pair.inj e').1, d₁'⟩
          obtain ⟨g, et, -⟩ := hT.2 _ _ _ _ r₁
          obtain ⟨g', et', -⟩ := hQ.2 _ _ _ _ k₁
          have n₁ := hT.snd_res r₁ (c.at h₀ hp)
          have n₂ := hQ.snd_res k₁ (c.side false)
          rw [Map.comp_id] at n₁ n₂
          have e₃ := (Value.pair.inj s).1
          have ee : (B _ (.id _) (.fst u) Y₁).res (c.at h₀ hp) =
              (B' _ (.id _) (.fst (u.subst (inst₂ b₀ p))) κ₁).res (c.side false) := by
            rw [← n₁, ← n₂, e₃, Stage.sub_side, Exp.subst_var]
            have := congrFun (congrFun (congrFun (congrFun e₂ c) (.id c))
              (.fst (u.subst (inst₂ b₀ p)))) (Y₁.res (c.at h₀ hp))
            rw [Map.comp_id, Map.comp_id] at this
            exact this
          obtain ⟨rfl, rfl⟩ := N.unique h₀ hp g (by rw [et, Exp.rank_subst]; omega) g' ee
            (u := .snd u) ⟨r₂, k₂, (Value.pair.inj s).2, (Value.pair.inj e).2, d₂⟩
            ⟨r₂', k₂', (Value.pair.inj s').2, (Value.pair.inj e').2, d₂'⟩
          exact ⟨rfl, rfl⟩
      | _ => cases eQ
  | id A a b v w =>
      cases Q with
      | id A' a' b' v' w' =>
          simp only [Code.ty, Exp.rank] at hn
          have hA : A.ty.rank < n := by omega
          simp only [Code.res, Code.id.injEq] at eQ
          have hA' : A'.ty.rank < n := by
            have := congrArg (fun T : Code c => T.ty.rank) eQ.1
            simp only [Code.rank_res] at this; omega
          have hκ : κ = κ' := by
            obtain ⟨hκ, μ, rfl, k₁, k₂, k₃⟩ := Code.right_id.1 H.cyl
            obtain ⟨-, μ', rfl, k₁', k₂', k₃'⟩ := Code.right_id.1 H'.cyl
            exact congrArg Value.path (Value.box_ext true
              (Value.path.inj (H.end.trans H'.end.symm)) (N.mv_unique hQ.1 hA' k₃ k₃')
              (k₂.trans k₂'.symm))
          exact ⟨N.path_unique h₀ hp hT hA H.right H'.right
            (H.start.symm.trans ((congrArg (Value.res · (c.side false)) hκ).trans H'.start)), hκ⟩
      | _ => cases eQ

theorem lift_step {T : Code (c.path h₀)} (hT : T.Good) (hn : T.ty.rank ≤ n) : T.Lift h₀ hp := by
  intro u x hu H
  cases T with
  | base =>
      obtain ⟨D, rfl, hD⟩ := H
      obtain ⟨Y, κ, s⟩ := StdLift.exists (hp := hp) hu D hD
      exact ⟨.dots Y, .dots κ, ⟨Y, rfl, s.pt_lift⟩, ⟨κ, rfl, s.pt_cyl⟩,
        (Value.res_dots_side _ _).trans (congrArg _ s.start),
        (Value.res_dots_side _ _).trans (congrArg _ s.end), .dots s⟩
  | fam F a =>
      obtain rfl := H.2
      exact ⟨.star, .star, ⟨by rw [Map.subst_id]; exact hu, rfl⟩,
        ((hT.res _).res_var H rfl).cast (Code.res_res _ _ _).symm, rfl, rfl, .star _⟩
  | sig A B₀ B =>
      obtain ⟨h, x₁, x₂, rfl, H₁, H₂⟩ := (hT.right_sig_res _).1 H
      simp only [Code.ty, Exp.rank] at hn
      obtain ⟨hA, hB⟩ := hu.regular.2.sig_inv
      obtain ⟨Y₁, κ₁, I₁⟩ := N.lift h₀ hp hT.1 (by omega) (u := .fst u) (x := x₁)
        (.fst hA hB hu) H₁
      -- the code of the second component, over the path and between the two ends
      obtain ⟨g, et, -⟩ := hT.2 _ _ _ _ I₁.right
      have n₁ := hT.snd_res I₁.right (c.at h₀ hp)
      obtain ⟨g', et', n'⟩ := hT.2 _ _ _ _ ((Code.rt_res_id _ _).1 I₁.cyl)
      have n₂ := n' _ (c.side true)
      have n₃ := n' _ (c.side false)
      rw [Map.assoc, Stage.pr_side, Map.comp_id, Stage.sub_side, Exp.subst_var] at n₂ n₃
      rw [I₁.end] at n₂
      rw [I₁.start] at n₃
      rw [Map.comp_id] at n₁
      -- move the second component back, and lift it from there
      obtain ⟨e, r, rfl, E⟩ := N.ext g' (by rw [et', Exp.rank_subst]; omega) true (x := x₂)
        (H₂.cast n₂.symm)
      obtain ⟨Y₂, κ₂, I₂⟩ := N.lift h₀ hp g (by rw [et, Exp.rank_subst]; omega) (u := .snd u)
        (x := e.res (c.side false)) (by rw [et]; exact .snd hA hB hu)
        ((g'.res_var r (ρ := c.side false) rfl).cast (n₁.symm.trans n₃))
      -- compose the two connections
      obtain ⟨G, g₁, g₂⟩ := Value.glue (c := c.on (c.corners × Three))
        (cover_three (K := c.corners) false) (x := κ₂) (y := e) I₂.end
      let col : c.corners × Three → c.sq.corners := fun x => (x.1, match x.2 with
        | .far => true
        | _ => false)
      have G₁ := N.glue (g'.res (c.sq.part col)) (by rw [Code.rank_res, et', Exp.rank_subst]; omega)
        (cover_three (K := c.corners) false) (y := G) (t := .snd (u.subst (inst₂ b₀ p)))
        (I₂.cyl.cast' g₁ ?_) (r.cast' g₂ ?_)
      · have G₂ := (g'.res (c.sq.part col)).res_var G₁
          (ρ := (c.on (c.corners × Three)).part (Three.ends c.corners)) rfl
        refine ⟨.pair Y₁ Y₂, .pair κ₁ (G.res ((c.on (c.corners × Three)).part
          (Three.ends c.corners))), Code.right_sig.2 ⟨hu, _, _, rfl, I₁.right, I₂.right⟩,
          (hT.right_sig_res _).2 ⟨?_, _, _, rfl, I₁.cyl, G₂.cast ?_⟩, congrArg₂ _ I₁.start ?_,
          congrArg₂ _ I₁.end ?_, .pair I₁.std (.change E I₂.std g₁ g₂)⟩
        · exact ((hT.right_sig_res _).1 (((hT.res (c.at h₀ hp)).res_var H (ρ := c.pr) rfl).cast
            (Code.res_res _ _ _).symm)).1
        · refine Eq.symm ((Code.res_res _ _ _).trans (Eq.trans (congrArg _ (?_ : _ = .id c.sq))
            (Code.res_id _)))
          refine Map.ext rfl (funext ?_)
          rintro ⟨k, _ | _⟩ <;> rfl
        · exact (Value.res_res G _ _).trans ((Value.res_res G ((c.on (c.corners × Three)).part
            (Prod.map _root_.id Three.one)) (c.side false)).symm.trans
              ((congrArg (fun x : Value c.sq => x.res (c.side false)) g₁).trans I₂.start))
        · exact (Value.res_res G _ _).trans ((Value.res_res G ((c.on (c.corners × Three)).part
            (Prod.map _root_.id (Three.two false))) (c.side true)).symm.trans
              (congrArg (fun x : Value c.sq => x.res (c.side true)) g₂))
      · refine Eq.symm (((Code.res_res _ _ _).symm.trans
          (congrArg (fun T : Code c => T.res c.pr) (n₁.symm.trans n₃))).trans ?_)
        refine (Code.res_res _ (c.side false) c.pr).trans (Eq.trans (congrArg _ ?_)
          (Code.res_res _ (c.sq.part col) _).symm)
        refine Map.ext rfl (funext ?_)
        rintro ⟨k, _ | _⟩ <;> rfl
      · refine (Code.res_res _ _ _).trans (Eq.trans (congrArg _ (?_ : _ = .id c.sq))
          (Code.res_id _))
        refine Map.ext rfl (funext ?_)
        rintro ⟨k, _ | _⟩ <;> rfl
  | id A a b v w =>
      simp only [Code.ty, Exp.rank] at hn
      have hA : A.ty.rank < n := by omega
      obtain ⟨Y, r, rfl⟩ := N.path_exists h₀ hp hT hA hu H
      refine ⟨Y, (Y.res (c.at h₀ hp)).res c.pr, r, ?_, ?_, ?_, ?_⟩
      · exact ((hT.res _).res_var H rfl).cast (Code.res_res _ _ _).symm
      · rw [Value.res_res, Stage.pr_side, Value.res_id]
      · rw [Value.res_res, Stage.pr_side, Value.res_id]
      · obtain ⟨-, z, rfl, -⟩ := Code.right_id.1 r
        exact .path _ _ _ _

end Path

end Below

/-- The statements hold for all good codes. -/
theorem below (S : Families.{u} X.graph) : ∀ n, Below S n
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 =>
      have N := below S n
      ⟨fun g h => N.glue_step g (Nat.le_of_lt_succ h),
        fun g h => N.ext_step g (Nat.le_of_lt_succ h),
        fun h₀ hp _ g h => N.full_step h₀ hp g (Nat.le_of_lt_succ h),
        fun h₀ hp _ g h => N.lift_step h₀ hp g (Nat.le_of_lt_succ h),
        fun h₀ hp _ g h => N.unique_step h₀ hp g (Nat.le_of_lt_succ h)⟩

/-! ## The theorems -/

namespace Code.Good

variable {T : Code c}

/-- **A value is right if its two parts over a cover are right.** -/
theorem glue (hT : T.Good) : T.Glue := (below S _).glue hT (Nat.lt_succ_self _)

/-- **A right value moves along every path that ends at another term of the same type.** -/
theorem mv_exists (hT : T.Good) {a b q : Tm S} {x : Value c} (hq : c.world.Has q (.id T.ty a b))
    (hx : T.Rt c (.id c) a x) : ∃ y, T.Mv a b q x y ∧ T.Rt c (.id c) b y :=
  (below S _).mv_exists hT (Nat.lt_succ_self _) hq hx

/-- **The moved value is unique.** -/
theorem mv_unique (hT : T.Good) {a b q : Tm S} {x y y' : Value c} (H : T.Mv a b q x y)
    (H' : T.Mv a b q x y') : y = y' :=
  (below S _).mv_unique hT (Nat.lt_succ_self _) H H'

/-- **Three sides of a square can be filled with a right value.** -/
theorem box {T : Code c.sq.sq} (hT : T.Good) (e : Bool) {t : Tm S} {z v w : Value c.sq}
    (hz : (T.res (c.first e)).Rt _ (.id _) t z) (hv : (T.res (c.sq.side false)).Rt _ (.id _) t v)
    (hw : (T.res (c.sq.side true)).Rt _ (.id _) t w)
    (ev : z.res (c.side false) = v.res (c.side e)) (ew : z.res (c.side true) = w.res (c.side e)) :
    ∃ Z, T.Rt _ (.id _) t Z ∧ Z.res (c.first e) = z ∧ Z.res (c.sq.side false) = v ∧
      Z.res (c.sq.side true) = w :=
  (below S _).box hT (Nat.lt_succ_self _) e hz hv hw ev ew

/-- **A right value on one side extends to both sides.** -/
theorem ext {T : Code c.sq} (hT : T.Good) : T.Ext := (below S _).ext hT (Nat.lt_succ_self _)

/-- **The extension is unique.** -/
theorem ext_unique {T : Code c.sq} (hT : T.Good) (e : Bool) {t : Tm S} {x : Value c}
    {y y' : Value c.sq} (H : T.Rt _ (.id _) t y) (H' : T.Rt _ (.id _) t y') (E : StdExt x y)
    (E' : StdExt x y') (h : y.res (c.side e) = y'.res (c.side e)) : y = y' := by
  generalize hn : T.ty.rank = n
  induction n using Nat.strong_induction_on generalizing T t x y y' with | _ n ih =>
  subst hn
  cases T with
  | base =>
      obtain ⟨D, rfl, -⟩ := H
      obtain ⟨D', rfl, -⟩ := H'
      cases E; cases E'; rfl
  | fam F a => exact H.2.trans H'.2.symm
  | sig A B₀ B =>
      obtain ⟨-, y₁, y₂, rfl, r₁, r₂⟩ := Code.right_sig.1 H
      obtain ⟨-, y₁', y₂', rfl, r₁', r₂'⟩ := Code.right_sig.1 H'
      cases E with | pair E₁ E₂ =>
      cases E' with | pair E₁' E₂' =>
      obtain rfl := ih _ (by simp only [Code.ty, Exp.rank]; omega) hT.1 r₁ r₁' E₁ E₁'
        (Value.pair.inj h).1 rfl
      obtain ⟨g, et, -⟩ := hT.2 _ _ _ _ r₁
      obtain rfl := ih _ (by rw [et, Exp.rank_subst]; simp only [Code.ty, Exp.rank]; omega) g r₂ r₂'
        E₂ E₂' (Value.pair.inj h).2 rfl
      rfl
  | id A a b v w =>
      obtain ⟨-, z, rfl, -, k₂, k₃⟩ := Code.right_id.1 H
      obtain ⟨-, z', rfl, -, k₂', k₃'⟩ := Code.right_id.1 H'
      exact congrArg Value.path (Value.box_ext e (Value.path.inj h) (hT.1.mv_unique k₃ k₃')
        (k₂.trans k₂'.symm))

section Path

variable {A : Ty S} {a b p : Tm S} (h : c.world.Has a A) (hp : c.world.Has p (.id A a b))
  {T : Code (c.path h)}

/-- **A right value at the end of a path lifts to the path.** -/
theorem lift (hT : T.Good) : T.Lift h hp := (below S _).lift h hp hT (Nat.lt_succ_self _)

/-- **The lift is unique.** -/
theorem lift_unique (hT : T.Good) : T.Unique h hp :=
  (below S _).unique h hp hT (Nat.lt_succ_self _)

/-- **A right value at the end of a path lifts, with given lifts at single corners.** -/
theorem full (hT : T.Good) : T.Full h hp := (below S _).full h hp hT (Nat.lt_succ_self _)

end Path

end Code.Good

end ComputationalPaths.DependentPath
