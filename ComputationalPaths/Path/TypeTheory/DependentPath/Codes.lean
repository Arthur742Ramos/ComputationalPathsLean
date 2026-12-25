/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.DotLift

/-!
# Values and codes of types

A *stage* is a world with a type of corners.  Every type has values at every stage.

* A value of a point of the base is data of it at all corners (`Dots`).
* A value of a pair is a pair of values, and a point of a family has no data.
* A value of a path `q` from `a` to `b` is a value of `b` with twice as many corners.  It goes
  from the value of `a`, moved along `q`, to the value of `b`.  This one definition covers paths,
  paths between paths and so on.

The type of a term is not always a part of the term, but to move a value one has to know its type.
So the types get *codes*, which are data too.

* `Stage`, `Stage.Map`: stages and their maps.
* `Value c`, `Value.res`: the raw values at a stage, and their restriction.
* `Code c`, `Code.res`: the codes of types at a stage, and their restriction.
* `Code.Rt T ρ t x`: `x` is a right value of the term `t`, for the restriction of `T` along `ρ`.
* `Code.Good`: the parts of the code fit together.
* `Code.Good.mono`: right values are stable under restriction.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph}

/-! ## Stages -/

/-- A world with a nonempty type of corners. -/
structure Stage (S : Families.{u} X.graph) where
  /-- The world. -/
  world : World S X.rel
  /-- The corners. -/
  corners : Type
  /-- There is a corner. -/
  ne : Nonempty corners

namespace Stage

attribute [instance] Stage.ne

/-- A map of stages. -/
@[ext] structure Map (c' c : Stage S) where
  /-- The map of worlds. -/
  map : World.Hom c'.world c.world
  /-- The function between the corners. -/
  fn : c'.corners → c.corners

variable {c c' c'' c''' : Stage S}

/-- A term over a map of stages. -/
abbrev Map.sub (ρ : Map c' c) : Nat → Tm S := ρ.map.sub

namespace Map

/-- The identity. -/
def id (c : Stage S) : Map c c := ⟨.id _, _root_.id⟩

/-- The composite of two maps of stages. -/
def comp (ρ : Map c' c) (τ : Map c'' c') : Map c'' c := ⟨ρ.map.comp τ.map, ρ.fn ∘ τ.fn⟩

theorem comp_id (ρ : Map c' c) : ρ.comp (.id c') = ρ := Map.ext (World.Hom.comp_id _) rfl

theorem id_comp (ρ : Map c' c) : (Map.id c).comp ρ = ρ := rfl

theorem assoc (ρ : Map c' c) (τ : Map c'' c') (υ : Map c''' c'') :
    (ρ.comp τ).comp υ = ρ.comp (τ.comp υ) := Map.ext (World.Hom.assoc _ _ _) rfl

theorem subst_comp {k : Kind} (t : Exp S k) (ρ : Map c' c) (τ : Map c'' c') :
    t.subst (ρ.comp τ).sub = (t.subst ρ.sub).subst τ.sub := World.Hom.subst_comp _ _ _

theorem subst_id {k : Kind} (t : Exp S k) : t.subst (Map.id c).sub = t := Exp.subst_var _

end Map

/-- Two copies of each corner, the start and the end of an arrow. -/
def sq (c : Stage S) : Stage S := ⟨c.world, c.corners × Bool, inferInstance⟩

/-- A map of stages on both copies. -/
def Map.sq (ρ : Map c' c) : Map c'.sq c.sq := ⟨ρ.map, Prod.map ρ.fn _root_.id⟩

/-- One of the two copies: the start for `false`, the end for `true`. -/
def side (c : Stage S) (e : Bool) : Map c c.sq := ⟨.id _, fun k => (k, e)⟩

/-- Forget which copy a corner is in. -/
def pr (c : Stage S) : Map c.sq c := ⟨.id _, Prod.fst⟩

theorem sq_id : (Map.id c).sq = .id c.sq := rfl

theorem sq_comp (ρ : Map c' c) (τ : Map c'' c') : (ρ.comp τ).sq = ρ.sq.comp τ.sq := rfl

theorem side_comp (ρ : Map c' c) (e : Bool) : ρ.sq.comp (c'.side e) = (c.side e).comp ρ :=
  Map.ext (World.Hom.comp_id _) rfl

theorem pr_comp (ρ : Map c' c) : c.pr.comp ρ.sq = ρ.comp c'.pr :=
  Map.ext (World.Hom.comp_id _).symm rfl

theorem pr_side (e : Bool) : c.pr.comp (c.side e) = .id c := rfl

/-! ### One more end and path -/

variable {A : Ty S} {a b p : Tm S}

/-- The stage with one more end and one more path from `a` to it. -/
def path (c : Stage S) (h : c.world.Has a A) : Stage S := ⟨c.world.path h, c.corners, c.ne⟩

/-- The map that fills in `b` and `p`. -/
def «at» (c : Stage S) (h : c.world.Has a A) (hp : c.world.Has p (.id A a b)) :
    Map c (c.path h) := ⟨.at h hp, _root_.id⟩

/-- The map that fills in `a` and `refl a`. -/
def base (c : Stage S) (h : c.world.Has a A) : Map c (c.path h) := c.at h (.refl h.regular.2 h)

/-- Forget the end and the path. -/
def back (c : Stage S) (h : c.world.Has a A) : Map (c.path h) c := ⟨.back h, _root_.id⟩

/-- A map of stages, with the new end and path sent to the new end and path. -/
def over (h : c.world.Has a A) (ρ : Map c' c) : Map (c'.path (h.sub ρ.map)) (c.path h) :=
  ⟨.over h ρ.map (h.sub ρ.map) rfl rfl, ρ.fn⟩

theorem over_sub (h : c.world.Has a A) (ρ : Map c' c) : (over h ρ).sub = lift (lift ρ.sub) :=
  World.Hom.over_sub h ρ.map _ rfl rfl

theorem over_at (h : c.world.Has a A) (hp : c.world.Has p (.id A a b)) (ρ : Map c' c) :
    (over h ρ).comp (c'.at (h.sub ρ.map) (hp.sub' ρ.map)) = (c.at h hp).comp ρ :=
  Map.ext (World.Hom.over_at_eq h ρ.map _ rfl rfl hp (hp.sub' ρ.map) rfl rfl) rfl

theorem over_base (h : c.world.Has a A) (ρ : Map c' c) :
    (over h ρ).comp (c'.base (h.sub ρ.map)) = (c.base h).comp ρ :=
  Map.ext (World.Hom.over_base_eq h ρ.map _ rfl rfl) rfl

theorem back_over (h : c.world.Has a A) (ρ : Map c' c) :
    (c.back h).comp (over h ρ) = ρ.comp (c'.back (h.sub ρ.map)) := rfl

theorem back_at (h : c.world.Has a A) (hp : c.world.Has p (.id A a b)) :
    (c.back h).comp (c.at h hp) = .id c := rfl

theorem back_base (h : c.world.Has a A) : (c.back h).comp (c.base h) = .id c := rfl

end Stage

open Stage (Map)

variable {c c' c'' : Stage S}

/-! ## Values -/

/-- The raw values at a stage. -/
inductive Value : Stage S → Type (max u 1)
  /-- The value of a point of a family. -/
  | star {c : Stage S} : Value c
  /-- A value of a point of the base. -/
  | dots {c : Stage S} (D : Dots c.world c.corners) : Value c
  /-- A value of a pair. -/
  | pair {c : Stage S} (x y : Value c) : Value c
  /-- A value of a path. -/
  | path {c : Stage S} (z : Value c.sq) : Value c

namespace Value

/-- Restriction of values. -/
noncomputable def res : {c : Stage S} → Value c → {c' : Stage S} → Map c' c → Value c'
  | _, star, _, _ => star
  | _, dots D, _, ρ => dots ((D.res ρ.map).along ρ.fn)
  | _, pair x y, _, ρ => pair (x.res ρ) (y.res ρ)
  | _, path z, _, ρ => path (z.res ρ.sq)

theorem res_id (x : Value c) : x.res (.id c) = x := by
  induction x with
  | star => rfl
  | dots D => exact congrArg dots D.res_id
  | pair x y ih ih' => exact congrArg₂ pair ih ih'
  | path z ih => exact congrArg path ih

theorem res_res (x : Value c) : ∀ {c' c'' : Stage S} (ρ : Map c' c) (τ : Map c'' c'),
    (x.res ρ).res τ = x.res (ρ.comp τ) := by
  induction x with
  | star => intros; rfl
  | dots D =>
      intro c' c'' ρ τ
      exact congrArg (fun D => dots (Dots.along (ρ.fn ∘ τ.fn) D)) (D.res_res ρ.map τ.map)
  | pair x y ih ih' => intro c' c'' ρ τ; exact congrArg₂ pair (ih _ _) (ih' _ _)
  | path z ih => intro c' c'' ρ τ; exact congrArg path (ih _ _)

/-- The first component. -/
def fst : Value c → Value c
  | pair x _ => x
  | _ => star

/-- The second component. -/
def snd : Value c → Value c
  | pair _ y => y
  | _ => star

theorem res_fst (ρ : Map c' c) (x : Value c) : x.fst.res ρ = (x.res ρ).fst := by cases x <;> rfl

theorem res_snd (ρ : Map c' c) (x : Value c) : x.snd.res ρ = (x.res ρ).snd := by cases x <;> rfl

end Value

/-! ## Lifts along a path -/

section Lifts

variable {A : Ty S} {a b p u : Tm S}

/-- In the value `Y` over `Δ.path a` and the value `κ`, all data come from the formula for the lift
of `x`.  For values of paths there is no condition, because their lifts are unique. -/
inductive StdValue (h : c.world.Has a A) (hp : c.world.Has p (.id A a b)) :
    Tm S → Value c → Value (c.path h) → Value c.sq → Prop
  | star (u : Tm S) : StdValue h hp u .star .star .star
  | path (u : Tm S) (z : Value c.sq) (Z : Value (c.path h).sq) (κ : Value c.sq.sq) :
      StdValue h hp u (.path z) (.path Z) (.path κ)
  | dots {u : Tm S} {D : Dots c.world c.corners} {Y : Dots (c.world.path h) c.corners}
      {κ : Dots c.world (c.corners × Bool)} (H : StdLift h hp u D Y κ) :
      StdValue h hp u (.dots D) (.dots Y) (.dots κ)
  | pair {u : Tm S} {x y : Value c} {Y Z : Value (c.path h)} {κ μ : Value c.sq}
      (H : StdValue h hp (.fst u) x Y κ) (H' : StdValue h hp (.snd u) y Z μ) :
      StdValue h hp u (.pair x y) (.pair Y Z) (.pair κ μ)

theorem StdValue.res {h : c.world.Has a A} {hp : c.world.Has p (.id A a b)} {x : Value c}
    {Y : Value (c.path h)} {κ : Value c.sq} (H : StdValue h hp u x Y κ) (ρ : Map c' c) :
    StdValue (h.sub ρ.map) (hp.sub' ρ.map) (u.subst (lift (lift ρ.sub))) (x.res ρ)
      (Y.res (Stage.over h ρ)) (κ.res ρ.sq) := by
  induction H with
  | star => exact .star _
  | path => exact .path _ _ _ _
  | dots H => exact .dots ((H.res ρ.map).along ρ.fn)
  | pair _ _ ih ih' => exact .pair ih ih'

end Lifts

/-! ## Codes -/

/-- The codes of types at a stage. -/
inductive Code : Stage S → Type (max u 1)
  /-- The code of the base. -/
  | base {c : Stage S} : Code c
  /-- The code of a family at a point. -/
  | fam {c : Stage S} (F : S.Sym) (a : Tm S) : Code c
  /-- The code of a type of pairs.  The code of the second component depends on the first
  component and its value, at all stages over `c`.  Its type is `B₀`, with one more variable. -/
  | sig {c : Stage S} (A : Code c) (B₀ : Ty S)
      (B : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Code c') : Code c
  /-- The code of the paths from `a` to `b`, which have the values `x` and `y`. -/
  | id {c : Stage S} (A : Code c) (a b : Tm S) (x y : Value c) : Code c

/-- The value `y` of `b` comes from the value `x` of `a` by moving it along the path `q`: it is
the end of the lift of `x` to the path variable.  `P` says which values are right. -/
def Moved (P : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Prop) (T : Ty S) (ρ : Map c' c)
    (a b q : Tm S) (x y : Value c') : Prop :=
  ∃ (h : c'.world.Has a T) (hq : c'.world.Has q (.id T a b)) (Y : Value (c'.path h))
    (κ : Value c'.sq), P _ (ρ.comp (c'.back h)) (.var 1) Y ∧ P _ (ρ.comp c'.pr) a κ ∧
      κ.res (c'.side false) = Y.res (c'.base h) ∧ κ.res (c'.side true) = x ∧
      StdValue h (.refl h.regular.2 h) (.var 1) x Y κ ∧ Y.res (c'.at h hq) = y

theorem Moved.comp (P : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Prop) (T : Ty S)
    (ρ : Map c' c) (τ : Map c'' c') : Moved (fun c₁ υ t x => P c₁ (ρ.comp υ) t x) T τ =
      Moved P T (ρ.comp τ) := by
  funext a b q x y; simp only [Moved, Map.assoc]

namespace Code

/-- The type of a code. -/
def ty : {c : Stage S} → Code c → Ty S
  | _, base => .base
  | _, fam F a => .fam F a
  | _, sig A B₀ _ => .sig A.ty B₀
  | _, id A a b _ _ => .id A.ty a b

/-- Restriction of codes. -/
noncomputable def res : {c : Stage S} → Code c → {c' : Stage S} → Map c' c → Code c'
  | _, base, _, _ => base
  | _, fam F a, _, ρ => fam F (a.subst ρ.sub)
  | _, sig A B₀ B, _, ρ => sig (A.res ρ) (B₀.subst (lift ρ.sub)) fun c'' τ => B c'' (ρ.comp τ)
  | _, id A a b x y, _, ρ => id (A.res ρ) (a.subst ρ.sub) (b.subst ρ.sub) (x.res ρ) (y.res ρ)

/-- `x` is a right value of the term `t`, for the restriction of the code along `ρ`. -/
def Rt : {c : Stage S} → Code c → ∀ c' : Stage S, Map c' c → Tm S → Value c' → Prop
  | _, base, c', _, t, x => ∃ D : Dots c'.world c'.corners, x = .dots D ∧ D.pt.1 = t
  | _, fam F a, c', ρ, t, x => c'.world.Has t (.fam F (a.subst ρ.sub)) ∧ x = .star
  | _, sig A B₀ B, c', ρ, t, x =>
      c'.world.Has t (.sig (A.ty.subst ρ.sub) (B₀.subst (lift ρ.sub))) ∧ ∃ y z, x = .pair y z ∧
        A.Rt c' ρ (.fst t) y ∧ (B c' ρ (.fst t) y).Rt c' (.id c') (.snd t) z
  | _, id A a b x y, c', ρ, q, z =>
      c'.world.Has q (.id (A.ty.subst ρ.sub) (a.subst ρ.sub) (b.subst ρ.sub)) ∧ ∃ z', z = .path z' ∧
        A.Rt c'.sq (ρ.comp c'.pr) (b.subst ρ.sub) z' ∧ z'.res (c'.side true) = y.res ρ ∧
        Moved A.Rt (A.ty.subst ρ.sub) ρ (a.subst ρ.sub) (b.subst ρ.sub) q (x.res ρ)
          (z'.res (c'.side false))

/-- The parts of a code fit together: the code of the second component commutes with restriction,
and the ends of a path have right values. -/
def Good : {c : Stage S} → Code c → Prop
  | _, base => True
  | _, fam _ _ => True
  | c, sig A B₀ B => A.Good ∧ ∀ (c' : Stage S) (ρ : Map c' c) (t : Tm S) (x : Value c'),
      A.Rt c' ρ t x → (B c' ρ t x).Good ∧ (B c' ρ t x).ty = B₀.subst (cons t ρ.sub) ∧
        ∀ (c'' : Stage S) (τ : Map c'' c'),
          B c'' (ρ.comp τ) (t.subst τ.sub) (x.res τ) = (B c' ρ t x).res τ
  | c, id A a b x y => A.Good ∧ A.Rt c (.id c) a x ∧ A.Rt c (.id c) b y

theorem ty_res (T : Code c) : ∀ {c' : Stage S} (ρ : Map c' c), (T.res ρ).ty = T.ty.subst ρ.sub := by
  induction T with
  | base => intros; rfl
  | fam => intros; rfl
  | sig A B₀ B ih => intro c' ρ; exact congrArg (Exp.sig · _) (ih ρ)
  | id A a b x y ih => intro c' ρ; exact congrArg (Exp.id · _ _) (ih ρ)

theorem res_id (T : Code c) : T.res (.id c) = T := by
  have hl : lift (S := S) .var = .var := by funext i; cases i <;> rfl
  induction T with
  | base => rfl
  | fam F a => exact congrArg _ (Exp.subst_var _)
  | sig A B₀ B ih =>
      simp only [res, ih]
      exact congrArg (fun B' => sig A B' B) ((congrArg B₀.subst hl).trans (Exp.subst_var _))
  | id A a b x y ih => simp only [res, ih, Map.subst_id, Value.res_id]

theorem res_res (T : Code c) : ∀ {c' c'' : Stage S} (ρ : Map c' c) (τ : Map c'' c'),
    (T.res ρ).res τ = T.res (ρ.comp τ) := by
  induction T with
  | base => intros; rfl
  | fam F a => intro c' c'' ρ τ; exact congrArg _ (Map.subst_comp _ _ _).symm
  | sig A B₀ B ih =>
      intro c' c'' ρ τ
      simp only [res, ih, Exp.subst_subst, Exp.lift_subst]
      congr 1
      funext c₁ υ; rw [Map.assoc]
  | id A a b x y ih =>
      intro c' c'' ρ τ; simp only [res, ih, Map.subst_comp, Value.res_res]

/-- The right values for a restricted code. -/
theorem rt_res (T : Code c) : ∀ {c' : Stage S} (ρ : Map c' c),
    (T.res ρ).Rt = fun c'' τ t x => T.Rt c'' (ρ.comp τ) t x := by
  induction T with
  | base => intros; rfl
  | fam F a =>
      intro c' ρ; funext c'' τ t x; simp only [res, Rt, Map.subst_comp]
  | sig A B₀ B ih =>
      intro c' ρ; funext c'' τ t x
      simp only [res, Rt, ih, ty_res, Map.subst_comp, Exp.subst_subst B₀, Exp.lift_subst]; rfl
  | id A a b x y ih =>
      intro c' ρ; funext c'' τ t z
      simp only [res, Rt, ih, ty_res, Value.res_res]
      rw [Map.subst_comp A.ty, Map.subst_comp a, Map.subst_comp b, Moved.comp, Map.assoc]

theorem rt_res_id (T : Code c) (ρ : Map c' c) {t : Tm S} {x : Value c'} :
    (T.res ρ).Rt c' (.id c') t x ↔ T.Rt c' ρ t x := by
  rw [rt_res]; dsimp only; rw [Map.comp_id]

/-- A right value has a typed term. -/
theorem Rt.has {T : Code c} {ρ : Map c' c} {t : Tm S} {x : Value c'} (H : T.Rt c' ρ t x) :
    c'.world.Has t (T.ty.subst ρ.sub) := by
  cases T with
  | base => obtain ⟨D, _, rfl⟩ := H; exact D.pt.2
  | fam => exact H.1
  | sig => exact H.1
  | id => exact H.1

end Code

theorem Moved.mono {P : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Prop}
    (hP : ∀ {c' c'' : Stage S} {ρ : Map c' c} {t : Tm S} {x : Value c'}, P c' ρ t x →
      ∀ τ : Map c'' c', P c'' (ρ.comp τ) (t.subst τ.sub) (x.res τ)) {T : Ty S} {ρ : Map c' c}
    {a b q : Tm S} {x y : Value c'} (H : Moved P T ρ a b q x y) (τ : Map c'' c') :
    Moved P (T.subst τ.sub) (ρ.comp τ) (a.subst τ.sub) (b.subst τ.sub) (q.subst τ.sub) (x.res τ)
      (y.res τ) := by
  obtain ⟨h, hq, Y, κ, hY, hκ, e, rfl, s, rfl⟩ := H
  refine ⟨h.sub τ.map, hq.sub' τ.map, Y.res (Stage.over h τ), κ.res τ.sq, ?_, ?_, ?_, ?_, s.res τ,
    ?_⟩
  · have := hP hY (Stage.over h τ)
    rw [Map.assoc, Stage.back_over, ← Map.assoc, Stage.over_sub] at this
    exact this
  · have := hP hκ τ.sq
    rw [Map.assoc, Stage.pr_comp, ← Map.assoc] at this
    exact this
  · rw [Value.res_res, Value.res_res, Stage.side_comp, Stage.over_base, ← Value.res_res, e,
      Value.res_res]
  · rw [Value.res_res, Value.res_res, Stage.side_comp]
  · rw [Value.res_res, Value.res_res, Stage.over_at]

namespace Code

/-- **Right values are stable under restriction.** -/
theorem Good.mono {T : Code c} (hT : T.Good) : ∀ {c' c'' : Stage S} {ρ : Map c' c} {t : Tm S}
    {x : Value c'}, T.Rt c' ρ t x → ∀ τ : Map c'' c',
      T.Rt c'' (ρ.comp τ) (t.subst τ.sub) (x.res τ) := by
  induction T with
  | base => rintro c' c'' ρ t _ ⟨D, rfl, rfl⟩ τ; exact ⟨_, rfl, rfl⟩
  | fam F a =>
      rintro c' c'' ρ t _ ⟨ht, rfl⟩ τ
      exact ⟨by rw [Map.subst_comp]; exact ht.sub τ.map, rfl⟩
  | sig A B₀ B ih ih' =>
      rintro c' c'' ρ t _ ⟨ht, y, z, rfl, hy, hz⟩ τ
      obtain ⟨g, _, n⟩ := hT.2 _ _ _ _ hy
      refine ⟨?_, _, _, rfl, ih hT.1 hy τ, ?_⟩
      · have := ht.sub τ.map
        simp only [Exp.subst, Exp.subst_subst, Exp.lift_subst] at this
        exact this
      · have := ih' _ _ _ _ g hz τ
        change (B c'' (ρ.comp τ) ((Exp.fst t).subst τ.sub) (y.res τ)).Rt _ _ _ _
        rw [n _ τ, rt_res_id]; exact this
  | id A a b x y ih =>
      rintro c' c'' ρ q _ ⟨hq, z, rfl, hz, e, m⟩ τ
      refine ⟨by simp only [Map.subst_comp]; exact hq.sub τ.map, _, rfl, ?_, ?_, ?_⟩
      · have := ih hT.1 hz τ.sq
        rw [Map.assoc, Stage.pr_comp, ← Map.assoc] at this
        rw [Map.subst_comp]; exact this
      · rw [Value.res_res, Stage.side_comp, ← Value.res_res, e, Value.res_res]
      · have := Moved.mono (ih hT.1) m τ
        rw [Value.res_res x, Value.res_res z, ← Stage.side_comp, ← Value.res_res z] at this
        simp only [Map.subst_comp]; exact this

theorem Good.res {T : Code c} (hT : T.Good) : ∀ {c' : Stage S} (ρ : Map c' c), (T.res ρ).Good := by
  induction T with
  | base => intros; trivial
  | fam => intros; trivial
  | sig A B₀ B ih ih' =>
      intro c' ρ
      refine ⟨ih hT.1 ρ, fun c'' τ t x hx => ?_⟩
      rw [rt_res] at hx
      obtain ⟨g, e, n⟩ := hT.2 _ _ _ _ hx
      refine ⟨g, e.trans ?_, fun c''' υ => ?_⟩
      · rw [Exp.subst_subst]
        refine Exp.subst_congr _ ?_
        rintro (_ | i)
        · rfl
        · change _ = (ρ.sub i).wk.subst _
          exact (Exp.subst_ren (ρ.sub i) Nat.succ (cons t τ.sub)).symm
      · have := n _ υ
        rw [Map.assoc] at this; exact this
  | id A a b x y ih =>
      intro c' ρ
      refine ⟨ih hT.1 ρ, ?_, ?_⟩
      · rw [rt_res_id]; exact hT.1.mono hT.2.1 ρ
      · rw [rt_res_id]; exact hT.1.mono hT.2.2 ρ

end Code

end ComputationalPaths.DependentPath
