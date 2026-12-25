/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.BackFormula
import ComputationalPaths.Path.TypeTheory.DependentPath.StageValues

/-!
# What a type says about values

A type says two things about values, at all later stages: which values are right for a term
(`Rel.rt`), and which lifts along a path are given by the formula (`Rel.std`).  Here is the formula
for functions, for two such relations: one for the arguments, and one for the results, which depends
on the argument.

A value `x` of the function `f` at the end `(b, p)` of a path lifts as follows.  An argument `v` at
another end is lifted along the path back from it (`V`), and from there along the path (`W`).  At
`(b, p)` this gives an argument of `x`.  The result goes the same way back, by four moves.

* `Rel`, `Rel.Lift`, `Rel.Mv`: the two relations, lifts, and moved values.
* `PathMove`, `TurnMove`: move a value along a path, and to the other side of a link.
  `PathLink`, `TurnLink`: the same for a link between two values.
* `Frame`, `Route`: the terms and the values of the way of an argument.
* `Lifted`, `Linked`: the graph of the lift of a function, and of its link to the function.
* `lifted_over`, `linked_over`: both commute with maps of stages.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c₁ c₂ c' c'' : Stage S}

/-- What a type at the stage `c` says about values at later stages. -/
@[ext] structure Rel (c : Stage S) where
  /-- The value is right for the term. -/
  rt : ∀ c' : Stage S, Map c' c → Tm S → Value c' → Prop
  /-- The lift of a value along a path, and its link to the value, are given by the formula. -/
  std : ∀ (c' : Stage S) {A : Ty S} {a b p : Tm S} (h : c'.world.Has a A)
    (_ : c'.world.Has p (.id A a b)), Map (c'.path h) c → Tm S → Value c' → Value (c'.path h) →
      Value c'.sq → Prop

/-- Relations for the results of a function, which depend on the argument. -/
abbrev Fam (c : Stage S) := ∀ c' : Stage S, Map c' c → Tm S → Value c' → Rel c'

namespace Rel

/-- Restriction. -/
def res (P : Rel c) (ρ : Map c' c) : Rel c' :=
  ⟨fun c'' τ => P.rt c'' (ρ.comp τ), fun c'' _ _ _ _ h hp τ => P.std c'' h hp (ρ.comp τ)⟩

theorem res_id (P : Rel c) : P.res (.id c) = P := rfl

theorem res_res (P : Rel c) (ρ : Map c' c) (τ : Map c'' c') :
    (P.res ρ).res τ = P.res (ρ.comp τ) := by
  refine Rel.ext ?_ ?_
  · funext c₃ υ; exact congrArg (P.rt c₃) (Map.assoc ρ τ υ).symm
  · funext c₃ _ _ _ _ h hp υ; exact congrArg (P.std c₃ h hp) (Map.assoc ρ τ υ).symm

section Lifts

variable {A : Ty S} {a b p u : Tm S}

/-- `Y` is a lift of the value `x` of `u[b, p]` to a value of `u` over `Δ.path a`, for `T`, and `κ`
goes from the end of `Y` to `x`, for `Q`. -/
structure Lift (h : c.world.Has a A) (hp : c.world.Has p (.id A a b)) (T : Rel (c.path h))
    (Q : Rel c.sq) (u : Tm S) (x : Value c) (Y : Value (c.path h)) (κ : Value c.sq) : Prop where
  /-- The lift is right. -/
  right : T.rt _ (.id _) u Y
  /-- The connection is right. -/
  cyl : Q.rt _ (.id _) (u.subst (inst₂ b p)) κ
  /-- The connection starts at the end of the lift. -/
  start : κ.res (c.side false) = Y.res (c.at h hp)
  /-- The connection ends at the given value. -/
  «end» : κ.res (c.side true) = x
  /-- The data come from the formula. -/
  std : T.std c h hp (.id _) u x Y κ

/-- The relation `T` at the end `(b, p)` of the path, with two copies of each corner. -/
abbrev atEnd {h : c.world.Has a A} (T : Rel (c.path h)) (hp : c.world.Has p (.id A a b)) :
    Rel c.sq := T.res ((c.at h hp).comp c.pr)

/-- The value `y` of `b` is the value `x` of `a`, moved along the path `q`: it is the end of the
lift of `x` to the path variable. -/
def Mv (P : Rel c) (T : Ty S) (a b q : Tm S) (x y : Value c) : Prop :=
  ∃ (h : c.world.Has a T) (hq : c.world.Has q (.id T a b)) (Y : Value (c.path h))
    (κ : Value c.sq), Lift h (.refl h.regular.2 h) (P.res (c.back h)) (P.res c.pr) (.var 1) x Y κ ∧
      Y.res (c.at h hq) = y

end Lifts

/-- Right values and lifts are stable under restriction. -/
structure Stable (P : Rel c) : Prop where
  /-- Right values. -/
  rt : ∀ {c' c'' : Stage S} {ρ : Map c' c} {t : Tm S} {x : Value c'}, P.rt c' ρ t x →
    ∀ τ : Map c'' c', P.rt c'' (ρ.comp τ) (t.subst τ.sub) (x.res τ)
  /-- Lifts. -/
  std : ∀ {c' c'' : Stage S} {A : Ty S} {a b p u : Tm S} {h : c'.world.Has a A}
    {hp : c'.world.Has p (.id A a b)} {ρ : Map (c'.path h) c} {x : Value c'}
    {Y : Value (c'.path h)} {κ : Value c'.sq}, P.std c' h hp ρ u x Y κ → ∀ τ : Map c'' c',
      P.std c'' (h.sub τ.map) (hp.sub' τ.map) (ρ.comp (Stage.over h τ))
        (u.subst (lift (lift τ.sub))) (x.res τ) (Y.res (Stage.over h τ)) (κ.res τ.sq)

theorem Stable.res {P : Rel c} (H : P.Stable) (σ : Map c₁ c) : (P.res σ).Stable where
  rt h τ := by have := H.rt h τ; rw [Map.assoc] at this; exact this
  std h τ := by have := H.std h τ; rw [Map.assoc] at this; exact this

theorem Lift.res {A : Ty S} {a b p u : Tm S} {h : c.world.Has a A} {hp : c.world.Has p (.id A a b)}
    {T : Rel (c.path h)} {Q : Rel c.sq} {x : Value c} {Y : Value (c.path h)} {κ : Value c.sq}
    (hT : T.Stable) (hQ : Q.Stable) (H : Lift h hp T Q u x Y κ) (ρ : Map c' c) :
    Lift (h.sub ρ.map) (hp.sub' ρ.map) (T.res (Stage.over h ρ)) (Q.res ρ.sq)
      (u.subst (lift (lift ρ.sub))) (x.res ρ) (Y.res (Stage.over h ρ)) (κ.res ρ.sq) where
  right := by
    have := hT.rt H.right (Stage.over h ρ)
    rw [Stage.over_sub] at this
    change T.rt _ ((Stage.over h ρ).comp (.id _)) _ _
    rw [Map.comp_id]; exact this
  cyl := by
    have := hQ.rt H.cyl ρ.sq
    rw [show (u.subst (inst₂ b p)).subst ρ.sq.sub = _ from Tm.subst_inst₂ u b p ρ.sub] at this
    change Q.rt _ (ρ.sq.comp (.id _)) _ _
    rw [Map.comp_id]; exact this
  start := by
    rw [Value.res_res, Stage.side_comp, ← Value.res_res, H.start, Value.res_res, Value.res_res,
      Stage.over_at]
  «end» := by rw [Value.res_res, Stage.side_comp, ← Value.res_res, H.end]
  std := by
    have := H.std
    have := hT.std this ρ
    change T.std _ _ _ ((Stage.over h ρ).comp (.id _)) _ _ _ _
    rw [Map.comp_id]; exact this

theorem atEnd_res {A : Ty S} {a b p : Tm S} {h : c.world.Has a A} (T : Rel (c.path h))
    (hp : c.world.Has p (.id A a b)) (ρ : Map c' c) :
    (T.atEnd hp).res ρ.sq = (T.res (Stage.over h ρ)).atEnd (hp.sub' ρ.map) := by
  rw [atEnd, atEnd, res_res, res_res, Map.assoc, Stage.pr_comp, ← Map.assoc, ← Map.assoc,
    Stage.over_at]

theorem Mv.res {P : Rel c} (hP : P.Stable) {T : Ty S} {a b q : Tm S} {x y : Value c}
    (H : P.Mv T a b q x y) (ρ : Map c' c) : (P.res ρ).Mv (T.subst ρ.sub) (a.subst ρ.sub)
      (b.subst ρ.sub) (q.subst ρ.sub) (x.res ρ) (y.res ρ) := by
  obtain ⟨h, hq, Y, κ, H, rfl⟩ := H
  refine ⟨h.sub ρ.map, hq.sub' ρ.map, Y.res (Stage.over h ρ), κ.res ρ.sq, ?_, ?_⟩
  · have K := H.res (hP.res _) (hP.res _) ρ
    rw [res_res, Stage.back_over, res_res, Stage.pr_comp, ← res_res, ← res_res] at K
    exact K
  · rw [Value.res_res, Value.res_res, Stage.over_at]

end Rel

open Rel

/-! ## Links over three corners -/

/-- `z` is the composite of the links `x` and `y`: over three copies of the corners there is a right
value with `x` and `y` as sides, and `z` is its third side. -/
def Rel.Comp (E : Rel c.tri) (t : Tm S) (x y z : Value c.sq) : Prop :=
  ∃ G : Value c.tri, E.rt _ (.id _) t G ∧ G.res c.fst₃ = x ∧ G.res c.snd₃ = y ∧ G.res c.out₃ = z

namespace Rel.Comp

variable {E : Rel c.tri} {t : Tm S} {x y z : Value c.sq}

theorem start (H : E.Comp t x y z) : z.res (c.side false) = x.res (c.side false) := by
  obtain ⟨G, -, rfl, -, rfl⟩ := H
  rw [Value.res_res, Value.res_res, Stage.out_start]

theorem «end» (H : E.Comp t x y z) : z.res (c.side true) = y.res (c.side true) := by
  obtain ⟨G, -, -, rfl, rfl⟩ := H
  rw [Value.res_res, Value.res_res, Stage.out_end]

theorem mid (H : E.Comp t x y z) : x.res (c.side true) = y.res (c.side false) := by
  obtain ⟨G, -, rfl, rfl, -⟩ := H
  rw [Value.res_res, Value.res_res, Stage.fst_snd]

theorem res (hE : E.Stable) (H : E.Comp t x y z) (ρ : Map c' c) :
    (E.res ρ.tri).Comp (t.subst ρ.sub) (x.res ρ.sq) (y.res ρ.sq) (z.res ρ.sq) := by
  obtain ⟨G, h, rfl, rfl, rfl⟩ := H
  refine ⟨G.res ρ.tri, ?_, by simp only [Value.res_res, Stage.tri_fst],
    by simp only [Value.res_res, Stage.tri_snd], by simp only [Value.res_res, Stage.tri_out]⟩
  have := hE.rt h ρ.tri
  change E.rt _ (ρ.tri.comp (.id _)) _ _
  rw [Map.comp_id]; exact this

end Rel.Comp

/-! ## Moves -/

section PathMoves

variable {A : Ty S} {a b₀ p₀ b₁ p₁ u : Tm S}

/-- Lift `y` from the point `(b₀, p₀)` to the path, and restrict to `(b₁, p₁)`. -/
def PathMove (h : c.world.Has a A) (hp₀ : c.world.Has p₀ (.id A a b₀))
    (hp₁ : c.world.Has p₁ (.id A a b₁)) (E : Rel (c.path h)) (u : Tm S) (y y' : Value c) : Prop :=
  ∃ Y κ, Lift h hp₀ E (E.atEnd hp₀) u y Y κ ∧ Y.res (c.at h hp₁) = y'

/-- A link `l` from `y` to the value `σ` over the path, moved along. -/
def PathLink (h : c.world.Has a A) (hp₀ : c.world.Has p₀ (.id A a b₀))
    (hp₁ : c.world.Has p₁ (.id A a b₁)) (E : Rel (c.path h)) (u : Tm S) (σ : Value (c.path h))
    (y : Value c) (l l' : Value c.sq) : Prop :=
  ∃ Y κ, Lift h hp₀ E (E.atEnd hp₀) u y Y κ ∧ ∃ Z : Value (c.path h).sq,
    (E.res (c.path h).pr).rt _ (.id _) u Z ∧
    ((E.res (c.at h hp₀)).res c.pr₃).Comp (u.subst (inst₂ b₀ p₀)) κ l (Z.res (c.at h hp₀).sq) ∧
      Z.res ((c.path h).side false) = Y ∧
      Z.res ((c.path h).side true) = σ ∧ Z.res (c.at h hp₁).sq = l'

/-- Extend `y` by constant data to the other side of `E`. -/
def TurnMove (E : Rel c.sq) (u : Tm S) (y y' : Value c) : Prop :=
  ∃ Y, E.rt _ (.id _) u Y ∧ Y.res (c.side false) = y ∧ Y.Flat ∧ Y.res (c.side true) = y'

/-- A link from `y` to the value `σ` over both sides, moved to the other side. -/
def TurnLink (E : Rel c.sq) (u : Tm S) (σ : Value c.sq) (y : Value c) (l l' : Value c.sq) : Prop :=
  ∃ Y, E.rt _ (.id _) u Y ∧ Y.res (c.side false) = y ∧ Y.Flat ∧ ∃ Z : Value c.sq.sq,
    (E.res c.sq.pr).rt _ (.id _) u Z ∧ Z.res (c.first false) = l ∧ Z.res (c.sq.side false) = Y ∧
      Z.res (c.sq.side true) = σ ∧ Z.res (c.first true) = l'

end PathMoves

/-! ## The way of an argument -/

/-- The terms on the way of an argument. -/
@[ext] structure Frame (c' c : Stage S) where
  /-- The type of the ends of the path. -/
  A₀ : Ty S
  /-- The start of the path. -/
  a₀ : Tm S
  /-- The end over which the function is given. -/
  b₀ : Tm S
  /-- The path to it. -/
  p₀ : Tm S
  /-- The end over which the argument is given. -/
  b₁ : Tm S
  /-- The path to it. -/
  p₁ : Tm S
  /-- The argument, over the path. -/
  s : Tm S
  /-- The type of the argument. -/
  T₁ : Ty S
  /-- The value of `s` at `(b₁, p₁)`. -/
  t₁ : Tm S
  /-- The path from it to the argument. -/
  k₁ : Tm S
  /-- The function over the path. -/
  f₀ : Tm S
  /-- The function at `(b₁, p₁)`. -/
  f₁ : Tm S
  /-- The terms of the map from the path. -/
  sub : Nat → Tm S
  /-- The corners of this map. -/
  fn : c'.corners → c.corners

/-- Restriction of the terms. -/
def Frame.res (F : Frame c' c) (τ : Map c'' c') : Frame c'' c where
  A₀ := F.A₀.subst τ.sub
  a₀ := F.a₀.subst τ.sub
  b₀ := F.b₀.subst τ.sub
  p₀ := F.p₀.subst τ.sub
  b₁ := F.b₁.subst τ.sub
  p₁ := F.p₁.subst τ.sub
  s := F.s.subst (lift (lift τ.sub))
  T₁ := F.T₁.subst τ.sub
  t₁ := F.t₁.subst τ.sub
  k₁ := F.k₁.subst τ.sub
  f₀ := F.f₀.subst (lift (lift τ.sub))
  f₁ := F.f₁.subst τ.sub
  sub i := (F.sub i).subst (lift (lift τ.sub))
  fn := F.fn ∘ τ.fn

/-- The values on the way of the argument `v` of `t`, at the stage `ρ` over `c`: `V` lifts `v` along
the path `k₁` from `t₁` to `t`, and `W` lifts the start of `V` to a value of `s`. -/
structure Route (F : Frame c' c) (P : Rel c) (ρ : Map c' c) (t : Tm S) (v : Value c') where
  /-- The start is typed. -/
  h₀ : c'.world.Has F.a₀ F.A₀
  /-- The first path is typed. -/
  hp₀ : c'.world.Has F.p₀ (.id F.A₀ F.a₀ F.b₀)
  /-- The second path is typed. -/
  hp₁ : c'.world.Has F.p₁ (.id F.A₀ F.a₀ F.b₁)
  /-- The map from the path. -/
  ov : Map (c'.path h₀) c
  /-- Its terms. -/
  ov_sub : ov.sub = F.sub
  /-- Its corners. -/
  ov_fn : ov.fn = F.fn
  /-- At `(b₁, p₁)` it is the given map. -/
  ov_at : ov.comp (c'.at h₀ hp₁) = ρ
  /-- The value of `s` is typed. -/
  h₁ : c'.world.Has F.t₁ F.T₁
  /-- The path to the argument is typed. -/
  hk : c'.world.Has F.k₁ (.id F.T₁ F.t₁ t)
  /-- The value of `s` at `(b₁, p₁)`. -/
  s_at : F.s.subst (inst₂ F.b₁ F.p₁) = F.t₁
  /-- The value of the function at `(b₁, p₁)`. -/
  f_at : F.f₀.subst (inst₂ F.b₁ F.p₁) = F.f₁
  /-- The lift of the argument along `k₁`. -/
  V : Value (c'.path h₁)
  /-- The link from its end to the argument. -/
  κ : Value c'.sq
  /-- The lift of its start. -/
  W : Value (c'.path h₀)
  /-- The link from its end to the start of `V`. -/
  μ : Value c'.sq
  /-- `V` is a lift. -/
  liftV : Lift h₁ hk (P.res (ρ.comp (c'.back h₁))) (P.res (ρ.comp c'.pr)) (.var 1) v V κ
  /-- `W` is a lift. -/
  liftW : Lift h₀ hp₁ (P.res ov) (P.res (ρ.comp c'.pr)) F.s (V.res (c'.base h₁)) W μ

namespace Route

variable {F : Frame c' c} {P : Rel c} {ρ : Map c' c} {t : Tm S} {v : Value c'}
  (r : Route F P ρ t v)

/-- The argument at `(b₀, p₀)`. -/
noncomputable def start : Value c' := r.W.res (c'.at r.h₀ r.hp₀)

/-- The value `y'` at the argument `v` comes from the value `y` at the argument at `(b₀, p₀)`, by
four moves. -/
def Out (B : Fam c) (y y' : Value c') : Prop :=
  ∃ y₁ y₂ y₃ : Value c',
    PathMove r.h₀ r.hp₀ r.hp₁ (B _ r.ov F.s r.W) (.app F.f₀ F.s) y y₁ ∧
    TurnMove (B c'.sq (ρ.comp c'.pr) F.t₁ r.μ) (.app F.f₁ F.t₁) y₁ y₂ ∧
    PathMove r.h₁ (.refl r.h₁.regular.2 r.h₁) r.hk (B _ (ρ.comp (c'.back r.h₁)) (.var 1) r.V)
      (.app F.f₁.wk.wk (.var 1)) y₂ y₃ ∧
    TurnMove (B c'.sq (ρ.comp c'.pr) t r.κ) (.app F.f₁ t) y₃ y'

/-- The link between the value from the four moves and the value of a function `x` over the end:
the link of the first lift, moved along with the value. -/
def Link (B : Fam c) (x : Value c') (y : Value c') (l' : Value c'.sq) : Prop :=
  ∃ (σ₂ : Value c'.sq) (σ₃ : Value (c'.path r.h₁)) (σ₄ : Value c'.sq),
    x.App _ c'.pr F.t₁ r.μ σ₂ ∧ x.App _ (c'.back r.h₁) (.var 1) r.V σ₃ ∧ x.App _ c'.pr t r.κ σ₄ ∧
    ∃ (Y : Value (c'.path r.h₀)) (κ l₂ l₃ : Value c'.sq),
      Lift r.h₀ r.hp₀ (B _ r.ov F.s r.W) ((B _ r.ov F.s r.W).atEnd r.hp₀) (.app F.f₀ F.s) y Y κ ∧
      TurnLink (B c'.sq (ρ.comp c'.pr) F.t₁ r.μ) (.app F.f₁ F.t₁) σ₂ (κ.res (c'.side false)) κ l₂ ∧
      PathLink r.h₁ (.refl r.h₁.regular.2 r.h₁) r.hk (B _ (ρ.comp (c'.back r.h₁)) (.var 1) r.V)
        (.app F.f₁.wk.wk (.var 1)) σ₃ (l₂.res (c'.side false)) l₂ l₃ ∧
      TurnLink (B c'.sq (ρ.comp c'.pr) t r.κ) (.app F.f₁ t) σ₄ (l₃.res (c'.side false)) l₃ l'

end Route

/-! ## The lift of a function -/

section Functions

variable {A : Ty S} {a b p : Tm S} {h : c₁.world.Has a A}

/-- The terms that the formula gives, for the argument `t` over the map `ρ` to a path.  The
arguments have the type `D` at the stage `c`, and `f` is the function over the path. -/
def Frame.of (D : Ty S) (A : Ty S) (a b p f : Tm S) (m : Nat → Tm S) (mf : c₁.corners → c.corners)
    (ρ : Nat → Tm S) (ρf : c'.corners → c₁.corners) (t : Tm S) : Frame c' c where
  A₀ := A.subst fun i => ρ (i + 2)
  a₀ := a.subst fun i => ρ (i + 2)
  b₀ := b.subst fun i => ρ (i + 2)
  p₀ := p.subst fun i => ρ (i + 2)
  b₁ := ρ 1
  p₁ := ρ 0
  s := filler (D.subst m) a ((backPt (D.subst m) a).subst (cons t ρ)) ρ
  T₁ := (D.subst m).subst ρ
  t₁ := alongSub (D.subst m) a ((backPt (D.subst m) a).subst (cons t ρ)) ρ
  k₁ := (backWay (D.subst m) a).subst (cons t ρ)
  f₀ := f.subst (lift (lift fun i => ρ (i + 2)))
  f₁ := f.subst ρ
  sub i := (m i).subst (lift (lift fun i => ρ (i + 2)))
  fn := mf ∘ ρf

/-- The terms for a map to a path. -/
abbrev Frame.std (D : Ty S) (a b p f : Tm S) (h : c₁.world.Has a A) (m : Map (c₁.path h) c)
    (ρ : Map c' (c₁.path h)) (t : Tm S) : Frame c' c :=
  .of (c₁ := c₁) D A a b p f m.sub m.fn ρ.sub ρ.fn t

/-- The map back to the start of the path. -/
abbrev down (ρ : Map c' (c₁.path h)) : Map c' c₁ := (c₁.back h).comp ρ

/-- `w` is the value of the lift of `x` at the argument `t` with the value `v`. -/
def Lifted (P : Rel c) (B : Fam c) (D : Ty S) (b p f : Tm S) (h : c₁.world.Has a A)
    (m : Map (c₁.path h) c) (x : Value c₁) (c' : Stage S) (ρ : Map c' (c₁.path h)) (t : Tm S)
    (v w : Value c') : Prop :=
  ∃ (r : Route (.std D a b p f h m ρ t) P (m.comp ρ) t v) (y : Value c'),
    x.App c' (down ρ) ((Frame.std D a b p f h m ρ t).s.subst
      (inst₂ (Frame.std D a b p f h m ρ t).b₀ (Frame.std D a b p f h m ρ t).p₀)) r.start y ∧
    r.Out B y w

/-- `w` is the value of the link from the lift of `x`, at the end `(b, p)`, to `x`. -/
def Linked (P : Rel c) (B : Fam c) (D : Ty S) (f : Tm S) (h : c₁.world.Has a A)
    (hp : c₁.world.Has p (.id A a b)) (m : Map (c₁.path h) c) (x : Value c₁) (c' : Stage S)
    (ρ : Map c' c₁.sq) (t : Tm S) (v w : Value c') : Prop :=
  ∃ (ρ' : Map c' (c₁.path h)) (_ : ρ' = (c₁.at h hp).comp (c₁.pr.comp ρ))
    (r : Route (.std D a b p f h m ρ' t) P (m.comp ρ') t v) (y : Value c') (l : Value c'.sq),
    x.App c' (down ρ') ((Frame.std D a b p f h m ρ' t).s.subst
      (inst₂ (Frame.std D a b p f h m ρ' t).b₀ (Frame.std D a b p f h m ρ' t).p₀)) r.start y ∧
    r.Link B (x.res (c₁.pr.comp ρ)) y l ∧ l.res (Stage.mix ρ) = w

/-- The terms commute with restriction. -/
theorem Frame.std_res (D : Ty S) (b p f : Tm S) (m : Map (c₁.path h) c)
    (ρ : Map c' (c₁.path h)) (t : Tm S) (τ : Map c'' c') :
    (Frame.std D a b p f h m ρ t).res τ = .std D a b p f h m (ρ.comp τ) (t.subst τ.sub) := by
  have e : ∀ {k : Kind} (u : Exp S k), (u.subst fun i => ρ.sub (i + 2)).subst τ.sub =
      u.subst fun i => (ρ.comp τ).sub (i + 2) := fun u => Exp.subst_subst _ _ _
  have e₂ : ∀ {k : Kind} (u : Exp S k),
      (u.subst (lift (lift fun i => ρ.sub (i + 2)))).subst (lift (lift τ.sub)) =
        u.subst (lift (lift fun i => (ρ.comp τ).sub (i + 2))) := fun u =>
    (subst_lift₂_comp u _ _).symm
  have ec : ∀ {k : Kind} (u : Exp S k), (u.subst (cons t ρ.sub)).subst τ.sub =
      u.subst (cons (t.subst τ.sub) (ρ.comp τ).sub) := fun u =>
    (subst_cons_comp (h := h) (ρ := ρ.map) τ.map u t).symm
  refine Frame.ext (e _) (e _) (e _) (e _) rfl rfl ?_ (Exp.subst_subst _ _ _) ?_ (ec _) (e₂ _)
    (Exp.subst_subst _ _ _) (funext fun i => e₂ _) rfl
  · exact (filler_subst _ _ _ _ _).symm.trans (by rw [ec]; rfl)
  · exact (alongSub_subst' _ _ _ _ _).trans (by rw [ec]; rfl)

/-- The terms over a restricted path are the terms over the path. -/
theorem Frame.std_over (D : Ty S) (b p f : Tm S) (m : Map (c₁.path h) c) (σ : Map c₂ c₁)
    (ρ : Map c' (c₂.path (h.sub σ.map))) (t : Tm S) :
    Frame.std D (a.subst σ.sub) (b.subst σ.sub) (p.subst σ.sub) (f.subst (lift (lift σ.sub)))
      (h.sub σ.map) (m.comp (Stage.over h σ)) ρ t =
        .std D a b p f h m ((Stage.over h σ).comp ρ) t := by
  have eρ : ((Stage.over h σ).comp ρ).sub = fun i => (lift (lift σ.sub) i).subst ρ.sub := by
    rw [← Stage.over_sub h σ]; rfl
  have et : (fun i => ((Stage.over h σ).comp ρ).sub (i + 2)) =
      fun i => (σ.sub i).subst fun i => ρ.sub (i + 2) := by rw [eρ]; exact lift₂_tail _ _
  have e : ∀ {k : Kind} (u : Exp S k), (u.subst σ.sub).subst (fun i => ρ.sub (i + 2)) =
      u.subst fun i => ((Stage.over h σ).comp ρ).sub (i + 2) := fun u => by
    rw [et]; exact Exp.subst_subst _ _ _
  have e₂ : ∀ {k : Kind} (u : Exp S k),
      (u.subst (lift (lift σ.sub))).subst (lift (lift fun i => ρ.sub (i + 2))) =
        u.subst (lift (lift fun i => ((Stage.over h σ).comp ρ).sub (i + 2))) := fun u => by
    rw [et]; exact (subst_lift₂_comp u _ _).symm
  have ec : ∀ u : Tm S, (u.subst (lift (lift (lift σ.sub)))).subst (cons t ρ.sub) =
      u.subst (cons t ((Stage.over h σ).comp ρ).sub) := fun u => by
    rw [eρ, Exp.subst_subst]
    refine congrArg u.subst (funext fun i => ?_)
    rcases i with _ | i
    · rfl
    · exact (wk_subst_cons _ _ _)
  have em : ∀ {k : Kind} (u : Exp S k), u.subst (m.comp (Stage.over h σ)).sub =
      (u.subst m.sub).subst (lift (lift σ.sub)) := fun u => by
    rw [Map.subst_comp, Stage.over_sub]
  have ez : ((backPt (D.subst (m.comp (Stage.over h σ)).sub) (a.subst σ.sub)).subst
      (cons t ρ.sub)) = (backPt (D.subst m.sub) a).subst
        (cons t ((Stage.over h σ).comp ρ).sub) := by
    rw [em, ← backPt_subst]; exact ec _
  refine Frame.ext (e _) (e _) (e _) (e _) (congrFun eρ 1).symm (congrFun eρ 0).symm ?_ ?_ ?_ ?_
    (e₂ _) ?_ (funext fun i => ?_) rfl
  · change filler _ _ _ _ = filler _ _ _ _
    rw [ez, em, eρ, filler, filler, lift₂_tail, subst_lift₂_comp, ← Exp.subst_subst a]
  · change (D.subst _).subst _ = (D.subst _).subst _
    rw [em, eρ, Exp.subst_subst]
  · change alongSub _ _ _ _ = alongSub _ _ _ _
    rw [ez, em, eρ, alongSub_over]
  · change (backWay (D.subst _) _).subst (cons t ρ.sub) = _
    rw [em, ← backWay_subst]; exact ec _
  · change (f.subst _).subst _ = f.subst ((Stage.over h σ).comp ρ).sub
    rw [eρ, Exp.subst_subst]
  · change ((m.comp (Stage.over h σ)).sub i).subst _ = _
    rw [show (m.comp (Stage.over h σ)).sub i = (m.sub i).subst (lift (lift σ.sub)) from
      congrArg (m.sub i).subst (Stage.over_sub h σ)]
    exact e₂ _

variable (P : Rel c) (B : Fam c) (D : Ty S) (f : Tm S) (hp : c₁.world.Has p (.id A a b))
  (m : Map (c₁.path h) c) (x : Value c₁) (σ : Map c₂ c₁) (t : Tm S) (v w : Value c')

theorem down_over (ρ : Map c' (c₂.path (h.sub σ.map))) :
    down ((Stage.over h σ).comp ρ) = σ.comp (down ρ) := by
  rw [down, down, ← Map.assoc, Stage.back_over, Map.assoc]

/-- **The lift of a function commutes with maps of stages.** -/
theorem lifted_over (b p : Tm S) (ρ : Map c' (c₂.path (h.sub σ.map))) :
    Lifted P B D (b.subst σ.sub) (p.subst σ.sub) (f.subst (lift (lift σ.sub))) (h.sub σ.map)
      (m.comp (Stage.over h σ)) (x.res σ) c' ρ t v w ↔
        Lifted P B D b p f h m x c' ((Stage.over h σ).comp ρ) t v w := by
  rw [Lifted, Lifted, Frame.std_over, Map.assoc, down_over]; simp only [Value.app_res]

/-- **The link to the function commutes with maps of stages.** -/
theorem linked_over (ρ : Map c' c₂.sq) :
    Linked P B D (f.subst (lift (lift σ.sub))) (h.sub σ.map) (hp.sub' σ.map)
      (m.comp (Stage.over h σ)) (x.res σ) c' ρ t v w ↔
        Linked P B D f h hp m x c' (σ.sq.comp ρ) t v w := by
  have e : (c₁.at h hp).comp (c₁.pr.comp (σ.sq.comp ρ)) =
      (Stage.over h σ).comp ((c₂.at (h.sub σ.map) (hp.sub' σ.map)).comp (c₂.pr.comp ρ)) := by
    rw [← Map.assoc _ _ (c₂.pr.comp ρ), Stage.over_at, Map.assoc, ← Map.assoc σ, ← Stage.pr_comp,
      Map.assoc]
  have e' : c₁.pr.comp (σ.sq.comp ρ) = σ.comp (c₂.pr.comp ρ) := by
    rw [← Map.assoc σ, ← Stage.pr_comp, Map.assoc]
  rw [Linked, Linked]
  simp only [exists_prop, exists_eq_left, e]
  rw [Frame.std_over, Map.assoc m, down_over, e']
  simp only [Value.app_res, Value.res_res]
  rfl

end Functions

/-! ### Another stage for the relations -/

/-- The terms with the map to another stage. -/
def Frame.base (F : Frame c' c) (σ : Map c c₁) : Frame c' c₁ :=
  { F with sub := fun i => (σ.sub i).subst F.sub, fn := σ.fn ∘ F.fn }

/-- The same way, for relations at another stage. -/
def Route.base {F : Frame c' c} {P : Rel c₁} {σ : Map c c₁} {ρ : Map c' c} {t : Tm S} {v : Value c'}
    (r : Route F (P.res σ) ρ t v) : Route (F.base σ) P (σ.comp ρ) t v where
  h₀ := r.h₀
  hp₀ := r.hp₀
  hp₁ := r.hp₁
  ov := σ.comp r.ov
  ov_sub := funext fun i => congrArg (σ.sub i).subst r.ov_sub
  ov_fn := congrArg (σ.fn ∘ ·) r.ov_fn
  ov_at := (Map.assoc _ _ _).trans (congrArg σ.comp r.ov_at)
  h₁ := r.h₁
  hk := r.hk
  s_at := r.s_at
  f_at := r.f_at
  V := r.V
  κ := r.κ
  W := r.W
  μ := r.μ
  liftV := by have := r.liftV; rwa [Rel.res_res, Rel.res_res, ← Map.assoc, ← Map.assoc] at this
  liftW := by have := r.liftW; rwa [Rel.res_res, Rel.res_res, ← Map.assoc] at this

theorem Route.exists_base {F : Frame c' c} {P : Rel c₁} {σ : Map c c₁} {ρ : Map c' c} {t : Tm S}
    {v : Value c'} (r : Route (F.base σ) P (σ.comp ρ) t v)
    (H : ∀ (h₀ : c'.world.Has F.a₀ F.A₀) (hp₁ : c'.world.Has F.p₁ (.id F.A₀ F.a₀ F.b₁)),
      ∃ ov : Map (c'.path h₀) c, ov.sub = F.sub ∧ ov.fn = F.fn ∧ ov.comp (c'.at h₀ hp₁) = ρ) :
    ∃ r' : Route F (P.res σ) ρ t v, r'.base = r := by
  obtain ⟨h₀, hp₀, hp₁, ov', o₁, o₂, o₃, h₁, hk, s_at, f_at, V, κ, W, μ, lV, lW⟩ := r
  obtain ⟨ov, e, e', e''⟩ := H h₀ hp₁
  obtain rfl : ov' = σ.comp ov := by
    refine Map.ext (World.Hom.ext (o₁.trans ?_)) (o₂.trans (congrArg (σ.fn ∘ ·) e'.symm))
    exact funext fun i => (congrArg (σ.sub i).subst e).symm
  refine ⟨⟨h₀, hp₀, hp₁, ov, e, e', e'', h₁, hk, s_at, f_at, V, κ, W, μ, ?_, ?_⟩, rfl⟩
  · rw [Rel.res_res, Rel.res_res, ← Map.assoc, ← Map.assoc]; exact lV
  · rw [Rel.res_res, Rel.res_res, ← Map.assoc]; exact lW

theorem Route.out_base {F : Frame c' c} {P : Rel c₁} {σ : Map c c₁} {ρ : Map c' c} {t : Tm S}
    {v : Value c'} (r : Route F (P.res σ) ρ t v) {B : Fam c₁} {y y' : Value c'} :
    r.base.Out B y y' ↔ r.Out (fun c'' τ => B c'' (σ.comp τ)) y y' := by
  simp only [Route.Out, Route.base, Map.assoc]; rfl

theorem Route.link_base {F : Frame c' c} {P : Rel c₁} {σ : Map c c₁} {ρ : Map c' c} {t : Tm S}
    {v : Value c'} (r : Route F (P.res σ) ρ t v) {B : Fam c₁} {x y : Value c'} {l : Value c'.sq} :
    r.base.Link B x y l ↔ r.Link (fun c'' τ => B c'' (σ.comp τ)) x y l := by
  simp only [Route.Link, Route.base, Map.assoc]; rfl

section Base

variable {A : Ty S} {a b p : Tm S} {h : c₁.world.Has a A} (P : Rel c₂) (B : Fam c₂) (D : Ty S)
  (f : Tm S) (hp : c₁.world.Has p (.id A a b)) (σ : Map c c₂) (m : Map (c₁.path h) c)
  (x : Value c₁) (t : Tm S) (v w : Value c')

theorem Frame.std_base (b p : Tm S) (ρ : Map c' (c₁.path h)) :
    (Frame.std (D.subst σ.sub) a b p f h m ρ t).base σ = .std D a b p f h (σ.comp m) ρ t := by
  have e : (D.subst σ.sub).subst m.sub = D.subst (σ.comp m).sub := (Map.subst_comp _ _ _).symm
  simp only [Frame.base, Frame.std, Frame.of, e]
  congr 1
  exact funext fun i => (Exp.subst_subst _ _ _).symm

theorem Route.exists_std {b p : Tm S} {ρ : Map c' (c₁.path h)} {t : Tm S} {v : Value c'}
    (r : Route ((Frame.std (D.subst σ.sub) a b p f h m ρ t).base σ) P (σ.comp (m.comp ρ)) t v) :
    ∃ r' : Route (.std (D.subst σ.sub) a b p f h m ρ t) (P.res σ) (m.comp ρ) t v, r'.base = r :=
  r.exists_base fun _ _ => ⟨m.comp (Stage.over h (down ρ)),
    funext fun i => congrArg (m.sub i).subst (Stage.over_sub h (down ρ)), rfl,
    (Map.assoc _ _ _).trans (congrArg m.comp (Map.ext (square_at h ρ.map) rfl))⟩

/-- The lift of a function, for relations at another stage. -/
theorem lifted_base (b p : Tm S) (ρ : Map c' (c₁.path h)) :
    Lifted (P.res σ) (fun c'' τ => B c'' (σ.comp τ)) (D.subst σ.sub) b p f h m x c' ρ t v w ↔
      Lifted P B D b p f h (σ.comp m) x c' ρ t v w := by
  rw [Lifted, Lifted, ← Frame.std_base, Map.assoc]
  constructor
  · rintro ⟨r, y, H, o⟩; exact ⟨r.base, y, H, r.out_base.2 o⟩
  · rintro ⟨r, y, H, o⟩
    obtain ⟨r, rfl⟩ := r.exists_std
    exact ⟨r, y, H, r.out_base.1 o⟩

/-- The link to a function, for relations at another stage. -/
theorem linked_base (ρ : Map c' c₁.sq) :
    Linked (P.res σ) (fun c'' τ => B c'' (σ.comp τ)) (D.subst σ.sub) f h hp m x c' ρ t v w ↔
      Linked P B D f h hp (σ.comp m) x c' ρ t v w := by
  rw [Linked, Linked]
  simp only [exists_prop, exists_eq_left]
  rw [← Frame.std_base, Map.assoc]
  constructor
  · rintro ⟨r, y, l, H, o, e⟩; exact ⟨r.base, y, l, H, r.link_base.2 o, e⟩
  · rintro ⟨r, y, l, H, o, e⟩
    obtain ⟨r, rfl⟩ := r.exists_std
    exact ⟨r, y, l, H, r.link_base.1 o, e⟩

end Base

end ComputationalPaths.DependentPath
