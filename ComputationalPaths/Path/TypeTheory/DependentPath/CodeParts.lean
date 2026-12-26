/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Codes

/-!
# Right values and corners

What has to be proved for the right values of every good code.

* `Below S n`: the statements, for all codes with fewer than `n` type formers.  The code of the
  second component of a pair is not a part of the code of the pair, and it depends on the value of
  the first component.  So the proof is by induction on the number of type formers (`Exp.rank`).
* `Code.Nice`: a code for which the statements hold.  At the end these are all good codes.

The consequences for covers, squares and moved values are in `CodeCovers.lean`, and the proof for
all good codes is in `CodeLemmas.lean`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

theorem lift_var : lift (S := S) .var = .var := by
  funext i; cases i <;> rfl

/-! ## Lifts and moved values -/

/-- `Y` is a lift of the value `x` of `u[b, p]` to a value of `u` over `Δ.path a`, for the code
`T`, and `κ` goes from the end of `Y` to `x`, for the code `Q`. -/
abbrev IsLift {A : Ty S} {a b p : Tm S} (h : c.world.Has a A) (hp : c.world.Has p (.id A a b))
    (T : Code (c.path h)) (Q : Code c.sq) (u : Tm S) (x : Value c) (Y : Value (c.path h))
    (κ : Value c.sq) : Prop := Rel.Lift h hp T.rel Q.rel u x Y κ

section

variable {A : Ty S} {a b p u : Tm S} {h : c.world.Has a A} {hp : c.world.Has p (.id A a b)}
  {T : Code (c.path h)} {Q : Code c.sq} {x : Value c} {Y : Value (c.path h)} {κ : Value c.sq}

theorem IsLift.rt (H : IsLift h hp T Q u x Y κ) : T.Rt _ (.id _) u Y := H.right

theorem IsLift.link (H : IsLift h hp T Q u x Y κ) : Q.Rt _ (.id _) (u.subst (inst₂ b p)) κ := H.cyl

end

namespace Code

variable {A : Ty S} {a b p u : Tm S}

/-- The code `T` at the end `(b, p)` of the path, with two copies of each corner. -/
noncomputable abbrev atEnd {h : c.world.Has a A} (T : Code (c.path h))
    (hp : c.world.Has p (.id A a b)) : Code c.sq := T.res ((c.at h hp).comp c.pr)

theorem Good.res_right {T : Code c} (hT : T.Good) {t : Tm S} {x : Value c}
    (hx : T.Rt c (.id c) t x) (ρ : Map c' c) :
    (T.res ρ).Rt c' (.id c') (t.subst ρ.sub) (x.res ρ) := by
  rw [rt_res_id]; exact hT.mono hx ρ

theorem Good.res_var {T : Code c} (hT : T.Good) {t : Tm S} {x : Value c}
    (hx : T.Rt c (.id c) t x) {ρ : Map c' c} (h : ρ.sub = .var) :
    (T.res ρ).Rt c' (.id c') t (x.res ρ) := by
  have := hT.res_right hx ρ
  rwa [h, Exp.subst_var] at this

theorem Rt.has_var {T : Code c} {t : Tm S} {ρ : Map c' c} {x : Value c'}
    (h : (T.res ρ).Rt c' (.id c') t x) (e : ρ.sub = .var) : c'.world.Has t T.ty := by
  have := h.has
  rwa [ty_res, e, Exp.subst_var, Map.subst_id] at this

theorem Rt.has_id {T : Code c} {t : Tm S} {x : Value c} (h : T.Rt c (.id c) t x) :
    c.world.Has t T.ty := by
  have := h.has
  rwa [Map.subst_id] at this

theorem Rt.cast {T T' : Code c} {t : Tm S} {x : Value c} (h : T'.Rt c (.id c) t x)
    (e : T = T') : T.Rt c (.id c) t x := e ▸ h

theorem Rt.cast' {T T' : Code c} {t : Tm S} {x x' : Value c} (h : T'.Rt c (.id c) t x)
    (e' : x' = x) (e : T = T') : T.Rt c (.id c) t x' := e ▸ e' ▸ h

theorem res_pr_at (h : c.world.Has a A) (hp : c.world.Has p (.id A a b)) (T : Code (c.path h)) :
    (T.res (c.path h).pr).res (Stage.at c.sq h hp) = T.res ((c.at h hp).comp c.pr) :=
  (res_res T _ _).trans (congrArg T.res (Map.ext (World.Hom.comp_id _).symm rfl))

theorem back_at (T : Code c) (h : c.world.Has a A) (hp : c.world.Has p (.id A a b)) :
    (T.res (c.back h)).res (c.at h hp) = T := by
  rw [res_res, Stage.back_at, res_id]

theorem pr_side (T : Code c) (e : Bool) : (T.res c.pr).res (c.side e) = T := by
  rw [res_res, Stage.pr_side, res_id]

/-- The code at the end `(b, p)` is the code between the two sides there, at each side. -/
theorem atEnd_side {h : c.world.Has a A} (T : Code (c.path h)) (hp : c.world.Has p (.id A a b))
    (e : Bool) : (T.atEnd hp).res (c.side e) = T.res (c.at h hp) := by
  rw [atEnd, res_res, Map.assoc, Stage.pr_side, Map.comp_id]

theorem atEnd_res {h : c.world.Has a A} (T : Code (c.path h)) (hp : c.world.Has p (.id A a b))
    (ρ : Map c' c) : (T.atEnd hp).res ρ.sq = (T.res (Stage.over h ρ)).atEnd (hp.sub' ρ.map) := by
  rw [atEnd, atEnd, res_res, res_res, Map.assoc, Stage.pr_comp, ← Map.assoc, ← Map.assoc,
    Stage.over_at]

theorem atEnd_back (T : Code c) (h : c.world.Has a A) (hp : c.world.Has p (.id A a b)) :
    (T.res (c.back h)).atEnd hp = T.res c.pr := by
  rw [atEnd, ← res_res, back_at]

/-- Moved values, in terms of lifts. -/
theorem mv_iff {T : Code c} {q : Tm S} {x y : Value c} : T.Mv a b q x y ↔
    ∃ (h : c.world.Has a T.ty) (hq : c.world.Has q (.id T.ty a b)) (Y : Value (c.path h))
      (κ : Value c.sq), IsLift h (.refl h.regular.2 h) (T.res (c.back h)) (T.res c.pr) (.var 1) x Y
        κ ∧
        Y.res (c.at h hq) = y := by
  simp only [Mv, Rel.Mv, IsLift, rel_res]

/-- The right values of a path. -/
theorem right_id {A : Code c} {a b q : Tm S} {x y z : Value c} :
    (Code.id A a b x y).Rt c (.id c) q z ↔ c.world.Has q (.id A.ty a b) ∧ ∃ z', z = .path z' ∧
      (A.res c.pr).Rt c.sq (.id _) b z' ∧ z'.res (c.side true) = y ∧
        A.Mv a b q x (z'.res (c.side false)) := by
  simp only [Rt, rel_res]
  simp only [Rel.res, rel, Map.comp_id, Map.subst_id, Value.res_id]
  rfl

/-- The right values of a pair. -/
theorem right_sig {A : Code c} {B₀ : Ty S} {B} {t : Tm S} {x : Value c} :
    (Code.sig A B₀ B).Rt c (.id c) t x ↔ c.world.Has t (.sig A.ty B₀) ∧ ∃ y z, x = .pair y z ∧
      A.Rt c (.id c) (.fst t) y ∧ (B c (.id c) (.fst t) y).Rt c (.id c) (.snd t) z := by
  have hl : lift (Map.id c).sub = (.var : Nat → Tm S) := by funext i; cases i <;> rfl
  simp only [Rt, rel, Map.subst_id, hl, Exp.subst_var]

/-- The right values of a function. -/
theorem right_pi {A : Code c} {B₀ : Ty S} {B} {f : Tm S} {x : Value c} :
    (Code.pi A B₀ B).Rt c (.id c) f x ↔ IsFn A.rel (fun c' ρ a v => (B c' ρ a v).rel)
      (.pi A.ty B₀) A.ty.valShape B₀.valShape f x := by
  have hl : lift (Map.id c).sub = (.var : Nat → Tm S) := by funext i; cases i <;> rfl
  simp only [Rt, rel, Map.subst_id, hl, Exp.subst_var]; rfl

/-- The code of the second component, after restriction. -/
theorem Good.snd_res {A : Code c} {B₀ : Ty S} {B} (h : (Code.sig A B₀ B).Good) {t : Tm S}
    {x : Value c} (hx : A.Rt c (.id c) t x) (ρ : Map c' c) :
    B c' (ρ.comp (.id c')) (t.subst ρ.sub) (x.res ρ) = (B c (.id c) t x).res ρ := by
  rw [Map.comp_id]; exact (h.2 _ _ _ _ hx).2.2 _ ρ

/-- The right values of a pair, for a restricted code. -/
theorem right_sig_res {A : Code c} {B₀ : Ty S} {B} (ρ : Map c' c) {t : Tm S} {x : Value c'} :
    ((Code.sig A B₀ B).res ρ).Rt c' (.id c') t x ↔
      c'.world.Has t ((Exp.sig A.ty B₀).subst ρ.sub) ∧ ∃ y z, x = .pair y z ∧
        (A.res ρ).Rt c' (.id c') (.fst t) y ∧ (B c' ρ (.fst t) y).Rt c' (.id c') (.snd t) z := by
  rw [Code.res, right_sig, ty_res]; simp only [Map.comp_id]; rfl

theorem Mv.res {T : Code c} (hT : T.Good) {q : Tm S} {x y : Value c} (H : T.Mv a b q x y)
    (ρ : Map c' c) : (T.res ρ).Mv (a.subst ρ.sub) (b.subst ρ.sub) (q.subst ρ.sub) (x.res ρ)
      (y.res ρ) := by
  have := Rel.Mv.res hT.stable H ρ
  rwa [← rel_res, ← ty_res] at this

end Code

theorem IsLift.res {A : Ty S} {a b p u : Tm S} {h : c.world.Has a A}
    {hp : c.world.Has p (.id A a b)}
    {T : Code (c.path h)} {Q : Code c.sq} {x : Value c} {Y : Value (c.path h)} {κ : Value c.sq}
    (hT : T.Good) (hQ : Q.Good) (H : IsLift h hp T Q u x Y κ) (ρ : Map c' c) :
    IsLift (h.sub ρ.map) (hp.sub' ρ.map) (T.res (Stage.over h ρ)) (Q.res ρ.sq)
      (u.subst (lift (lift ρ.sub))) (x.res ρ) (Y.res (Stage.over h ρ)) (κ.res ρ.sq) := by
  rw [IsLift, Code.rel_res, Code.rel_res]; exact Rel.Lift.res hT.stable hQ.stable H ρ

/-! ## The size and the shape of a code -/

/-- The number of type formers in a type, without those in its terms. -/
def Exp.rank : {k : Kind} → Exp S k → Nat
  | _, .sig A B => A.rank + B.rank + 1
  | _, .pi A B => A.rank + B.rank + 1
  | _, .id A _ _ => A.rank + 1
  | _, _ => 0

theorem Exp.rank_subst {k : Kind} (t : Exp S k) : ∀ σ : Nat → Tm S, (t.subst σ).rank = t.rank := by
  induction t <;> intro σ <;> simp_all only [Exp.subst, Exp.rank]

theorem Code.rank_res (T : Code c) (ρ : Map c' c) : (T.res ρ).ty.rank = T.ty.rank := by
  rw [ty_res, Exp.rank_subst]

/-- A right value has the shape of the type. -/
theorem Code.Good.shape {T : Code c} (hT : T.Good) : ∀ {c' : Stage S} {ρ : Map c' c} {t : Tm S}
    {x : Value c'}, T.Rt c' ρ t x → x.shape = T.ty.valShape := by
  induction T with
  | base => rintro c' ρ t _ ⟨D, rfl, -⟩; rfl
  | fam F a => rintro c' ρ t _ ⟨-, rfl⟩; rfl
  | sig A B₀ B ih ih' =>
      rintro c' ρ t _ ⟨-, y, z, rfl, hy, hz⟩
      obtain ⟨g, e, -⟩ := hT.2 _ _ _ _ hy
      have := ih' _ _ _ _ g hz
      rw [e, Exp.valShape_subst] at this
      exact congrArg₂ ValShape.pair (ih hT.1 hy) this
  | pi A B₀ B => intro c' ρ t x h; exact IsFn.shape h
  | id A a b x y ih => rintro c' ρ t _ ⟨-, z, rfl, hz, -⟩; exact congrArg ValShape.path (ih hT.1 hz)
  | univ => rintro c' ρ t _ ⟨C, rfl, -⟩; rfl
  | el C => rintro c' ρ t _ ⟨y, rfl, -⟩; rfl
  | nat => rintro c' ρ t _ ⟨n, rfl, -⟩; rfl

/-! ## The statements -/

namespace Code

/-- Over two copies of the corners, a right value is determined by one side and by the two copies of
each single corner. -/
def CombExt (T : Code c.sq) : Prop := ∀ {t : Tm S} {x y : Value c.sq}, T.Rt _ (.id _) t x →
  T.Rt _ (.id _) t y → x.res (c.side false) = y.res (c.side false) →
    (∀ k, x.res (c.tooth k) = y.res (c.tooth k)) → x = y

/-- Such data come from a right value. -/
def Comb (T : Code c.sq) : Prop := ∀ {t : Tm S} {x : Value c} {E : c.corners → Value (c.on Bool)},
  (T.res (c.side false)).Rt _ (.id _) t x → (∀ k, (T.res (c.tooth k)).Rt _ (.id _) t (E k)) →
    (∀ k, (E k).res (c.tip false) = x.res (c.dot k)) →
      ∃ y, T.Rt _ (.id _) t y ∧ y.res (c.side false) = x ∧ ∀ k, y.res (c.tooth k) = E k

/-- A right value on one side of a code over two copies of the corners extends to both, by constant
data. -/
def Ext (T : Code c.sq) : Prop := ∀ (e : Bool) {t : Tm S} {x : Value c},
  (T.res (c.side e)).Rt c (.id c) t x → ∃ y, T.Rt _ (.id _) t y ∧ y.res (c.side e) = x ∧ y.Flat

/-- Such an extension is unique. -/
def ExtUnique (T : Code c.sq) : Prop := ∀ (e : Bool) {t : Tm S} {x y : Value c.sq},
  T.Rt _ (.id _) t x → T.Rt _ (.id _) t y → x.Flat → y.Flat → x.res (c.side e) = y.res (c.side e) →
    x = y

section Path

variable {A : Ty S} {a b p : Tm S}

/-- Over `Δ.path a`, a right value is determined by its restrictions to one end and to single
corners. -/
def PathExt (h : c.world.Has a A) (hp : c.world.Has p (.id A a b)) (T : Code (c.path h)) : Prop :=
  ∀ {u : Tm S} {x y : Value (c.path h)}, T.Rt _ (.id _) u x → T.Rt _ (.id _) u y →
    x.res (c.at h hp) = y.res (c.at h hp) →
      (∀ k, x.res ((c.path h).dot k) = y.res ((c.path h).dot k)) → x = y

/-- A value of the end of a path lifts if it lifts at each corner. -/
def Full (h : c.world.Has a A) (hp : c.world.Has p (.id A a b)) (T : Code (c.path h)) : Prop :=
  ∀ {u : Tm S} {x : Value c} {L : c.corners → Value ((c.path h).on Unit)},
    (T.res (c.at h hp)).Rt c (.id c) (u.subst (inst₂ b p)) x →
    (∀ k, (T.res ((c.path h).dot k)).Rt _ (.id _) u (L k)) →
    (∀ k, (L k).res ((c.on Unit).at h hp) = x.res (c.dot k)) →
      ∃ Y, T.Rt _ (.id _) u Y ∧ Y.res (c.at h hp) = x ∧ ∀ k, Y.res ((c.path h).dot k) = L k

/-- A value of the end of a path lifts. -/
def Lift (h : c.world.Has a A) (hp : c.world.Has p (.id A a b)) (T : Code (c.path h)) : Prop :=
  ∀ {u : Tm S} {x : Value c}, (c.path h).world.Has u T.ty →
    (T.res (c.at h hp)).Rt c (.id c) (u.subst (inst₂ b p)) x →
      ∃ Y κ, IsLift h hp T (T.atEnd hp) u x Y κ

/-- There is at most one lift. -/
def Unique (h : c.world.Has a A) (hp : c.world.Has p (.id A a b)) (T : Code (c.path h)) : Prop :=
  ∀ {u : Tm S} {x : Value c} {Y Y' : Value (c.path h)} {κ κ' : Value c.sq},
    IsLift h hp T (T.atEnd hp) u x Y κ → IsLift h hp T (T.atEnd hp) u x Y' κ' → Y = Y' ∧ κ = κ'

end Path

end Code

/-- The statements, for all good codes of rank below `n`. -/
structure Below (S : Families.{u} X.graph) (n : Nat) : Prop where
  comb_ext : ∀ {c : Stage S} {T : Code c.sq}, T.Good → T.ty.rank < n → T.CombExt
  comb : ∀ {c : Stage S} {T : Code c.sq}, T.Good → T.ty.rank < n → T.Comb
  ext : ∀ {c : Stage S} {T : Code c.sq}, T.Good → T.ty.rank < n → T.Ext
  ext_unique : ∀ {c : Stage S} {T : Code c.sq}, T.Good → T.ty.rank < n → T.ExtUnique
  path_ext : ∀ {c : Stage S} {A : Ty S} {a b p : Tm S} (h : c.world.Has a A)
    (hp : c.world.Has p (.id A a b)) {T : Code (c.path h)}, T.Good → T.ty.rank < n → T.PathExt h hp
  full : ∀ {c : Stage S} {A : Ty S} {a b p : Tm S} (h : c.world.Has a A)
    (hp : c.world.Has p (.id A a b)) {T : Code (c.path h)}, T.Good → T.ty.rank < n → T.Full h hp
  lift : ∀ {c : Stage S} {A : Ty S} {a b p : Tm S} (h : c.world.Has a A)
    (hp : c.world.Has p (.id A a b)) {T : Code (c.path h)}, T.Good → T.ty.rank < n → T.Lift h hp
  unique : ∀ {c : Stage S} {A : Ty S} {a b p : Tm S} (h : c.world.Has a A)
    (hp : c.world.Has p (.id A a b)) {T : Code (c.path h)}, T.Good → T.ty.rank < n → T.Unique h hp

/-- A good code for which the statements hold, and also for all smaller codes. -/
def Code.Nice (T : Code c) : Prop := T.Good ∧ ∃ n, Below S n ∧ T.ty.rank < n

namespace Code.Nice

theorem good {T : Code c} (hT : T.Nice) : T.Good := hT.1

theorem res {T : Code c} (hT : T.Nice) (ρ : Map c' c) : (T.res ρ).Nice := by
  obtain ⟨g, n, N, h⟩ := hT; exact ⟨g.res ρ, n, N, by rwa [rank_res]⟩

theorem comb_ext {T : Code c.sq} (hT : T.Nice) : T.CombExt := by
  obtain ⟨g, n, N, h⟩ := hT; exact N.comb_ext g h

theorem comb {T : Code c.sq} (hT : T.Nice) : T.Comb := by
  obtain ⟨g, n, N, h⟩ := hT; exact N.comb g h

/-- **A right value on one side extends to both sides.** -/
theorem ext {T : Code c.sq} (hT : T.Nice) : T.Ext := by
  obtain ⟨g, n, N, h⟩ := hT; exact N.ext g h

/-- **The extension is unique.** -/
theorem ext_unique {T : Code c.sq} (hT : T.Nice) : T.ExtUnique := by
  obtain ⟨g, n, N, h⟩ := hT; exact N.ext_unique g h

section Path

variable {A : Ty S} {a b p : Tm S} (h : c.world.Has a A) (hp : c.world.Has p (.id A a b))
  {T : Code (c.path h)} (hT : T.Nice)
include hT

theorem path_ext : T.PathExt h hp := by obtain ⟨g, n, N, r⟩ := hT; exact N.path_ext h hp g r

/-- **A right value at the end of a path lifts, with given lifts at single corners.** -/
theorem full : T.Full h hp := by obtain ⟨g, n, N, r⟩ := hT; exact N.full h hp g r

/-- **A right value at the end of a path lifts to the path.** -/
theorem lift : T.Lift h hp := by obtain ⟨g, n, N, r⟩ := hT; exact N.lift h hp g r

/-- **The lift is unique.** -/
theorem lift_unique : T.Unique h hp := by obtain ⟨g, n, N, r⟩ := hT; exact N.unique h hp g r

end Path

end Code.Nice

end ComputationalPaths.DependentPath
