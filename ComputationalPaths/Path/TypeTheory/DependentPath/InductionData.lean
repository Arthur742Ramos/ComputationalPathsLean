/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.Carry
import ComputationalPaths.Path.TypeTheory.DependentPath.CodeLemmas

/-!
# The data of a path induction

* `IsRefl T a x κ`: the link `κ` is the value of `refl a`, if `x` is the value of `a`.
* `Family c`: a type `C` that depends on an end `y` and a path from `a` to `y`, with its codes at
  all values of `y` and of the path.
* `Family.over`: the code of `C` over the path variable, and `Family.along`: the code of `C` along
  the value of a path.  One side of it is the code at the end of the path, and the other side is a
  restriction of the code over the path variable.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' c'' : Stage S}

/-! ## The value of a trivial path -/

/-- `Y` is the lift of the value `x` of `a` to the end variable of `Δ.path a`, and `κ` is the link
from its start to `x`. -/
def IsRefl {A : Ty S} {a : Tm S} (h : c.world.Has a A) (T : Code c) (x : Value c)
    (Y : Value (c.path h)) (κ : Value c.sq) : Prop :=
  IsLift h (.refl h.regular.2 h) (T.res (c.back h)) (T.res c.pr) (.var 1) x Y κ

theorem Stage.end_ok {A : Ty S} {a : Tm S} (h : c.world.Has a A) {T : Code c} (hA : T.ty = A) :
    (c.path h).world.Has (.var 1) (T.res (c.back h)).ty := by
  rw [Code.ty_res, hA]
  have := World.Hom.end_ok h
  rwa [← World.Hom.subst_back _ h] at this

namespace IsRefl

variable {A : Ty S} {a : Tm S} {h : c.world.Has a A} {T : Code c} {x : Value c}
  {Y Y' : Value (c.path h)} {κ κ' : Value c.sq}

theorem «exists» (hT : T.Good) (hA : T.ty = A) (hx : T.Rt c (.id c) a x) :
    ∃ Y κ, IsRefl h T x Y κ := by
  obtain ⟨Y, κ, H⟩ := (hT.res (c.back h)).lift h (.refl h.regular.2 h) (u := .var 1) (x := x)
    (Stage.end_ok h hA) (hx.cast (Code.back_at _ _ _))
  rw [Code.atEnd, ← Code.res_res, Code.back_at] at H
  exact ⟨Y, κ, H⟩

theorem unique (hT : T.Good) (H : IsRefl h T x Y κ) (H' : IsRefl h T x Y' κ') :
    Y = Y' ∧ κ = κ' := by
  rw [IsRefl, ← Code.atEnd_back T h (.refl h.regular.2 h)] at H H'
  exact (hT.res _).lift_unique h _ H H'

theorem res (hT : T.Good) (H : IsRefl h T x Y κ) (ρ : Map c' c) :
    IsRefl (h.sub ρ.map) (T.res ρ) (x.res ρ) (Y.res (Stage.over h ρ)) (κ.res ρ.sq) := by
  have := IsLift.res (hT.res _) (hT.res _) H ρ
  have e₁ : (T.res (c.back h)).res (Stage.over h ρ) = (T.res ρ).res (c'.back (h.sub ρ.map)) := by
    rw [Code.res_res, Stage.back_over, Code.res_res]
  have e₂ : (T.res c.pr).res ρ.sq = (T.res ρ).res c'.pr := by
    rw [Code.res_res, Stage.pr_comp, Code.res_res]
  rw [e₁, e₂] at this; exact this

theorem mv (hA : T.ty = A) (H : IsRefl h T x Y κ) {b p : Tm S} (hp : c.world.Has p (.id A a b)) :
    T.Mv a b p x (Y.res (c.at h hp)) := by
  subst hA; exact Code.mv_iff.2 ⟨h, hp, Y, κ, H, rfl⟩

/-- The value of `refl a` is right. -/
theorem path_right (hA : T.ty = A) (H : IsRefl h T x Y κ) :
    (Code.id T a a x x).Rt c (.id c) (.refl a) (.path κ) := by
  refine Code.right_id.2 ⟨hA ▸ .refl h.regular.2 h, κ, rfl, H.cyl, H.end, ?_⟩
  rw [H.start]; exact H.mv hA _

/-- Over the path variable `q` with the end `y`, the value `Y` of `y` is the value of `a`, moved
along `q`. -/
theorem mv_var (hT : T.Good) (hA : T.ty = A) (H : IsRefl h T x Y κ) :
    (T.res (c.back h)).Mv a.wk.wk (.var 1) (.var 0) (x.res (c.back h)) Y := by
  have e : ∀ {k} (t : Exp S k), t.subst (c.back h).sub = t.wk.wk := fun t =>
    World.Hom.subst_back t h
  have K := H.res hT (c.back h)
  have hp : (c.path h).world.Has (.var 0)
      (.id (A.subst (c.back h).sub) (a.subst (c.back h).sub) (.var 1)) := by
    rw [e, e]; exact World.Hom.path_ok h
  have := K.mv (by rw [Code.ty_res, hA]) hp
  rw [Value.res_res] at this
  rw [← e a]
  convert this using 1
  refine (Value.res_id Y).symm.trans (congrArg Y.res (Map.ext (World.Hom.ext ?_) rfl))
  change _ = fun i => ((Stage.over h (c.back h)).sub i).subst _
  rw [Stage.over_sub]
  funext i
  rcases i with _ | _ | i
  · rfl
  · rfl
  · change _ = (Exp.wk (Exp.wk ((c.back h).sub i))).subst (inst₂ (.var 1) (.var 0))
    rw [Exp.wk_wk_inst₂]; rfl

end IsRefl

/-! ## Families along a path -/

/-- The earlier of two corners. -/
def Stage.conn (c : Stage S) : Map c.sq.sq c.sq := ⟨.id _, fun x => (x.1.1, x.1.2 && x.2)⟩

theorem Stage.conn_side (e : Bool) : c.conn.comp (c.sq.side e) = c.bits false e :=
  Map.ext rfl (by funext ⟨k, x⟩; cases x <;> cases e <;> rfl)

theorem Stage.conn_first (e : Bool) : c.conn.comp (c.first e) = c.bits false e :=
  Map.ext rfl (by funext ⟨k, x⟩; cases x <;> cases e <;> rfl)

theorem Stage.conn_res (ρ : Map c' c) : c.conn.comp ρ.sq.sq = ρ.sq.comp c'.conn :=
  Map.ext (World.Hom.comp_id _).symm rfl

/-- A type that depends on the end `y` of a path from `a`, and on the path. -/
structure Family (c : Stage S) where
  /-- The type of `a`. -/
  ty : Ty S
  /-- The code of the type of `a`. -/
  code : Code c
  /-- The start of the path. -/
  pt : Tm S
  /-- The value of `a`. -/
  val : Value c
  /-- The dependent type, with two more variables. -/
  mot : Ty S
  /-- Its codes. -/
  fam : ∀ c' : Stage S, Map c' c → Tm S → Tm S → Value c' → Value c' → Code c'

namespace Family

/-- Restriction of a family. -/
noncomputable def res (D : Family c) (ρ : Map c' c) : Family c' where
  ty := D.ty.subst ρ.sub
  code := D.code.res ρ
  pt := D.pt.subst ρ.sub
  val := D.val.res ρ
  mot := D.mot.subst (lift (lift ρ.sub))
  fam c'' τ := D.fam c'' (ρ.comp τ)

/-- `y` and `q` have the right values `vy` and `vq`. -/
def At (D : Family c) (ρ : Map c' c) (y q : Tm S) (vy vq : Value c') : Prop :=
  (D.code.res ρ).Rt c' (.id c') y vy ∧
    (Code.id (D.code.res ρ) (D.pt.subst ρ.sub) y (D.val.res ρ) vy).Rt c' (.id c') q vq

/-- The parts of a family fit together. -/
structure Good (D : Family c) : Prop where
  /-- The code of the type of `a` is good. -/
  code : D.code.Good
  /-- It is a code of this type. -/
  ty : D.code.ty = D.ty
  /-- The value of `a` is right. -/
  val : D.code.Rt c (.id c) D.pt D.val
  /-- The dependent type is a type. -/
  mot : ∀ h : c.world.Has D.pt D.ty, Derivable X.rel (.ty (c.world.path h).ctx D.mot)
  /-- Its codes are good. -/
  fam : ∀ {c' : Stage S} {ρ : Map c' c} {y q : Tm S} {vy vq : Value c'}, D.At ρ y q vy vq →
    (D.fam c' ρ y q vy vq).Good
  /-- They are codes of this type. -/
  fam_ty : ∀ {c' : Stage S} {ρ : Map c' c} {y q : Tm S} {vy vq : Value c'}, D.At ρ y q vy vq →
    (D.fam c' ρ y q vy vq).ty = D.mot.subst (cons q (cons y ρ.sub))
  /-- They commute with restriction. -/
  fam_res : ∀ {c' : Stage S} {ρ : Map c' c} {y q : Tm S} {vy vq : Value c'}, D.At ρ y q vy vq →
    ∀ {c'' : Stage S} (τ : Map c'' c'), D.fam c'' (ρ.comp τ) (y.subst τ.sub) (q.subst τ.sub)
      (vy.res τ) (vq.res τ) = (D.fam c' ρ y q vy vq).res τ

variable {D : Family c}

theorem at_res {ρ : Map c' c} {τ : Map c'' c'} {y q : Tm S} {vy vq : Value c''} :
    (D.res ρ).At τ y q vy vq ↔ D.At (ρ.comp τ) y q vy vq := by
  simp only [At, res, Code.res_res, Value.res_res, Map.subst_comp]

theorem Good.has (hD : D.Good) : c.world.Has D.pt D.ty := by
  have := hD.val.has; rwa [Map.subst_id, hD.ty] at this

theorem mot_res (hD : D.Good) (ρ : Map c' c)
    (h : c'.world.Has (D.pt.subst ρ.sub) (D.ty.subst ρ.sub)) :
    Derivable X.rel (.ty (c'.world.path h).ctx (D.mot.subst (lift (lift ρ.sub)))) := by
  have := (hD.mot hD.has).subStable _ _ (c'.world.path h).ok
    (Stage.over hD.has ρ).map.ok
  rw [show (Stage.over hD.has ρ).map.sub = _ from Stage.over_sub hD.has ρ] at this
  exact this

theorem Good.res (hD : D.Good) (ρ : Map c' c) : (D.res ρ).Good where
  code := hD.code.res ρ
  ty := by rw [Family.res, Code.ty_res, hD.ty]
  val := hD.code.res_right hD.val ρ
  mot h := mot_res hD ρ h
  fam H := hD.fam (at_res.1 H)
  fam_ty H := (hD.fam_ty (at_res.1 H)).trans (by
    rw [Family.res, Exp.subst_subst]
    refine Exp.subst_congr _ ?_
    rintro (_ | _ | i)
    · rfl
    · rfl
    · change _ = (ρ.sub i).wk.wk.subst _
      rw [wk_subst_cons, wk_subst_cons]; rfl)
  fam_res H _ τ := by
    have := hD.fam_res (at_res.1 H) τ
    rw [Map.assoc] at this; exact this

/-! ### The family over the path variable, and along the value of a path -/

/-- The code of the family over the path variable, if `Y` is the value of the end variable. -/
noncomputable def over (D : Family c) (h : c.world.Has D.pt D.ty) (Y : Value (c.path h)) :
    Code (c.path h) :=
  D.fam _ (c.back h) (.var 1) (.var 0) Y (.path (Y.res (c.path h).pr))

/-- The code of the family along the value `z` of the path `q` from `a` to `b`. -/
noncomputable def along (D : Family c) (b q : Tm S) (z : Value c.sq) : Code c.sq :=
  D.fam _ c.pr b q z (.path (z.res c.conn))

section Points

variable {h : c.world.Has D.pt D.ty} {Y : Value (c.path h)} {κ z : Value c.sq} {b q : Tm S}
  {y : Value c} (hD : D.Good)
include hD

theorem Good.at_over (H : IsRefl h D.code D.val Y κ) :
    D.At (c.back h) (.var 1) (.var 0) Y (.path (Y.res (c.path h).pr)) := by
  refine ⟨H.right, Code.right_id.2 ⟨?_, _, rfl, ?_, ?_, ?_⟩⟩
  · rw [Code.ty_res, hD.ty, show D.ty.subst (c.back h).sub = _ from World.Hom.subst_back _ h,
      show D.pt.subst (c.back h).sub = _ from World.Hom.subst_back _ h]
    exact World.Hom.path_ok h
  · exact (hD.code.res _).res_var H.right rfl
  · rw [Value.res_res, Stage.pr_side, Value.res_id]
  · rw [Value.res_res, Stage.pr_side, Value.res_id,
      show D.pt.subst (c.back h).sub = _ from World.Hom.subst_back _ h]
    exact H.mv_var hD.code hD.ty

variable (hz : (Code.id D.code D.pt b D.val y).Rt c (.id c) q (.path z))
include hz

theorem Good.at_end : D.At (.id c) b q y (.path z) := by
  obtain ⟨-, z', e, r, e', -⟩ := Code.right_id.1 hz
  obtain rfl := Value.path.inj e
  refine ⟨?_, ?_⟩
  · rw [Code.res_id, ← e']
    exact ((hD.code.res _).res_var r (ρ := c.side true) rfl).cast (Code.pr_side _ _).symm
  · rw [Code.res_id, Map.subst_id, Value.res_id]; exact hz

theorem Good.at_along : D.At c.pr b q z (.path (z.res c.conn)) := by
  obtain ⟨hq, z', e, r, e', m⟩ := Code.right_id.1 hz
  obtain rfl := Value.path.inj e
  refine ⟨r, Code.right_id.2 ⟨?_, _, rfl, ?_, ?_, ?_⟩⟩
  · rw [Code.ty_res, Stage.sub_pr, Exp.subst_var, Exp.subst_var]; exact hq
  · exact ((hD.code.res c.pr).res_var r (ρ := c.conn) rfl).cast (by
      rw [Code.res_res, Code.res_res]; rfl)
  · rw [Value.res_res, Stage.conn_side, Stage.bits_id, Value.res_id]
  · rw [Value.res_res, Stage.conn_side, Stage.bits_same, ← Value.res_res]
    have := m.res hD.code c.pr
    simpa only [Stage.sub_pr, Exp.subst_var] using this

/-- At the end, the family along the value of `q` is the family at the value of `q`. -/
theorem Good.along_end : (D.along b q z).res (c.side true) = D.fam c (.id c) b q y (.path z) := by
  have := hD.fam_res (hD.at_along hz) (c.side true)
  obtain ⟨hq, z', e, r, e', m⟩ := Code.right_id.1 hz
  obtain rfl := Value.path.inj e
  rw [Stage.sub_side, Exp.subst_var, Exp.subst_var, Stage.pr_side, e'] at this
  rw [along, ← this]
  congr 1
  refine (Value.res_path _ _).trans (congrArg Value.path ?_)
  rw [Value.res_res, show (c.side true).sq = c.first true from rfl, Stage.conn_first,
    Stage.bits_id, Value.res_id]

/-- At the start, the family along the value of `q` is a restriction of the family over the path
variable. -/
theorem Good.along_start (H : IsRefl h D.code D.val Y κ) (hq : c.world.Has q (.id D.ty D.pt b)) :
    (D.along b q z).res (c.side false) = (D.over h Y).res (c.at h hq) := by
  have h₁ := hD.fam_res (hD.at_along hz) (c.side false)
  have h₂ := hD.fam_res (hD.at_over H) (c.at h hq)
  obtain ⟨-, z', e, r, e', m⟩ := Code.right_id.1 hz
  obtain rfl := Value.path.inj e
  have ez : z.res (c.side false) = Y.res (c.at h hq) := hD.code.mv_unique m (H.mv hD.ty hq)
  rw [Stage.sub_side, Exp.subst_var, Exp.subst_var, Stage.pr_side] at h₁
  rw [along, over, ← h₁, ← h₂, Stage.back_at, ez]
  congr 1
  refine (Value.res_path _ _).trans (Eq.trans (congrArg Value.path ?_) (Value.res_path _ _).symm)
  rw [Value.res_res, Value.res_res, show (c.side false).sq = c.first false from rfl,
    Stage.conn_first, Stage.bits_same, ← Value.res_res, ez, Value.res_res, Stage.pr_at]

theorem Good.along_good : (D.along b q z).Good := hD.fam (hD.at_along hz)

end Points

theorem Good.over_good (hD : D.Good) {h : c.world.Has D.pt D.ty} {Y : Value (c.path h)}
    {κ : Value c.sq} (H : IsRefl h D.code D.val Y κ) : (D.over h Y).Good := hD.fam (hD.at_over H)

theorem Good.over_ty (hD : D.Good) {h : c.world.Has D.pt D.ty} {Y : Value (c.path h)}
    {κ : Value c.sq} (H : IsRefl h D.code D.val Y κ) : (D.over h Y).ty = D.mot := by
  refine (hD.fam_ty (hD.at_over H)).trans (Eq.trans (Exp.subst_congr _ ?_) (Exp.subst_var _))
  rintro (_ | _ | i) <;> rfl

theorem over_res (hD : D.Good) {h : c.world.Has D.pt D.ty} {Y : Value (c.path h)}
    {κ : Value c.sq} (H : IsRefl h D.code D.val Y κ) (ρ : Map c' c) :
    (D.over h Y).res (Stage.over h ρ) = (D.res ρ).over (h.sub ρ.map) (Y.res (Stage.over h ρ)) := by
  rw [over, ← hD.fam_res (hD.at_over H), Stage.back_over, Stage.over_sub]
  refine congrArg _ ((Value.res_path _ _).trans (congrArg Value.path ?_))
  exact (Value.res_res Y _ _).trans ((congrArg Y.res (Stage.pr_comp (Stage.over h ρ))).trans
    (Value.res_res Y _ _).symm)

theorem along_res (hD : D.Good) {b q : Tm S} {y : Value c} {z : Value c.sq}
    (hz : (Code.id D.code D.pt b D.val y).Rt c (.id c) q (.path z)) (ρ : Map c' c) :
    (D.along b q z).res ρ.sq = (D.res ρ).along (b.subst ρ.sub) (q.subst ρ.sub) (z.res ρ.sq) := by
  rw [along, ← hD.fam_res (hD.at_along hz), Stage.pr_comp]
  refine congrArg _ ((Value.res_path _ _).trans (congrArg Value.path ?_))
  rw [Value.res_res, Value.res_res, Stage.conn_res]

end Family

end ComputationalPaths.DependentPath
