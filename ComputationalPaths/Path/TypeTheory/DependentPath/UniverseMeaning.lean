/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseSmall

/-!
# The value of the point `code A`

The value of `code A` is a set for each corner: the right values of the terms `unpack A t` of `A` at
this corner (`Code.IsSet.meaning`).  Here `t` is an element of `code A`.  Every right value of `A`
at one corner belongs to exactly one right value at all corners, and this gives the bijections
between the sets.

So a value of an element `t` of `code A` is the same as a value of `unpack A t`.  The map from the
second to the first is `Code.IsSet.enc`; it is a bijection (`enc_right`, `enc_surj`, `enc_inj`) and
commutes with restriction (`enc_res`).
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex CategoryTheory
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u v w

/-! ## Small copies of sets -/

section Small

variable {α : Type v} {P P' : α → Prop}

/-- A small copy of the set of all `x` with the property `P`. -/
def SmallCopy (P : α → Prop) (_ : Small.{w} {x // P x}) : Type w := Shrink.{w} {x // P x}

namespace SmallCopy

/-- The copy of `x`. -/
noncomputable def mk {hs : Small.{w} {x // P x}} (x : α) (h : P x) : SmallCopy P hs :=
  equivShrink _ ⟨x, h⟩

theorem mk_inj {hs : Small.{w} {x // P x}} {x y : α} {h : P x} {h' : P y}
    (e : (mk x h : SmallCopy P hs) = mk y h') : x = y :=
  congrArg Subtype.val ((equivShrink _).injective e)

theorem mk_congr {hs : Small.{w} {x // P x}} {x y : α} {h : P x} {h' : P y} (e : x = y) :
    (mk x h : SmallCopy P hs) = mk y h' := by subst e; rfl

theorem exists_mk {hs : Small.{w} {x // P x}} (p : SmallCopy P hs) : ∃ x h, p = mk x h :=
  ⟨((equivShrink _).symm p).1, ((equivShrink _).symm p).2,
    ((equivShrink _).apply_symm_apply p).symm⟩

/-- The original. -/
noncomputable def val {hs : Small.{w} {x // P x}} (p : SmallCopy P hs) : α :=
  ((equivShrink _).symm p).1

theorem val_ok {hs : Small.{w} {x // P x}} (p : SmallCopy P hs) : P p.val :=
  ((equivShrink _).symm p).2

theorem mk_val {hs : Small.{w} {x // P x}} (p : SmallCopy P hs) : mk p.val p.val_ok = p :=
  (equivShrink _).apply_symm_apply p

theorem val_mk {hs : Small.{w} {x // P x}} (x : α) (h : P x) : (mk x h : SmallCopy P hs).val = x :=
  congrArg Subtype.val ((equivShrink {x // P x}).symm_apply_apply ⟨x, h⟩)

@[ext] theorem ext {hs : Small.{w} {x // P x}} {p q : SmallCopy P hs} (e : p.val = q.val) :
    p = q := by rw [← p.mk_val, ← q.mk_val]; exact mk_congr e

theorem type_eq {hs : Small.{w} {x // P x}} {hs' : Small.{w} {x // P' x}} (e : P = P') :
    SmallCopy P hs = SmallCopy P' hs' := by subst e; rfl

theorem mk_heq {hs : Small.{w} {x // P x}} {hs' : Small.{w} {x // P' x}} (e : P = P') {x y : α}
    (h : P x) (h' : P' y) (e' : x = y) :
    HEq (mk x h : SmallCopy P hs) (mk y h' : SmallCopy P' hs') := by subst e e'; rfl

theorem elem_eq {hs : Small.{w} {x // P x}} {hs' : Small.{w} {x // P' x}} (e : P = P') {x y : α}
    (h : P x) (h' : P' y) (e' : x = y) :
    (⟨SmallCopy P hs, mk x h⟩ : Elem.{w}) = ⟨SmallCopy P' hs', mk y h'⟩ := by subst e e'; rfl

theorem val_eq {hs : Small.{w} {x // P x}} {hs' : Small.{w} {x // P' x}} (e : P = P')
    {p : SmallCopy P hs} {q : SmallCopy P' hs'} (h : HEq p q) : p.val = q.val := by
  subst e; cases h; rfl

end SmallCopy

end Small

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

/-- The stage with the world `Δ` and the corners `K`. -/
abbrev World.stage (Δ : World S X.rel) (K : Type) [Nonempty K] : Stage S := ⟨Δ, K, inferInstance⟩

namespace Code

/-- `T` is a code of a type that has a point in the universe. -/
structure IsSet (T : Code c) : Prop where
  /-- The code is good. -/
  good : T.Good
  /-- The type has the form of a type with a code. -/
  code : T.ty.HasCode
  /-- There is a universe. -/
  uni : S.Universe
  /-- The type is a type. -/
  ty : Derivable X.rel (.ty c.world.ctx T.ty)

/-- `x` is a right value of `unpack T.ty t` over the world `Δ`, at the corners `i`. -/
def RtU (T : Code c) {K : Type} [Nonempty K] (i : K → c.corners) {Δ : World S X.rel}
    (θ : World.Hom Δ c.world) (t : Tm S) (x : Value (Δ.stage K)) : Prop :=
  T.Rt (Δ.stage K) ⟨θ, i⟩ (.unpack (T.ty.subst θ.sub) t) x

theorem Rt.cast_map {T : Code c} {ρ ρ' : Map c' c} {t t' : Tm S} {x : Value c'}
    (h : T.Rt c' ρ t x) (e : ρ = ρ') (e' : t = t') : T.Rt c' ρ' t' x := by subst e e'; exact h

namespace IsSet

variable {T : Code c} (H : T.IsSet)
include H

/-- The type has a point in the universe. -/
theorem has : c.world.Has (.code T.ty) .univ := .code H.uni H.code H.ty

theorem res (ρ : Map c' c) : (T.res ρ).IsSet where
  good := H.good.res ρ
  code := by rw [ty_res]; exact H.code.subst _
  uni := H.uni
  ty := by rw [ty_res]; exact H.ty.subStable _ _ c'.world.ok ρ.map.ok

theorem rigid : T.Rigid := H.good.rigid H.code

section Set

variable {K K' : Type} [Nonempty K] [Nonempty K'] {i : K → c.corners} {Δ Δ' : World S X.rel}
  {θ : World.Hom Δ c.world} {t : Tm S}

theorem small (i : K → c.corners) (θ : World.Hom Δ c.world) (t : Tm S) :
    Small.{max u 1} {x // T.RtU i θ t x} := H.good.small H.code.isSmall _ _ _

theorem rtU_res {x : Value (Δ.stage K)} (h : T.RtU i θ t x) (σ : World.Hom Δ' Δ) (j : K' → K) :
    T.RtU (i ∘ j) (θ.comp σ) (t.subst σ.sub) (x.res (⟨σ, j⟩ : Map (Δ'.stage K') (Δ.stage K))) := by
  have := H.good.mono h (⟨σ, j⟩ : Map (Δ'.stage K') (Δ.stage K))
  refine Rt.cast_map this rfl ?_
  rw [World.Hom.subst_comp]; rfl

theorem rtU_part {x : Value (Δ.stage K)} (h : T.RtU i θ t x) (j : K' → K) :
    T.RtU (i ∘ j) θ t (x.res ((Δ.stage K).part j)) := by
  have := H.rtU_res h (.id Δ) j
  rwa [World.Hom.comp_id, show t.subst (World.Hom.id Δ).sub = t from Exp.subst_var _] at this

theorem rtU_ext {x y : Value (Δ.stage K)} (hx : T.RtU i θ t x) (hy : T.RtU i θ t y) (k : K)
    (h : x.res ((Δ.stage K).dot k) = y.res ((Δ.stage K).dot k)) : x = y :=
  (H.rigid.res (⟨θ, i⟩ : Map (Δ.stage K) c)).ext_dot (H.good.res _) k ((rt_res_id _ _).2 hx)
    ((rt_res_id _ _).2 hy) h

theorem rtU_exists (k : K) {x₀ : Value (Δ.stage Unit)}
    (h₀ : T.RtU (fun _ : Unit => i k) θ t x₀) :
    ∃ x : Value (Δ.stage K), T.RtU i θ t x ∧ x.res ((Δ.stage K).dot k) = x₀ := by
  obtain ⟨x, hx, e⟩ := (H.rigid.res (⟨θ, i⟩ : Map (Δ.stage K) c)).exists_dot (H.good.res _)
    (t := .unpack (T.ty.subst θ.sub) t) (x₀ := x₀) k (by
      rw [res_res, rt_res_id]
      exact Rt.cast_map h₀ (Map.ext (World.Hom.comp_id _).symm rfl) rfl)
  exact ⟨x, (rt_res_id _ _).1 hx, e⟩

/-- The copy of a right value. -/
noncomputable def copy {i : K → c.corners} {θ : World.Hom Δ c.world} {t : Tm S}
    {x : Value (Δ.stage K)} (h : T.RtU i θ t x) : SmallCopy (T.RtU i θ t) (H.small i θ t) :=
  .mk x h

variable (a : PointOf c.world .univ) (ea : a.1 = .code T.ty)

include ea in
omit [Nonempty K] in
theorem unpack_has (g : World.Hom Δ (c.world.elems a.2)) :
    Δ.Has (.unpack (T.ty.subst ((World.Hom.drop _).comp g).sub) (g.sub 0))
      (T.ty.subst ((World.Hom.drop _).comp g).sub) := by
  obtain ⟨ht, -⟩ := World.Hom.eq_into a.2 g
  have e : a.1.subst ((World.Hom.drop _).comp g).sub = _ :=
    congrArg (Exp.subst · ((World.Hom.drop _).comp g).sub) ea
  refine .unpack H.uni (H.code.subst _) (H.ty.subStable _ _ Δ.ok ((World.Hom.drop _).comp g).ok) ?_
  exact cast (congrArg (fun a => Δ.Has (g.sub 0) (.el a)) e) ht

/-- The set of the right values of `unpack A t` at the corners `i`, for all elements `t`. -/
noncomputable def sets (i : K → c.corners) : SetSystem.{u, max u 1} (c.world.elems a.2) where
  el {Δ} g := SmallCopy (T.RtU (K := K) (Δ := Δ) i ((World.Hom.drop _).comp g) (g.sub 0))
    (H.small _ _ _)
  res {Δ Δ' g _} σ h x := .mk (x.val.res (⟨σ, _root_.id⟩ : Map (Δ'.stage K) (Δ.stage K))) (by
    subst h; exact H.rtU_res x.val_ok σ _root_.id)
  res_id {_ g} h x := by
    refine Eq.trans ?_ x.mk_val
    congr 1; exact Value.res_id _
  res_res σ τ h h' h'' x := by
    congr 1
    rw [SmallCopy.val_mk]; exact Value.res_res _ _ _
  bij {Δ A b b' p} h hp g := by
    let R : Map ((Δ.stage K).path h) c := ⟨(World.Hom.drop _).comp g, i⟩
    constructor
    · intro x y e
      obtain ⟨x, hx, rfl⟩ := x.exists_mk
      obtain ⟨y, hy, rfl⟩ := y.exists_mk
      have e := SmallCopy.mk_inj e
      rw [SmallCopy.val_mk, SmallCopy.val_mk] at e
      congr 1
      exact (H.rigid.res R).path_ext (c := Δ.stage K) hp (H.good.res _) ((rt_res_id _ _).2 hx)
        ((rt_res_id _ _).2 hy) e
    · intro y
      obtain ⟨y, hy, rfl⟩ := y.exists_mk
      obtain ⟨x, hx, e⟩ := (H.rigid.res R).path_exists (c := Δ.stage K) hp (H.good.res _)
        (u := .unpack (T.ty.subst ((World.Hom.drop _).comp g).sub) (g.sub 0)) (x := y)
        (by rw [ty_res]; exact H.unpack_has a ea g) (by
          rw [res_res, rt_res_id]
          refine Rt.cast_map hy (Map.ext (World.Hom.assoc _ _ _).symm rfl) ?_
          exact congrArg (Exp.unpack · _) (Exp.subst_subst T.ty
            ((World.Hom.drop _).comp g).sub (World.Hom.at h hp).sub).symm)
      exact ⟨.mk x ((rt_res_id _ _).1 hx), SmallCopy.mk_congr
        ((congrArg (fun z : Value ((Δ.stage K).path h) => z.res ((Δ.stage K).at h hp))
          (SmallCopy.val_mk _ _)).trans e)⟩

/-- Restriction of right values to some corners. -/
noncomputable def toPart (i : K → c.corners) (j : K' → K) :
    H.sets a ea i ⟶ H.sets a ea (i ∘ j) where
  fn {Δ _} x := .mk (x.val.res ((Δ.stage K).part j)) (H.rtU_part x.val_ok j)
  res σ h x := by
    subst h
    refine SmallCopy.mk_congr ?_
    refine (congrArg (Value.res · _) (SmallCopy.val_mk _ _)).trans (Eq.trans ?_
      (congrArg (Value.res · _) (SmallCopy.val_mk _ _)).symm)
    rw [Value.res_res, Value.res_res]
    exact congrArg x.val.res (Map.ext (World.Hom.comp_id σ) rfl)
  bij {Δ} g := by
    let k : K' := Classical.arbitrary K'
    constructor
    · intro x y e
      have e := SmallCopy.mk_inj e
      refine SmallCopy.ext (hs := H.small _ _ _)
        (H.rtU_ext (SmallCopy.val_ok (hs := H.small _ _ _) x)
        (SmallCopy.val_ok (hs := H.small _ _ _) y) (j k) ?_)
      have := congrArg (Value.res · ((Δ.stage K').dot k)) e
      rw [Value.res_res, Value.res_res] at this
      exact this
    · intro y
      obtain ⟨x, hx, e⟩ := H.rtU_exists (j k) (H.rtU_part y.val_ok fun _ : Unit => k)
      refine ⟨H.copy hx, (SmallCopy.mk_congr ?_).trans (SmallCopy.mk_val (hs := H.small _ _ _) y)⟩
      refine (congrArg (Value.res · ((Δ.stage K).part j))
        (SmallCopy.val_mk (hs := H.small _ _ _) x hx)).trans ?_
      refine H.rtU_ext (H.rtU_part hx j) (SmallCopy.val_ok (hs := H.small _ _ _) y) k ?_
      rw [Value.res_res]; exact e

/-- **The value of `code A`.** -/
noncomputable def meaning : SetsAt c :=
  .star (a := a) (H.sets a ea _root_.id) (fun k => H.sets a ea fun _ : Unit => k)
    fun k => H.toPart a ea _root_.id fun _ : Unit => k

/-- The bijection between the sets at two corners sends a right value at one corner to the right
value at the other corner that belongs to the same right value at several corners. -/
theorem arrow_mk {g : World.Hom Δ (c.world.elems a.2)} (i : K → c.corners)
    {z : Value (Δ.stage K)} (hz : T.RtU i ((World.Hom.drop _).comp g) (g.sub 0) z) (k l : K) :
    ((H.meaning a ea).arrow (i k) (i l)).fn (ρ := g)
      (H.copy (H.rtU_part hz fun _ : Unit => k)) = H.copy (H.rtU_part hz fun _ : Unit => l) := by
  obtain ⟨w, hw, e⟩ := H.rtU_exists (i := _root_.id) (i k) (H.rtU_part hz fun _ : Unit => k)
  have e' : w.res ((Δ.stage c.corners).part i) = z := by
    refine H.rtU_ext (H.rtU_part hw i) hz k ?_
    rw [Value.res_res]; exact e
  let w' : (H.sets a ea _root_.id).el g := H.copy hw
  have h : ∀ k : K, (H.toPart a ea _root_.id fun _ : Unit => i k).fn w' =
      H.copy (H.rtU_part hz fun _ : Unit => k) := fun k => by
    refine SmallCopy.mk_congr
      ((congrArg (Value.res · ((Δ.stage c.corners).part fun _ : Unit => i k))
      (SmallCopy.val_mk (hs := H.small _ _ _) w hw)).trans ?_)
    rw [← e', Value.res_res]; rfl
  rw [← h k, ← h l]
  let p := fun k => H.toPart a ea _root_.id fun _ : Unit => k
  have : p (i k) ≫ (inv (p (i k)) ≫ p (i l)) = p (i l) := IsIso.hom_inv_id_assoc _ _
  exact congrArg (fun φ : H.sets a ea _root_.id ⟶ H.sets a ea fun _ : Unit => i l => φ.fn w') this

end Set

/-! ### Restriction -/

section Restriction

variable {K : Type} [Nonempty K] {Δ : World S X.rel}

omit H in
theorem rtU_iff (ρ : Map c' c) {i : K → c'.corners} {θ : World.Hom Δ c'.world} {t : Tm S}
    {x : Value (Δ.stage K)} :
    (T.res ρ).RtU i θ t x ↔ T.RtU (ρ.fn ∘ i) (ρ.map.comp θ) t x := by
  have e : (T.res ρ).ty.subst θ.sub = T.ty.subst (ρ.map.comp θ).sub := by
    rw [ty_res]; exact Exp.subst_subst _ _ _
  unfold RtU
  rw [rt_res, e]; rfl

variable (a : PointOf c.world .univ) (ea : a.1 = .code T.ty)

omit H in
theorem prop_res (ρ : Map c' c) (a' : PointOf c'.world .univ) (e : a'.1 = a.1.subst ρ.sub)
    (i : K → c'.corners) (g : World.Hom Δ (c'.world.elems a'.2)) :
    T.RtU (ρ.fn ∘ i) ((World.Hom.drop _).comp ((World.Hom.elemsMap a.2 ρ.map a'.2 e).comp g))
        (((World.Hom.elemsMap a.2 ρ.map a'.2 e).comp g).sub 0) =
      (T.res ρ).RtU i ((World.Hom.drop _).comp g) (g.sub 0) := by
  funext x
  refine propext (Iff.trans (iff_of_eq ?_) (rtU_iff ρ).symm)
  have e₀ : ((World.Hom.elemsMap a.2 ρ.map a'.2 e).comp g).sub 0 = g.sub 0 := by
    have := congrFun (World.Hom.elemsMap_sub a.2 ρ.map a'.2 e) 0
    exact congrArg (fun t : Tm S => t.subst g.sub) this
  have e₁ : (World.Hom.drop _).comp ((World.Hom.elemsMap a.2 ρ.map a'.2 e).comp g) =
      ρ.map.comp ((World.Hom.drop _).comp g) := by
    rw [← World.Hom.assoc, ← World.Hom.assoc]; rfl
  rw [e₀, e₁]

theorem sets_res (ρ : Map c' c) (a' : PointOf c'.world .univ) (e : a'.1 = a.1.subst ρ.sub)
    (ea' : a'.1 = .code (T.res ρ).ty) (i : K → c'.corners) :
    (SetSystem.pull (World.Hom.elemsMap a.2 ρ.map a'.2 e)).obj (H.sets a ea (ρ.fn ∘ i)) =
      (H.res ρ).sets a' ea' i := by
  refine SetSystem.ext' (fun g => SmallCopy.type_eq (hs := H.small _ _ _)
    (hs' := (H.res ρ).small _ _ _) (prop_res a ρ a' e i g)) fun σ h x => ?_
  exact SmallCopy.mk_heq (hs := H.small _ _ _) (hs' := (H.res ρ).small _ _ _)
    (prop_res a ρ a' e i _) _ _ (congrArg (Value.res · _)
      (SmallCopy.val_eq (hs := H.small _ _ _) (hs' := (H.res ρ).small _ _ _)
        (prop_res a ρ a' e i _) (cast_heq _ x).symm))

/-- **The value of `code A` commutes with restriction.** -/
theorem meaning_res (ρ : Map c' c) (a' : PointOf c'.world .univ) (e : a'.1 = a.1.subst ρ.sub)
    (ea' : a'.1 = .code (T.res ρ).ty) :
    ((H.meaning a ea).res ρ.map).along ρ.fn = (H.res ρ).meaning a' ea' := by
  obtain rfl : a' = (meanings S X.rel).pt ρ.map a := Subtype.ext e
  have hs : ∀ k, (((H.meaning a ea).res ρ.map).along ρ.fn).obj k =
      ((H.res ρ).meaning _ ea').obj k := fun k => H.sets_res a ea ρ _ e ea' fun _ : Unit => k
  refine Corners.ext' rfl (fun k => heq_of_eq (hs k)) fun k l => ?_
  refine SetSystem.arrow_heq (hs k) (hs l) fun {Δ g} x y h => ?_
  obtain ⟨y₀, hy₀, rfl⟩ := SmallCopy.exists_mk (hs := (H.res ρ).small _ _ _) y
  obtain ⟨z, hz, rfl⟩ := (H.res ρ).rtU_exists (i := _root_.id) k hy₀
  have hz' := (prop_res a ρ _ e _root_.id g).symm ▸ hz
  obtain rfl : x = H.copy (H.rtU_part hz' fun _ : Unit => k) := eq_of_heq (h.trans
    (SmallCopy.mk_heq (prop_res a ρ _ e _ g).symm _ _ rfl))
  refine (heq_of_eq (H.arrow_mk a ea ρ.fn hz' k l)).trans (HEq.trans ?_
    (heq_of_eq ((H.res ρ).arrow_mk _ ea' _root_.id hz k l)).symm)
  exact SmallCopy.mk_heq (prop_res a ρ _ e _ g) _ _ rfl

end Restriction

end IsSet

end Code

end ComputationalPaths.DependentPath
