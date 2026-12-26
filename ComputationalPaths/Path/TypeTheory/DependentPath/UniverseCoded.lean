/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseMeaning

/-!
# Elements of `code A` and their unpacked values

Let `T` be the code of a type `A` that has a point `code A` in the universe.  A value of an element
`t` of `code A` is the same as a value of `unpack A t`.  This is the relation
`T.Packed t y w`: the element `t` has the value `w` and `unpack A t` has the value `y`.

* `Packed.right`, `Packed.unpacked`: both values are right.
* `IsSet.packed`, `IsSet.exists_packed`: every right value on one side has a partner.
* `Packed.unique`, `Packed.inj`: only one.
* `Packed.res`: the relation commutes with restriction.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex CategoryTheory
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

namespace Code

namespace IsSet

variable {T : Code c} (H : T.IsSet) {t : Tm S} {y y' : Value c}

/-- The point `code A`. -/
abbrev point : PointOf c.world .univ := ⟨.code T.ty, H.has⟩

/-- The value of the point `code A`. -/
noncomputable def sys : SetsAt c := H.meaning H.point rfl

theorem sys_res (ρ : Map c' c) : (H.sys.res ρ.map).along ρ.fn = (H.res ρ).sys :=
  H.meaning_res H.point rfl ρ (H.res ρ).point (congrArg Exp.code (T.ty_res ρ)) rfl

theorem pt_sys : H.sys.pt.1 = .code T.ty := rfl

theorem rtU_id_iff : T.RtU _root_.id (.id c.world) t y ↔ T.Rt c (.id c) (.unpack T.ty t) y := by
  unfold RtU
  rw [show T.ty.subst (World.Hom.id c.world).sub = T.ty from Exp.subst_var _]; rfl

variable (hy : T.RtU _root_.id (.id c.world) t y)

include H hy in
theorem dot_right {Δ : World S X.rel} (θ : World.Hom Δ c.world) (k : c.corners) :
    T.RtU (fun _ : Unit => k) θ (t.subst θ.sub)
      (y.res (⟨θ, fun _ => k⟩ : Map (Δ.stage Unit) c)) := H.rtU_res hy θ fun _ => k

/-- The raw value of the element, if the value of its unpacking is `y`. -/
noncomputable def raw : EltVal.{u, max u 1} c.world c.corners := fun _ θ k =>
  ⟨_, H.copy (H.dot_right hy θ k)⟩

theorem raw_eq (ht : c.world.Has t (.el ((Exp.code T.ty).subst (World.Hom.id c.world).sub)))
    (k : c.corners) {Δ : World S X.rel} (θ : World.Hom Δ c.world) :
    H.raw hy Δ θ k = (H.sets H.point rfl fun _ : Unit => k).trace
      (ρ := World.Hom.into H.has (.id c.world) ht)
      (H.copy (H.rtU_part hy fun _ : Unit => k)) Δ θ := by
  refine congrArg (Sigma.mk _) (SmallCopy.mk_congr ?_)
  refine Eq.trans ?_ (congrArg (Value.res · _) (SmallCopy.val_mk _ _)).symm
  rw [Value.res_res]; rfl

theorem raw_right (ht : c.world.Has t (.el (.code T.ty))) :
    IsElt H.sys (.id c.world) _root_.id t (H.raw hy) := by
  have ht' : c.world.Has t (.el ((Exp.code T.ty).subst (World.Hom.id c.world).sub)) := by
    rwa [show (Exp.code T.ty).subst (World.Hom.id c.world).sub = _ from Exp.subst_var _]
  refine ⟨World.Hom.into H.has (.id c.world) ht', rfl,
    fun k => H.copy (H.rtU_part hy fun _ : Unit => k), fun k l => ?_, ?_⟩
  · exact H.arrow_mk H.point rfl (g := World.Hom.into H.has (.id c.world) ht') _root_.id hy k l
  · funext Δ θ k; exact H.raw_eq hy ht' k θ

theorem raw_inj (hy' : T.RtU _root_.id (.id c.world) t y') (e : H.raw hy = H.raw hy') :
    y = y' := by
  obtain ⟨k⟩ := c.ne
  have := congrFun (congrFun (congrFun e c.world) (.id c.world)) k
  have := SmallCopy.mk_inj (eq_of_heq (Sigma.mk.inj this).2)
  exact H.rtU_ext hy hy' k this

theorem raw_res (ρ : Map c' c) (hy' : (T.res ρ).RtU _root_.id (.id c'.world) (t.subst ρ.sub)
    (y.res ρ)) : (H.raw hy).res ρ.map ρ.fn = (H.res ρ).raw hy' := by
  funext Δ θ k
  refine SmallCopy.elem_eq (funext fun x => propext ?_) _ _ ?_
  · rw [rtU_iff, Exp.subst_subst]; rfl
  · rw [Value.res_res]; rfl

theorem exists_raw {w : EltVal.{u, max u 1} c.world c.corners}
    (h : IsElt H.sys (.id c.world) _root_.id t w) :
    ∃ (y : Value c) (hy : T.RtU _root_.id (.id c.world) t y), w = H.raw hy := by
  have ht := h.has
  obtain ⟨g, eg, p, hp, rfl⟩ := _root_.id h
  obtain rfl : g = World.Hom.into H.has (.id c.world) ht := World.Hom.ext eg
  obtain ⟨k⟩ := c.ne
  obtain ⟨x₀, hx₀, e₀⟩ := SmallCopy.exists_mk (hs := H.small _ _ _) (p k)
  obtain ⟨y, hy, rfl⟩ := H.rtU_exists (i := _root_.id) k hx₀
  refine ⟨y, hy, h.ext_at (H.raw_right hy ?_) k fun Δ θ => ?_⟩
  · rwa [show H.sys.pt.1.subst (World.Hom.id c.world).sub = _ from Exp.subst_var _] at ht
  · exact (congrArg (fun z => (H.sys.sys k).trace z Δ θ) e₀).trans (H.raw_eq hy ht k θ).symm

end IsSet

/-- **The element `t` of `code A` has the value `w` and `unpack A t` has the value `y`.** -/
def Packed (T : Code c) (t : Tm S) (y w : Value c) : Prop :=
  ∃ (H : T.IsSet) (hy : T.RtU _root_.id (.id c.world) t y),
    c.world.Has t (.el (.code T.ty)) ∧ w = .elt (H.raw hy)

variable {T : Code c} {t : Tm S} {y y' w w' : Value c}

theorem Packed.isSet (h : T.Packed t y w) : T.IsSet := h.1

theorem Packed.has (h : T.Packed t y w) : c.world.Has t (.el (.code T.ty)) := h.2.2.1

theorem Packed.unpacked (h : T.Packed t y w) : T.Rt c (.id c) (.unpack T.ty t) y :=
  IsSet.rtU_id_iff.1 h.2.1

theorem Packed.right (h : T.Packed t y w) : (el h.isSet.sys).Rt c (.id c) t w := by
  obtain ⟨H, hy, ht, rfl⟩ := h
  exact ⟨_, rfl, H.raw_right hy ht⟩

theorem Packed.unique (h : T.Packed t y w) (h' : T.Packed t y w') : w = w' := by
  obtain ⟨H, hy, ht, rfl⟩ := h
  obtain ⟨H', hy', ht', rfl⟩ := h'
  rfl

theorem Packed.inj (h : T.Packed t y w) (h' : T.Packed t y' w) : y = y' := by
  obtain ⟨H, hy, ht, rfl⟩ := h
  obtain ⟨H', hy', ht', e⟩ := h'
  exact H.raw_inj hy hy' (Value.elt.inj e)

theorem Packed.res (h : T.Packed t y w) (ρ : Map c' c) :
    (T.res ρ).Packed (t.subst ρ.sub) (y.res ρ) (w.res ρ) := by
  obtain ⟨H, hy, ht, rfl⟩ := h
  have hy' : (T.res ρ).RtU _root_.id (.id c'.world) (t.subst ρ.sub) (y.res ρ) :=
    IsSet.rtU_iff ρ |>.2 (by rw [World.Hom.comp_id]; exact H.rtU_res hy ρ.map ρ.fn)
  refine ⟨H.res ρ, hy', ?_, congrArg Value.elt (H.raw_res hy ρ hy')⟩
  rw [ty_res]; exact ht.sub ρ.map

theorem IsSet.packed (H : T.IsSet) (ht : c.world.Has t (.el (.code T.ty)))
    (hy : T.Rt c (.id c) (.unpack T.ty t) y) : ∃ w, T.Packed t y w :=
  ⟨_, H, IsSet.rtU_id_iff.2 hy, ht, rfl⟩

theorem IsSet.exists_packed (H : T.IsSet) (hw : (el H.sys).Rt c (.id c) t w) :
    ∃ y, T.Packed t y w := by
  obtain ⟨w, rfl, hw⟩ := hw
  have ht : c.world.Has t (.el (.code T.ty)) := by
    have e : H.sys.pt.1.subst (World.Hom.id c.world).sub = .code T.ty := Exp.subst_var _
    have := hw.has
    exact e ▸ this
  obtain ⟨y, hy, rfl⟩ := H.exists_raw hw
  exact ⟨y, H, hy, ht, rfl⟩

end Code

end ComputationalPaths.DependentPath
