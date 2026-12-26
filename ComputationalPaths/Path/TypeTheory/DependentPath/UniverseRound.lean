/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseLoops
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseMaps
import ComputationalPaths.Path.TypeTheory.DependentPath.UniversePacked

/-!
# The step `packUnpack`

Let `w` be a right value of an element `x` of `code A`.

* `Code.IsSet.mv_unpack`: moving a value of an element along a path moves its unpacked value along
  the image of this path.
* `Code.IsSet.mv_eta`: the value of `pack A (unpack A x)`, moved along `packUnpack A x`, is `w`.
  This needs the triangle rule for codes, because the value of `pack` is made with `unpackPack`.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

/-- **Every path between two points of a type with a code has the same value.** -/
theorem Code.Rigid.id_value {T : Code c} (hT : T.Rigid) (hg : T.Good) {a b q : Tm S}
    {x y z : Value c} (h : (Code.id T a b x y).Rt c (.id c) q z) : z = .path (y.res c.pr) := by
  obtain ⟨-, z, rfl, r, e, -⟩ := Code.right_id.1 h
  rw [hT.link_eq hg r true, e]

namespace Code.IsSet

variable {T : Code c} (H : T.IsSet)
include H

theorem el_good : (el H.sys).Good := trivial

theorem el_rigid : (el H.sys).Rigid := H.el_good.rigid trivial

theorem el_res (ρ : Map c' c) : (el H.sys).res ρ = el (H.res ρ).sys := congrArg el (H.sys_res ρ)

theorem mv_unpack {s t q : Tm S} {w₀ w₁ y₀ y₁ : Value c}
    (m : (el H.sys).Mv s t q w₀ w₁) (h₀ : T.Packed s y₀ w₀) (h₁ : T.Packed t y₁ w₁) :
    T.Mv (.unpack T.ty s) (.unpack T.ty t) (Tm.map T.ty (.unpack T.ty.wk.wk (.var 1)) s t q)
      y₀ y₁ := by
  obtain ⟨h, hq, Y, κ, I, rfl⟩ := Code.mv_iff.1 m
  have hY : (el (H.res (c.back h)).sys).Rt _ (.id _) (.var 1) Y := by
    rw [← H.el_res]; exact I.rt
  obtain ⟨Z, hZ⟩ := (H.res (c.back h)).exists_packed hY
  have eY : Y.res (c.base h) = w₀ := by
    have := H.el_rigid.link_ends H.el_good I.cyl
    rw [I.start, I.end] at this; exact this
  have at_ : ∀ {t q : Tm S} (hq : c.world.Has q (.id (el H.sys).ty s t)),
      T.Packed t (Z.res (c.at h hq)) (Y.res (c.at h hq)) := fun hq => by
    have := hZ.res (c.at h hq)
    rwa [res_res, Stage.back_at, res_id] at this
  have e₀ : Z.res (c.base h) = y₀ := by
    have h₀' : T.Packed s y₀ (Y.res (c.base h)) := by rw [eY]; exact h₀
    exact (at_ (.refl h.regular.2 h)).inj h₀'
  have e₁ : Z.res (c.at h hq) = y₁ := (at_ hq).inj h₁
  have ew : ∀ {k} (t : Exp S k), t.subst (c.back h).sub = t.wk.wk := fun t =>
    World.Hom.subst_back t h
  have hZ' := hZ.unpacked
  rw [ty_res, ew] at hZ'
  have hu := hZ'.has
  rw [Map.subst_id, ty_res, ew] at hu
  have := H.rigid.mv_map H.good h hq hu hZ'
  rw [e₀, e₁] at this
  simpa only [Exp.subst, Exp.wk_wk_inst₂, inst₂_one] using this

/-- **The value of `pack A (unpack A x)`, moved along `packUnpack A x`, is the value of `x`.** -/
theorem mv_eta (hCT : S.CodeTriangle) {x : Tm S} {w : Value c}
    (hw : (el H.sys).Rt c (.id c) x w) :
    (el H.sys).Mv (.pack T.ty (.unpack T.ty x)) x (.packUnpack T.ty x)
      (T.packVal (.unpack T.ty x) (T.unpackVal x w)) w := by
  have k := H.unpackVal_spec hw
  have hy := k.unpacked
  have p := H.packVal_spec hy
  have hq : c.world.Has (.packUnpack T.ty x) (.id (el H.sys).ty (.pack T.ty (.unpack T.ty x)) x) :=
    .packUnpack H.uni H.code H.ty k.has
  have m := H.el_good.nice.move_spec hq p.right
  have r := H.el_good.nice.move_right hq p.right
  obtain ⟨y, h⟩ := H.exists_packed r
  have m₁ := H.mv_unpack m p h
  have hβ := H.beta_has hy
  have b := H.packVals_spec hy
  obtain ⟨b₀, b₁, b₂, b₃⟩ := b.spec H.good.nice hβ hy
  have m₂ := H.good.nice.move_spec hβ b₀
  rw [← b₂, H.rigid.link_ends H.good b₁, b₃] at m₂
  have hη := World.Has.unpackEta H.uni H.code H.ty k.has
  have e := H.rigid.mv_congr H.good (.codeTriangle H.uni hCT H.code H.ty k.has hη hβ) m₁ m₂
  subst e
  rw [h.unique k] at m
  exact m

end Code.IsSet

end ComputationalPaths.DependentPath
