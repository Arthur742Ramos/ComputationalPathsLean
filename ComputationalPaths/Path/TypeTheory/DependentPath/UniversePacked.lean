/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseTerms

/-!
# The values of `pack` and `unpack`

Let `T` be the code of a type `A` with a point in the universe (`Code.IsSet`).

* `unpackVal_spec`, `packVals_spec`, `packVal_spec`: the values are there and have their property.
* `unpackVal_res`, `packVals_res`, `packVal_res`: they commute with restriction.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

namespace Code

variable {T : Code c} {t : Tm S} {x y w : Value c}

theorem Packed.unpackVal_eq (h : T.Packed t y w) : T.unpackVal t w = y :=
  Value.the_eq h fun _ h' => h'.inj h

namespace IsSet

variable (H : T.IsSet)

include H in
theorem unpackVal_spec (hw : (el H.sys).Rt c (.id c) t w) :
    T.Packed t (T.unpackVal t w) w := by
  obtain ⟨y, h⟩ := H.exists_packed hw
  rw [h.unpackVal_eq]; exact h

include H in
theorem unpackVal_res (hw : (el H.sys).Rt c (.id c) t w) (ρ : Map c' c) :
    (T.res ρ).unpackVal (t.subst ρ.sub) (w.res ρ) = (T.unpackVal t w).res ρ :=
  ((H.unpackVal_spec hw).res ρ).unpackVal_eq

variable (hx : T.Rt c (.id c) t x)
include hx

theorem term_has : c.world.Has t T.ty := by
  have := hx.has; rwa [Map.subst_id] at this

include H

theorem beta_has : c.world.Has (.unpackPack T.ty t) (.id T.ty (.unpack T.ty (.pack T.ty t)) t) :=
  .unpackPack H.uni H.code H.ty (term_has hx)

theorem packVals_spec : IsBack T (.unpack T.ty (.pack T.ty t)) t (.unpackPack T.ty t) x
    (T.packVals t x).1 (T.packVals t x).2 := by
  obtain ⟨y, l, h, -⟩ := IsBack.exists H.good.nice (H.beta_has hx) hx
  have : T.packVals t x = (y, l) := Value.theLink_eq h fun y' l' h' => h'.unique H.good.nice h
  rw [this]; exact h

theorem packVals_right : T.Rt c (.id c) (.unpack T.ty (.pack T.ty t)) (T.packVals t x).1 :=
  ((H.packVals_spec hx).spec H.good.nice (H.beta_has hx) hx).1

theorem packVals_res (ρ : Map c' c) : (T.res ρ).packVals (t.subst ρ.sub) (x.res ρ) =
    ((T.packVals t x).1.res ρ, (T.packVals t x).2.res ρ.sq) := by
  have h := (H.packVals_spec hx).res H.good.nice ρ
  refine Value.theLink_eq ?_ fun y' l' h' => h'.unique (H.res ρ).good.nice ?_
  all_goals rw [ty_res]; exact h

theorem exists_packVal : ∃ w, T.Packed (.pack T.ty t) (T.packVals t x).1 w :=
  H.packed (.pack H.uni H.code H.ty (term_has hx)) (H.packVals_right hx)

theorem packVal_spec : T.Packed (.pack T.ty t) (T.packVals t x).1 (T.packVal t x) := by
  obtain ⟨w, h⟩ := H.exists_packVal hx
  rw [packVal, Value.the_eq h fun _ h' => h'.unique h]; exact h

theorem packVal_res (ρ : Map c' c) :
    (T.res ρ).packVal (t.subst ρ.sub) (x.res ρ) = (T.packVal t x).res ρ := by
  have h : (T.res ρ).Packed (.pack (T.res ρ).ty (t.subst ρ.sub))
      ((T.res ρ).packVals (t.subst ρ.sub) (x.res ρ)).1 ((T.packVal t x).res ρ) := by
    rw [H.packVals_res hx, ty_res]; exact (H.packVal_spec hx).res ρ
  exact Value.the_eq h fun _ h' => h'.unique h

end IsSet

end Code

end ComputationalPaths.DependentPath
