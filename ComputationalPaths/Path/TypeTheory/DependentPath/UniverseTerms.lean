/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.IdentityFamily
import ComputationalPaths.Path.TypeTheory.DependentPath.UniverseCoded

/-!
# Values for the terms of the universe

The values that `TermValue.lean` gives to the terms of the universe.  Each one is described by a
property that determines it.

* `Code.ofVal`: the code of `el a`, from the value of `a`.
* `Code.pointVal`: the value of `code A`.
* `Code.unpackVal`: the value of `unpack A t` belongs to the value of `t` (`Code.Packed`).
* `Code.packVals`, `Code.packVal`: the value of `unpack A (pack A a)` is the value of `a`, moved
  back along `unpackPack A a`, and the value of `pack A a` belongs to it.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

/-- The code of `el a`, if `a` has the value `x`. -/
def Code.ofVal : Value c → Code c
  | ⟨.uni, C⟩ => .el C
  | _ => .base

theorem Code.ofVal_uni (C : SetsAt c) : Code.ofVal (.uni C) = .el C := rfl

theorem Code.ofVal_res (x : Value c) (ρ : Map c' c) :
    Code.ofVal (x.res ρ) = (Code.ofVal x).res ρ := by
  obtain ⟨s, x⟩ := x
  cases s <;> rfl

instance : Nonempty (Value c) := ⟨.star⟩

instance : Nonempty (Tm S) := ⟨.var 0⟩

/-- The value with the property `P`, if there is one. -/
noncomputable def Value.the (P : Value c → Prop) : Value c := Classical.epsilon P

theorem Value.the_eq {P : Value c → Prop} {x : Value c} (h : P x) (u : ∀ y, P y → y = x) :
    Value.the P = x := u _ (Classical.epsilon_spec ⟨x, h⟩)

/-- The value of a function at the argument `a` with the value `v`. -/
noncomputable def Value.ap (x : Value c) (a : Tm S) (v : Value c) : Value c :=
  .the (x.App c (.id c) a v)

/-- The value and the link with the property `P`, if they exist. -/
noncomputable def Value.theLink (P : Value c → Value c.sq → Prop) : Value c × Value c.sq :=
  Classical.epsilon fun r => P r.1 r.2

theorem Value.theLink_eq {P : Value c → Value c.sq → Prop} {x : Value c} {l : Value c.sq}
    (h : P x l) (u : ∀ y m, P y m → y = x ∧ m = l) : Value.theLink P = (x, l) := by
  have : ∃ r : Value c × Value c.sq, P r.1 r.2 := ⟨(x, l), h⟩
  have := u _ _ (Classical.epsilon_spec this)
  exact Prod.ext this.1 this.2

namespace Code

open Classical in
/-- The value of the point `code A`, if `T` is the code of `A`. -/
noncomputable def pointVal (T : Code c) : Value c :=
  if H : T.IsSet then .uni H.sys else .star

theorem IsSet.pointVal_eq {T : Code c} (H : T.IsSet) : T.pointVal = .uni H.sys := dif_pos H

/-- The value of `unpack A t`, if `t` has the value `w`. -/
noncomputable def unpackVal (T : Code c) (t : Tm S) (w : Value c) : Value c :=
  .the fun y => T.Packed t y w

/-- The value of `unpack A (pack A a)` and the link of the computation rule, if `a` has the value
`x`. -/
noncomputable def packVals (T : Code c) (a : Tm S) (x : Value c) : Value c × Value c.sq :=
  Value.theLink fun y l => IsBack T (.unpack T.ty (.pack T.ty a)) a (.unpackPack T.ty a) x y l

/-- The value of `pack A a`, if `a` has the value `x`. -/
noncomputable def packVal (T : Code c) (a : Tm S) (x : Value c) : Value c :=
  .the fun w => T.Packed (.pack T.ty a) (T.packVals a x).1 w

end Code

end ComputationalPaths.DependentPath
