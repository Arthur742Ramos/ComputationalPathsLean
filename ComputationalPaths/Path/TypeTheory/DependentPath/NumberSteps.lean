/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.TypeTheory.DependentPath.CodeParts

/-!
# The statements for numbers

The eight statements of `Below` for the code of the natural numbers.  The value of a number is a
numeral `n` with a path to it.  The path itself is not a part of the value, so links are constant.
-/

namespace ComputationalPaths.DependentPath

open TypedPath Judgement World TwoComplex
open DependentPath (cons inst inst₂)
open Stage (Map)

universe u

variable {X : TwoComplex.{u}} {S : Families.{u} X.graph} {c c' : Stage S}

namespace Code

variable {A : Ty S} {a b p : Tm S} {h : c.world.Has a A} {hp : c.world.Has p (.id A a b)}

/-- The right values of a number. -/
theorem right_nat {ρ : Map c' c} {t : Tm S} {x : Value c'} : (nat : Code c).Rt c' ρ t x ↔
    ∃ n, x = .num n ∧ ∃ p, c'.world.Has p (.id .nat (numeral S n) t) := Iff.rfl

/-- Two right values of numbers are equal if their restrictions are. -/
theorem nat_ext {c₁ c₂ c₃ : Stage S} {ρ : Map c₁ c} {ρ' : Map c₁ c₂} {t t' : Tm S}
    {x y : Value c₁} (hx : (nat : Code c).Rt c₁ ρ t x) (hy : (nat : Code c₂).Rt c₁ ρ' t' y)
    {σ : Map c₃ c₁} (h : x.res σ = y.res σ) : x = y := by
  obtain ⟨m, rfl, -⟩ := hx
  obtain ⟨n, rfl, -⟩ := hy
  exact congrArg Value.num (Value.num.inj h)

theorem combExt_nat : (nat : Code c.sq).CombExt := fun hx hy h _ => nat_ext hx hy h

theorem comb_nat : (nat : Code c.sq).Comb := by
  rintro t _ E ⟨n, rfl, p, hp⟩ hE e
  refine ⟨.num n, ⟨n, rfl, p, hp⟩, rfl, fun k => ?_⟩
  obtain ⟨m, h, -⟩ := hE k
  have := e k
  rw [h] at this ⊢
  exact congrArg Value.num (Value.num.inj this).symm

theorem ext_nat : (nat : Code c.sq).Ext := by
  rintro e t _ ⟨n, rfl, p, hp⟩
  exact ⟨.num n, ⟨n, rfl, p, hp⟩, rfl, trivial⟩

theorem extUnique_nat : (nat : Code c.sq).ExtUnique := fun _ _ _ _ hx hy _ _ h => nat_ext hx hy h

theorem pathExt_nat : (nat : Code (c.path h)).PathExt h hp := fun hx hy h _ => nat_ext hx hy h

theorem full_nat : (nat : Code (c.path h)).Full h hp := by
  rintro u _ L ⟨n, rfl, -⟩ HL e
  have key : ∀ k, L k = .num n := fun k => by
    obtain ⟨m, h, -⟩ := HL k
    have := e k
    rw [h] at this ⊢
    exact congrArg Value.num (Value.num.inj this)
  obtain ⟨m, h, q, hq⟩ := HL c.ne.some
  rw [key] at h
  obtain rfl := Value.num.inj h
  exact ⟨.num n, ⟨n, rfl, q, hq⟩, rfl, fun k => (key k).symm⟩

/-- **A path from a numeral at an end of a path comes from one over the path.** -/
theorem lift_nat : (nat : Code (c.path h)).Lift h hp := by
  rintro u _ hu ⟨n, rfl, q, hq⟩
  have hn : (c.path h).world.Has (numeral S n) .nat :=
    .numeral hq.regular.2.id_inv.1.nat_inv (World.path c.world h).ok n
  obtain ⟨r, hr, -⟩ := (World.Hom.IsEquiv.at h hp).lift
    (B := .id .nat (numeral S n) u) (c := q) (.id hu.regular.2 hn hu) (by
      rw [Exp.subst, Exp.subst, numeral_subst]; exact hq)
  exact ⟨.num n, .num n, ⟨n, rfl, r, hr⟩, ⟨n, rfl, q, hq⟩, rfl, rfl, trivial⟩

theorem unique_nat : (nat : Code (c.path h)).Unique h hp := by
  intro u x Y Y' κ κ' H H'
  have e : κ = κ' := nat_ext H.cyl H'.cyl (H.end.trans H'.end.symm)
  exact ⟨nat_ext H.right H'.right (H.start.symm.trans ((congrArg (Value.res · _) e).trans
    H'.start)), e⟩

end Code

end ComputationalPaths.DependentPath
