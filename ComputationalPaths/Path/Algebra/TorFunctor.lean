/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Homotopy.HomologicalAlgebra
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.ZMod.Basic

/-!
# Tor Functor for Computational Paths

This module introduces bifunctors on pointed sets, with functoriality laws
witnessed by computational `Path`s. They are the form in which other modules take
a Tor functor as data; the definition itself doesn't mention resolutions. The
example is the smash product, the analogue of the tensor product. The last section
computes the group Tor₁ of two cyclic groups from a resolution.

## Key Definitions

- `TorFunctor`: bifunctor data on pointed sets with Path-based laws.
- `TorFunctor.trivial`: the trivial Tor functor landing in the one-point set.
- `TorFunctor.smash`: the smash product.
- `TorFunctor.smash_mk_eq_zero_iff`: a pair is zero in it exactly if one entry is.
- `torCyclic`: the group `Tor₁(ℤ/a, B)` for `a ≠ 0`.
- `torCyclic_card`: the order of `Tor₁(ℤ/a, ℤ/b)` is `gcd a b`, for small nonzero `a` and `b`.

## References

- Weibel, "An Introduction to Homological Algebra"
- Hatcher, "Algebraic Topology"
-/

namespace ComputationalPaths
namespace Path
namespace Algebra

open HomologicalAlgebra

universe u v w

/-! ## Tor functor data -/

-- The universes belong to different fields and are meant to be independent.
set_option linter.checkUnivs false in
/-- Tor bifunctor data on pointed sets, with functoriality witnessed by `Path`. -/
structure TorFunctor where
  /-- Object map. -/
  mapObj : PointedSet.{u} → PointedSet.{v} → PointedSet.{w}
  /-- Morphism map. -/
  mapMor : {A A' : PointedSet.{u}} → {B B' : PointedSet.{v}} →
      PointedHom A A' → PointedHom B B' → PointedHom (mapObj A B) (mapObj A' B')
  /-- Identity preservation (as a `Path`). -/
  map_id : ∀ A B,
      Path (mapMor (PointedHom.id A) (PointedHom.id B))
        (PointedHom.id (mapObj A B))
  /-- Composition preservation (as a `Path`). -/
  map_comp :
      ∀ {A A' A'' : PointedSet.{u}} {B B' B'' : PointedSet.{v}}
        (f : PointedHom A A') (g : PointedHom A' A'')
        (h : PointedHom B B') (k : PointedHom B' B''),
        Path (mapMor (PointedHom.comp g f) (PointedHom.comp k h))
          (PointedHom.comp (mapMor g k) (mapMor f h))

namespace TorFunctor

private noncomputable def torTrivialObj : PointedSet.{w} where
  carrier := PUnit
  zero := PUnit.unit

/-- The trivial Tor functor sending every pair to the one-point set. -/
noncomputable def trivial : TorFunctor.{u, v, w} where
  mapObj := fun _ _ => torTrivialObj
  mapMor := by
    intro A A' B B' f g
    exact PointedHom.id torTrivialObj
  map_id := by
    intro A B
    exact Path.stepChain rfl
  map_comp := by
    intro A A' A'' B B' B'' f g h k
    apply Path.stepChain
    simpa using (PointedHom.id_comp (PointedHom.id torTrivialObj)).symm

/-! ## The smash product -/

/-- Two pairs are identified if they are equal or if both have an entry that is zero. -/
def smashSetoid (A : PointedSet.{u}) (B : PointedSet.{v}) : Setoid (A.carrier × B.carrier) where
  r := fun x y => x = y ∨ ((x.1 = A.zero ∨ x.2 = B.zero) ∧ (y.1 = A.zero ∨ y.2 = B.zero))
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro x y (rfl | ⟨h, h'⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨h', h⟩
      trans := by
        rintro x y z (rfl | ⟨h, h'⟩) (rfl | ⟨k, k'⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨k, k'⟩
        · exact Or.inr ⟨h, h'⟩
        · exact Or.inr ⟨h, k'⟩ }

/-- The smash product of two pointed sets. -/
def smashObj (A : PointedSet.{u}) (B : PointedSet.{v}) : PointedSet.{max u v} where
  carrier := Quotient (smashSetoid A B)
  zero := Quotient.mk _ (A.zero, B.zero)

/-- The class of a pair is zero exactly if one of its entries is zero. -/
theorem smash_mk_eq_zero_iff {A : PointedSet.{u}} {B : PointedSet.{v}} (a : A.carrier)
    (b : B.carrier) :
    (Quotient.mk (smashSetoid A B) (a, b) : (smashObj A B).carrier) = (smashObj A B).zero ↔
      a = A.zero ∨ b = B.zero := by
  constructor
  · intro h
    rcases Quotient.exact h with h | h
    · exact Or.inl (_root_.congrArg Prod.fst h)
    · exact h.1
  · exact fun h => Quotient.sound (Or.inr ⟨h, Or.inl rfl⟩)

/-- The map of smash products. -/
def smashMap {A A' : PointedSet.{u}} {B B' : PointedSet.{v}} (f : PointedHom A A')
    (g : PointedHom B B') : PointedHom (smashObj A B) (smashObj A' B') where
  toFun := Quotient.map (fun x => (f.toFun x.1, g.toFun x.2)) (by
    rintro x y (rfl | ⟨h, h'⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨h.imp (fun e => ?_) (fun e => ?_), h'.imp (fun e => ?_) (fun e => ?_)⟩
      · show f.toFun x.1 = _
        rw [e, f.map_zero]
      · show g.toFun x.2 = _
        rw [e, g.map_zero]
      · show f.toFun y.1 = _
        rw [e, f.map_zero]
      · show g.toFun y.2 = _
        rw [e, g.map_zero])
  map_zero := Quotient.sound (Or.inr ⟨Or.inl f.map_zero, Or.inl rfl⟩)

/-- The smash product as a bifunctor. -/
noncomputable def smash : TorFunctor.{u, v, max u v} where
  mapObj := smashObj
  mapMor := smashMap
  map_id := fun _ _ => Path.stepChain (PointedHom.ext (funext (fun x =>
    Quotient.inductionOn x (fun _ => rfl))))
  map_comp := fun _ _ _ _ => Path.stepChain (PointedHom.ext (funext (fun x =>
    Quotient.inductionOn x (fun _ => rfl))))

/-- The two-element set with `false` as its zero. -/
def twoPoints : PointedSet.{0} := ⟨Bool, false⟩

/-- The smash product is not the trivial functor: a pair of nonzero elements is not zero, and a
map that is zero in one variable gives the zero map. -/
theorem smash_nontrivial :
    (Quotient.mk (smashSetoid twoPoints twoPoints) (true, true) :
        (smashObj twoPoints twoPoints).carrier) ≠ (smashObj twoPoints twoPoints).zero ∧
      ∀ x, (smashMap (PointedHom.id twoPoints) (zeroHom twoPoints twoPoints)).toFun x =
        (smashObj twoPoints twoPoints).zero := by
  constructor
  · intro h
    rcases (smash_mk_eq_zero_iff (A := twoPoints) (B := twoPoints) true true).1 h with h | h
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
  · intro x
    refine Quotient.inductionOn x (fun x => ?_)
    exact (smash_mk_eq_zero_iff _ _).2 (Or.inr rfl)

end TorFunctor

/-! ## Tor of cyclic groups -/

/-- The first Tor group of `ℤ/a` and a group `B`: the kernel of multiplication by `a` on `B`,
from the resolution `0 → ℤ → ℤ → ℤ/a → 0`.  The modulus has to be nonzero, because
multiplication by 0 is not injective on `ℤ`, so that this is no resolution for `a = 0`: the group
`ℤ/0 = ℤ` is free and its Tor group is zero, while the kernel is all of `B`. -/
def torCyclic (a : Nat) [NeZero a] (B : Type u) [AddCommGroup B] : AddSubgroup B :=
  (nsmulAddMonoidHom a).ker

/-- Its elements are those that `a` annihilates. -/
theorem mem_torCyclic (a : Nat) [NeZero a] {B : Type u} [AddCommGroup B] (x : B) :
    x ∈ torCyclic a B ↔ a • x = 0 :=
  Iff.rfl

/-- The order of `Tor₁(ℤ/a, ℤ/b)` is the greatest common divisor, here for the moduli from 1
to 8.  In particular it is symmetric. -/
theorem torCyclic_card : ∀ a ∈ List.range 8, ∀ b ∈ List.range 8,
    (Finset.univ.filter (fun x : ZMod (b + 1) => (a + 1) • x = 0)).card =
      Nat.gcd (a + 1) (b + 1) := by
  decide +kernel

/-- For a homomorphism the maps of Tor groups are its restrictions. -/
def torCyclicMap (a : Nat) [NeZero a] {B C : Type u} [AddCommGroup B] [AddCommGroup C]
    (f : B →+ C) :
    torCyclic a B →+ torCyclic a C :=
  (f.comp (torCyclic a B).subtype).codRestrict _ (fun x => by
    have h : a • (x : B) = 0 := x.2
    show a • f x = 0
    rw [← map_nsmul, h, map_zero])

/-- Exactness on the left: Tor of an injective map is injective, and an element of the Tor group
of `C` that is zero in `D` comes from `B`. -/
theorem torCyclic_exact (a : Nat) [NeZero a] {B C D : Type u} [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] (f : B →+ C) (g : C →+ D) (hf : Function.Injective f)
    (h : ∀ c, g c = 0 ↔ ∃ b, f b = c) (c : torCyclic a C) :
    torCyclicMap a g c = 0 ↔ ∃ b, torCyclicMap a f b = c := by
  have hc : a • (c : C) = 0 := c.2
  constructor
  · intro h0
    obtain ⟨b, hb⟩ := (h c).1 (_root_.congrArg Subtype.val h0)
    refine ⟨⟨b, ?_⟩, Subtype.ext hb⟩
    show a • b = 0
    apply hf
    rw [map_nsmul, hb, hc, map_zero]
  · rintro ⟨b, rfl⟩
    exact Subtype.ext ((h _).2 ⟨b, rfl⟩)

end Algebra
end Path
end ComputationalPaths
