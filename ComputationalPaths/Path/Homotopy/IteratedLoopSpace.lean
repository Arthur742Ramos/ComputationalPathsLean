/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Homotopy.LoopSpaceAlgebra
import ComputationalPaths.Path.Homotopy.SuspensionLoop
import ComputationalPaths.Path.Homotopy.Loops
import ComputationalPaths.Path.Algebra.GroupStructures

/-!
# Iterated Loop Spaces

This module formalizes iterated loop spaces Ω^n in the computational paths
framework. We define n-fold loop spaces, sequences of maps into loop spaces, their
version with invertible maps, and the group completion of a monoid.

## Key Results

- `OmegaN`: iterated loop space Ω^n(X)
- `IteratedDelooping`: pointed maps `level k → Ω (level (k+1))`; they need not be
  invertible, and every pointed type has the constant ones (`IteratedDelooping.constant`)
- `EnSpaceData`: an n-fold delooping, where these maps are invertible
- `GroupCompletion`: group completion of a monoid, with its universal property
- `natGroupCompletion`: the integers are the group completion of the natural numbers
- `GroupCompletion.map_nat_injective`: the natural numbers embed in any completion, so the
  trivial group is not one

## References

- May, "The Geometry of Iterated Loop Spaces"
- Boardman & Vogt, "Homotopy Invariant Algebraic Structures"
- Segal, "Categories and cohomology theories"
- Bourbaki, "Algebra I", Chapter I, §2.4 (the commutative case: monoid of fractions of a
  commutative monoid)
-/

namespace ComputationalPaths
namespace Path
namespace Homotopy
namespace IteratedLoopSpace

open SuspensionLoop

universe u

/-! ## Iterated loop spaces -/

/-- The n-fold iterated loop space Ω^n(X) as a pointed type. -/
noncomputable def OmegaN (n : Nat) (X : Pointed) : Pointed :=
  Nat.recOn n X (fun _ acc => loopPointed acc)

/-- Ω^0(X) = X. -/
theorem omegaN_zero (X : Pointed) : OmegaN 0 X = X := rfl

/-- Ω^{n+1}(X) = Ω(Ω^n(X)). -/
theorem omegaN_succ (n : Nat) (X : Pointed) :
    OmegaN (n + 1) X = loopPointed (OmegaN n X) := rfl

/-! ## Operations on iterated loop spaces -/

/-- Composition in Ω^{n+1}(X), defined by loop composition. -/
noncomputable def omegaNComp (n : Nat) {X : Pointed}
    (p q : (OmegaN (n + 1) X).carrier) : (OmegaN (n + 1) X).carrier :=
  LoopSpace.comp p q

/-- Identity in Ω^{n+1}(X). -/
noncomputable def omegaNId (n : Nat) (X : Pointed) : (OmegaN (n + 1) X).carrier :=
  LoopSpace.id

/-- Inversion in Ω^{n+1}(X). -/
noncomputable def omegaNInv (n : Nat) {X : Pointed}
    (p : (OmegaN (n + 1) X).carrier) : (OmegaN (n + 1) X).carrier :=
  LoopSpace.inv p

/-- Composition of iterated loops is associative up to `RwEq`. -/
noncomputable def omegaN_comp_assoc_rweq (n : Nat) {X : Pointed}
    (p q r : (OmegaN (n + 1) X).carrier) :
    RwEq (omegaNComp n (omegaNComp n p q) r)
      (omegaNComp n p (omegaNComp n q r)) := by
  simpa [omegaNComp, LoopSpace.comp] using LoopSpace.comp_assoc_rweq p q r

/-- The constant loop is a left unit up to `RwEq`. -/
noncomputable def omegaN_id_comp_rweq (n : Nat) {X : Pointed}
    (p : (OmegaN (n + 1) X).carrier) :
    RwEq (omegaNComp n (omegaNId n X) p) p := by
  simpa [omegaNComp, omegaNId, LoopSpace.comp, LoopSpace.id] using LoopSpace.loop_refl_trans p

/-- The constant loop is a right unit up to `RwEq`. -/
noncomputable def omegaN_comp_id_rweq (n : Nat) {X : Pointed}
    (p : (OmegaN (n + 1) X).carrier) :
    RwEq (omegaNComp n p (omegaNId n X)) p := by
  simpa [omegaNComp, omegaNId, LoopSpace.comp, LoopSpace.id] using LoopSpace.loop_trans_refl p

/-! ## Associativity and unit laws -/

/-- Associativity of composition in Ω^{n+1}(X). -/
noncomputable def omegaN_comp_assoc (n : Nat) {X : Pointed}
    (p q r : (OmegaN (n + 1) X).carrier) :
    RwEq (omegaNComp n (omegaNComp n p q) r)
      (omegaNComp n p (omegaNComp n q r)) :=
  omegaN_comp_assoc_rweq n p q r

/-- Left unit law in Ω^{n+1}(X). -/
noncomputable def omegaN_id_comp (n : Nat) {X : Pointed}
    (p : (OmegaN (n + 1) X).carrier) :
    RwEq (omegaNComp n (omegaNId n X) p) p :=
  omegaN_id_comp_rweq n p

/-- Right unit law in Ω^{n+1}(X). -/
noncomputable def omegaN_comp_id (n : Nat) {X : Pointed}
    (p : (OmegaN (n + 1) X).carrier) :
    RwEq (omegaNComp n p (omegaNId n X)) p :=
  omegaN_comp_id_rweq n p

/-! ## Iterated delooping -/

/-- The maps of an n-fold delooping: pointed types `level 0 = X, …, level n` with pointed
    maps `level k → Ω (level (k+1))`.  The maps need not be equivalences, so this alone does
    not say that a level is the loop space of the next: see `IteratedDelooping.constant`.
    `EnSpaceData` adds inverses, and then it does. -/
structure IteratedDelooping (X : Pointed) (n : Nat) where
  /-- The levels. B 0 = X; B k is a k-th delooping if the structure maps are invertible. -/
  level : Fin (n + 1) → Pointed
  /-- Level 0 is X. -/
  level_zero : level ⟨0, Nat.zero_lt_succ n⟩ = X
  /-- Structure maps: level k → Ω(level (k+1)). -/
  structureMap : (k : Fin n) →
    PointedMap (level ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      (loopPointed (level ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩))

/-- Trivial 0-fold delooping: just the space itself. -/
noncomputable def IteratedDelooping.zero (X : Pointed) : IteratedDelooping X 0 where
  level := fun _ => X
  level_zero := rfl
  structureMap := fun k => Fin.elim0 k

/-- Constant levels with constant maps.  Every pointed type has this for every `n`, so
    `IteratedDelooping X n` puts no condition on `X`. -/
noncomputable def IteratedDelooping.constant (X : Pointed) (n : Nat) :
    IteratedDelooping X n where
  level := fun _ => X
  level_zero := rfl
  structureMap := fun _ => { toFun := fun _ => Path.refl X.pt, map_pt := rfl }

/-! ## En space recognition -/

/-- Recognition data for an En space: a type with an n-fold delooping
    where all structure maps are equivalences. -/
structure EnSpaceData (X : Pointed) (n : Nat) where
  /-- The n-fold delooping. -/
  delooping : IteratedDelooping X n
  /-- The structure maps are equivalences (modeled as having inverses). -/
  inverse : (k : Fin n) →
    PointedMap
      (loopPointed (delooping.level ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩))
      (delooping.level ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
  /-- Left inverse law. -/
  left_inv : ∀ (k : Fin n) (x : (delooping.level ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).carrier),
    (inverse k).toFun ((delooping.structureMap k).toFun x) = x
  /-- Right inverse law. -/
  right_inv : ∀ (k : Fin n)
    (l : (loopPointed (delooping.level ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)).carrier),
    (delooping.structureMap k).toFun ((inverse k).toFun l) = l

namespace EnSpaceData

variable {X : Pointed} {n : Nat} (E : EnSpaceData X n)

/-- `Path` witness for the left inverse law of an En-space structure map. -/
noncomputable def left_inv_path (k : Fin n)
    (x : (E.delooping.level ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).carrier) :
    Path ((E.inverse k).toFun ((E.delooping.structureMap k).toFun x)) x :=
  Path.stepChain (E.left_inv k x)

/-- `Path` witness for the right inverse law of an En-space structure map. -/
noncomputable def right_inv_path (k : Fin n)
    (l : (loopPointed (E.delooping.level ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)).carrier) :
    Path ((E.delooping.structureMap k).toFun ((E.inverse k).toFun l)) l :=
  Path.stepChain (E.right_inv k l)

end EnSpaceData

/-- An E1 space has a 1-fold delooping: it is a loop space. -/
noncomputable def E1SpaceData (X : Pointed) := EnSpaceData X 1

/-! ## Group completion -/

/-- Monoid data on a pointed type. -/
structure PointedMonoidData (X : Pointed) where
  /-- Multiplication. -/
  mul : X.carrier → X.carrier → X.carrier
  /-- Left unit. -/
  mul_pt_left : ∀ x, mul X.pt x = x
  /-- Right unit. -/
  mul_pt_right : ∀ x, mul x X.pt = x
  /-- Associativity. -/
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)

namespace PointedMonoidData

variable {X : Pointed} (M : PointedMonoidData X)

/-- `Path` witness for the left unit law. -/
noncomputable def mul_pt_left_path (x : X.carrier) :
    Path (M.mul X.pt x) x :=
  Path.stepChain (M.mul_pt_left x)

/-- `Path` witness for the right unit law. -/
noncomputable def mul_pt_right_path (x : X.carrier) :
    Path (M.mul x X.pt) x :=
  Path.stepChain (M.mul_pt_right x)

/-- `Path` witness for associativity. -/
noncomputable def mul_assoc_path (x y z : X.carrier) :
    Path (M.mul (M.mul x y) z) (M.mul x (M.mul y z)) :=
  Path.stepChain (M.mul_assoc x y z)

/-- The monoid as a `StrictMonoid` with the basepoint as unit. -/
def toStrictMonoid : Algebra.StrictMonoid X.carrier where
  mul := M.mul
  one := X.pt
  mul_assoc := M.mul_assoc
  one_mul := M.mul_pt_left
  mul_one := M.mul_pt_right

end PointedMonoidData

/-- A monoid with its group completion: a group and a homomorphism to it such that every
    homomorphism from the monoid to a group (in the universe of the completion) factors
    through it in exactly one way.  This is the completion of a discrete monoid.  For a
    topological monoid it is only the effect on path components of the map `M → ΩBM`. -/
structure GroupCompletion.{u_1, u_2} (X : Pointed.{u_1}) where
  /-- Monoid structure on X. -/
  monoid : PointedMonoidData X
  /-- The group completion as a pointed type. -/
  completion : Pointed.{u_2}
  /-- The completion map. -/
  map : PointedMap X completion
  /-- Multiplication on the completion. -/
  completionMul : completion.carrier → completion.carrier → completion.carrier
  /-- Inversion in the completion. -/
  inv : completion.carrier → completion.carrier
  /-- Left inverse in the completion. -/
  inv_left : ∀ y : completion.carrier,
    completionMul (inv y) y = completion.pt
  /-- Right inverse in the completion. -/
  inv_right : ∀ y : completion.carrier,
    completionMul y (inv y) = completion.pt
  /-- Multiplication in the completion is associative. -/
  completionMul_assoc : ∀ x y z : completion.carrier,
    completionMul (completionMul x y) z = completionMul x (completionMul y z)
  /-- The basepoint of the completion is a left unit. -/
  pt_completionMul : ∀ y : completion.carrier, completionMul completion.pt y = y
  /-- The basepoint of the completion is a right unit. -/
  completionMul_pt : ∀ y : completion.carrier, completionMul y completion.pt = y
  /-- The completion map is multiplicative. -/
  map_mul : ∀ x y : X.carrier,
    map.toFun (monoid.mul x y) = completionMul (map.toFun x) (map.toFun y)
  /-- The extension of a homomorphism to a group. -/
  lift : {H : Type u_2} → (S : Algebra.StrictGroup H) →
    Algebra.MonoidHom X.carrier H monoid.toStrictMonoid S.toStrictMonoid →
    completion.carrier → H
  /-- The extension is multiplicative. -/
  lift_mul : ∀ {H : Type u_2} (S : Algebra.StrictGroup H)
    (h : Algebra.MonoidHom X.carrier H monoid.toStrictMonoid S.toStrictMonoid) (x y),
    lift S h (completionMul x y) = S.mul (lift S h x) (lift S h y)
  /-- The extension agrees with the homomorphism on the monoid. -/
  lift_map : ∀ {H : Type u_2} (S : Algebra.StrictGroup H)
    (h : Algebra.MonoidHom X.carrier H monoid.toStrictMonoid S.toStrictMonoid) (x),
    lift S h (map.toFun x) = h.toFun x
  /-- The extension is unique. -/
  lift_unique : ∀ {H : Type u_2} (S : Algebra.StrictGroup H)
    (h : Algebra.MonoidHom X.carrier H monoid.toStrictMonoid S.toStrictMonoid)
    (k : completion.carrier → H),
    (∀ x y, k (completionMul x y) = S.mul (k x) (k y)) →
    (∀ x, k (map.toFun x) = h.toFun x) → ∀ y, k y = lift S h y

/-- The completion is a group. -/
def GroupCompletion.group {X : Pointed} (G : GroupCompletion X) :
    Algebra.StrictGroup G.completion.carrier where
  mul := G.completionMul
  one := G.completion.pt
  mul_assoc := G.completionMul_assoc
  one_mul := G.pt_completionMul
  mul_one := G.completionMul_pt
  inv := G.inv
  mul_left_inv := G.inv_left
  mul_right_inv := G.inv_right

/-- Path-valued left inverse. -/
noncomputable def GroupCompletion.inv_left_path {X : Pointed} (G : GroupCompletion X)
    (y : G.completion.carrier) :
    Path (G.completionMul (G.inv y) y) G.completion.pt :=
  Path.stepChain (G.inv_left y)

/-- Path-valued right inverse. -/
noncomputable def GroupCompletion.inv_right_path {X : Pointed} (G : GroupCompletion X)
    (y : G.completion.carrier) :
    Path (G.completionMul y (G.inv y)) G.completion.pt :=
  Path.stepChain (G.inv_right y)

/-- The trivial group completion of a single point. -/
noncomputable def GroupCompletion.trivial : GroupCompletion { carrier := Unit, pt := () } where
  monoid :=
    { mul := fun _ _ => ()
      mul_pt_left := fun _ => rfl
      mul_pt_right := fun _ => rfl
      mul_assoc := fun _ _ _ => rfl }
  completion := { carrier := Unit, pt := () }
  map := { toFun := fun _ => (), map_pt := rfl }
  completionMul := fun _ _ => ()
  inv := fun _ => ()
  inv_left := fun _ => rfl
  inv_right := fun _ => rfl
  completionMul_assoc := fun _ _ _ => rfl
  pt_completionMul := fun _ => rfl
  completionMul_pt := fun _ => rfl
  map_mul := fun _ _ => rfl
  lift := fun S _ _ => S.one
  lift_mul := fun S _ _ _ => (S.one_mul S.one).symm
  lift_map := fun _ h _ => h.map_one.symm
  lift_unique := fun _ h _ _ hk _ => (hk ()).trans h.map_one

/-- The natural numbers with addition. -/
def natAddMonoid : PointedMonoidData { carrier := Nat, pt := 0 } where
  mul := fun m n : Nat => m + n
  mul_pt_left := Nat.zero_add
  mul_pt_right := Nat.add_zero
  mul_assoc := Nat.add_assoc

/-- The integers with addition. -/
def intAddGroup : Algebra.StrictGroup Int where
  mul := fun m n => m + n
  one := 0
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  inv := fun n => -n
  mul_left_inv := Int.add_left_neg
  mul_right_inv := Int.add_right_neg

/-- A homomorphism from the natural numbers is given by the powers of its value at 1. -/
theorem natHom_eq_pow {H : Type u} (S : Algebra.StrictGroup H)
    (h : Algebra.MonoidHom Nat H natAddMonoid.toStrictMonoid S.toStrictMonoid) (n : Nat) :
    S.pow (h.toFun 1) n = h.toFun n := by
  induction n with
  | zero => exact h.map_one.symm
  | succ n ih =>
      rw [S.pow_succ, ih]
      exact (h.map_mul n 1).symm

/-- **The integers are the group completion of the natural numbers.** -/
noncomputable def natGroupCompletion : GroupCompletion { carrier := Nat, pt := 0 } where
  monoid := natAddMonoid
  completion := { carrier := Int, pt := 0 }
  map := { toFun := fun n : Nat => (n : Int), map_pt := rfl }
  completionMul := intAddGroup.mul
  inv := intAddGroup.inv
  inv_left := intAddGroup.mul_left_inv
  inv_right := intAddGroup.mul_right_inv
  completionMul_assoc := intAddGroup.mul_assoc
  pt_completionMul := intAddGroup.one_mul
  completionMul_pt := intAddGroup.mul_one
  map_mul := Int.natCast_add
  lift := fun S h z => S.zpow (h.toFun (1 : Nat)) z
  lift_mul := fun S h m n => S.zpow_add (h.toFun (1 : Nat)) m n
  lift_map := fun S h n => (S.zpow_ofNat _ n).trans (natHom_eq_pow S h n)
  lift_unique := by
    intro H S h k hmul hmap z
    have hnat : ∀ n : Nat, k (n : Int) = S.zpow (h.toFun (1 : Nat)) n := fun n =>
      (hmap n).trans ((S.zpow_ofNat _ n).trans (natHom_eq_pow S h n)).symm
    cases z with
    | ofNat n => exact hnat n
    | negSucc n =>
        -- both sides are inverse to the value at `n + 1`
        have h0 : k 0 = S.one := (hmap (0 : Nat)).trans h.map_one
        have h1 : S.mul (k (Int.negSucc n)) (k ((n + 1 : Nat) : Int)) = S.one := by
          rw [← hmul, ← h0]
          exact _root_.congrArg k (Int.add_left_neg ((n + 1 : Nat) : Int))
        have h2 : S.mul (S.zpow (h.toFun (1 : Nat)) (Int.negSucc n))
            (k ((n + 1 : Nat) : Int)) = S.one := by
          rw [hnat, ← S.zpow_add]
          exact _root_.congrArg (S.zpow (h.toFun (1 : Nat)))
            (Int.add_left_neg ((n + 1 : Nat) : Int))
        exact S.mul_right_cancel _ _ _ (h1.trans h2.symm)

/-- The natural numbers embed in any group completion of `(ℕ, +)`.  So the trivial group with
    the constant map, which has the group laws, is not a completion. -/
theorem GroupCompletion.map_nat_injective
    (G : GroupCompletion.{0, 0} { carrier := Nat, pt := 0 }) (hG : G.monoid = natAddMonoid)
    (m n : Nat) (h : G.map.toFun m = G.map.toFun n) : m = n := by
  let j : Algebra.MonoidHom Nat Int G.monoid.toStrictMonoid intAddGroup.toStrictMonoid :=
    { toFun := fun n => (n : Int)
      map_mul := by
        rw [hG]
        exact Int.natCast_add
      map_one := rfl }
  have h' : (m : Int) = n := by
    have hm := G.lift_map intAddGroup j m
    have hn := G.lift_map intAddGroup j n
    rw [h] at hm
    exact hm.symm.trans hn
  exact Int.ofNat.inj h'

/-- `Path` witness for the left inverse law in the trivial group completion. -/
noncomputable def GroupCompletion.trivial_inv_left_path
    (y : GroupCompletion.trivial.completion.carrier) :
    Path
      (GroupCompletion.trivial.completionMul (GroupCompletion.trivial.inv y) y)
      GroupCompletion.trivial.completion.pt :=
  GroupCompletion.inv_left_path GroupCompletion.trivial y

/-- `Path` witness for the right inverse law in the trivial group completion. -/
noncomputable def GroupCompletion.trivial_inv_right_path
    (y : GroupCompletion.trivial.completion.carrier) :
    Path
      (GroupCompletion.trivial.completionMul y (GroupCompletion.trivial.inv y))
      GroupCompletion.trivial.completion.pt :=
  GroupCompletion.inv_right_path GroupCompletion.trivial y

end IteratedLoopSpace
end Homotopy
end Path
end ComputationalPaths
