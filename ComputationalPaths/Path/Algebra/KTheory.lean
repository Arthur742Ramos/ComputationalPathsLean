/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import ComputationalPaths.Path.Rewrite.RwEq
import ComputationalPaths.Path.Algebra.GroupStructures
import ComputationalPaths.Path.Homotopy.HomologicalAlgebra

/-!
# Algebraic K-theory (K0)

The Grothendieck group `K0` of a monoid.  Its elements are formal differences `a - b`, and
`a - b = c - d` means that `a + d + s = c + b + s` for some `s`.  The sums are compared up to
the order of the summands, so that `K0` is an abelian group for every monoid.  For a commutative
monoid this makes no difference (`k0rel_iff`).

## Key Definitions

- `Virtual`: formal pairs of monoid elements
- `stabilize`: stabilization by a monoid element
- `Abelianization`: the monoid with all elements made to commute
- `K0Rel`: stable equivalence of formal differences
- `K0`: quotient of virtual objects by `K0Rel`, with `add`, `neg` and `zero`
- `k0Nat`: the group of the natural numbers is `ℤ`
- `K0PointedSet`: pointed-set wrapper for K0

## References

- Weibel, "The K-book", Chapter II
- Hatcher, "Vector Bundles and K-Theory"
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace KTheory

open HomologicalAlgebra

universe u

private noncomputable def pathOfEqChain {A : Type u} {a b : A} (h : a = b) : Path a b :=
  Path.stepChain h

/-! ## Formal pairs and stabilization -/

/-- Formal pairs of monoid elements, used as virtual objects for K0. -/
abbrev Virtual (M : Type u) : Type u := M × M

/-- Stabilize a virtual object by a monoid element. -/
noncomputable def stabilize {M : Type u} (S : StrictMonoid M) (x : Virtual M) (c : M) : Virtual M :=
  (S.mul x.1 c, S.mul x.2 c)

/-! ## Commuting the factors -/

/-- Two elements of a monoid that agree up to the order of factors. -/
inductive CommEq {M : Type u} (S : StrictMonoid M) : M → M → Prop
  | refl (x : M) : CommEq S x x
  | symm {x y : M} : CommEq S x y → CommEq S y x
  | trans {x y z : M} : CommEq S x y → CommEq S y z → CommEq S x z
  | swap (x y : M) : CommEq S (S.mul x y) (S.mul y x)
  | mul {x x' y y' : M} : CommEq S x x' → CommEq S y y' → CommEq S (S.mul x y) (S.mul x' y')

/-- The abelianization of a monoid. -/
def Abelianization {M : Type u} (S : StrictMonoid M) : Type u :=
  Quotient (s := ⟨CommEq S, ⟨CommEq.refl, CommEq.symm, CommEq.trans⟩⟩)

/-- The class of an element in the abelianization. -/
def abelian {M : Type u} (S : StrictMonoid M) (x : M) : Abelianization S :=
  Quotient.mk _ x

/-- Multiplication in the abelianization. -/
def abMul {M : Type u} (S : StrictMonoid M) (x y : Abelianization S) : Abelianization S :=
  Quotient.liftOn₂ x y (fun a b => abelian S (S.mul a b))
    (fun _ _ _ _ h h' => Quotient.sound (CommEq.mul h h'))

theorem abelian_mul {M : Type u} (S : StrictMonoid M) (x y : M) :
    abelian S (S.mul x y) = abMul S (abelian S x) (abelian S y) := rfl

instance {M : Type u} (S : StrictMonoid M) : Std.Commutative (abMul S) where
  comm := fun x y => by
    induction x using Quotient.ind
    induction y using Quotient.ind
    exact Quotient.sound (CommEq.swap _ _)

instance {M : Type u} (S : StrictMonoid M) : Std.Associative (abMul S) where
  assoc := fun x y z => by
    induction x using Quotient.ind
    induction y using Quotient.ind
    induction z using Quotient.ind
    exact _root_.congrArg (abelian S) (S.mul_assoc _ _ _)

/-- In a commutative monoid nothing is identified. -/
theorem abelian_injective {M : Type u} (S : StrictMonoid M)
    (hS : ∀ x y, S.mul x y = S.mul y x) {x y : M} (h : abelian S x = abelian S y) : x = y := by
  have h' : CommEq S x y := Quotient.exact h
  clear h
  induction h' with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | swap x y => exact hS x y
  | mul _ _ ih1 ih2 => rw [ih1, ih2]

/-! ## K0 relation and quotient -/

/-- The Grothendieck relation: `a - b = c - d` if `a + d + s` and `c + b + s` agree for some `s`,
up to the order of the summands. -/
noncomputable def K0Rel {M : Type u} (S : StrictMonoid M) (x y : Virtual M) : Prop :=
  ∃ s : M, Nonempty (Path (abelian S (S.mul (S.mul x.1 y.2) s))
    (abelian S (S.mul (S.mul y.1 x.2) s)))

/-- K0 of a strict monoid as a quotient by stable equivalence. -/
noncomputable def K0 {M : Type u} (S : StrictMonoid M) : Type u :=
  Quot (K0Rel (S := S))

/-- Embed a monoid element into K0 via the formal pair `(x, 1)`. -/
noncomputable def toK0 {M : Type u} (S : StrictMonoid M) (x : M) : K0 S :=
  Quot.mk _ (x, S.one)

/-- The basepoint of K0. -/
noncomputable def zero {M : Type u} (S : StrictMonoid M) : K0 S :=
  toK0 S S.one

/-- For a commutative monoid the relation is the usual one: `a + d + s = c + b + s`. -/
theorem k0rel_iff {M : Type u} (S : StrictMonoid M) (hS : ∀ x y, S.mul x y = S.mul y x)
    (x y : Virtual M) :
    K0Rel S x y ↔ ∃ s, S.mul (S.mul x.1 y.2) s = S.mul (S.mul y.1 x.2) s :=
  ⟨fun ⟨s, ⟨p⟩⟩ => ⟨s, abelian_injective S hS p.toEq⟩,
    fun ⟨s, h⟩ => ⟨s, ⟨pathOfEqChain (_root_.congrArg _ h)⟩⟩⟩

/-- Pairs that agree after adding the same element to all entries are equivalent. -/
theorem k0rel_of_eq {M : Type u} {S : StrictMonoid M}
    {x y : Virtual M} (c : M)
    (h : stabilize S x c = stabilize S y c) : K0Rel S x y := by
  refine ⟨c, ⟨pathOfEqChain ?_⟩⟩
  have h1 : abMul S (abelian S x.1) (abelian S c) = abMul S (abelian S y.1) (abelian S c) :=
    _root_.congrArg (abelian S) (_root_.congrArg Prod.fst h)
  have h2 : abMul S (abelian S x.2) (abelian S c) = abMul S (abelian S y.2) (abelian S c) :=
    _root_.congrArg (abelian S) (_root_.congrArg Prod.snd h)
  simp only [abelian_mul]
  calc abMul S (abMul S (abelian S x.1) (abelian S y.2)) (abelian S c)
      = abMul S (abMul S (abelian S x.1) (abelian S c)) (abelian S y.2) := by ac_rfl
    _ = abMul S (abelian S y.1) (abMul S (abelian S y.2) (abelian S c)) := by rw [h1]; ac_rfl
    _ = abMul S (abMul S (abelian S y.1) (abelian S x.2)) (abelian S c) := by rw [← h2]; ac_rfl

/-- Reflexivity of the K0 relation. -/
theorem k0rel_refl {M : Type u} (S : StrictMonoid M) (x : Virtual M) : K0Rel S x x :=
  ⟨S.one, ⟨Path.refl _⟩⟩

/-- Symmetry of the K0 relation. -/
theorem k0rel_symm {M : Type u} {S : StrictMonoid M} {x y : Virtual M} :
    K0Rel S x y → K0Rel S y x := by
  intro h
  rcases h with ⟨c, ⟨p⟩⟩
  exact ⟨c, ⟨Path.symm p⟩⟩

/-- Transitivity of the K0 relation.  Here the summand `s` is needed. -/
theorem k0rel_trans {M : Type u} {S : StrictMonoid M} {x y z : Virtual M} :
    K0Rel S x y → K0Rel S y z → K0Rel S x z := by
  rintro ⟨s, ⟨p⟩⟩ ⟨t, ⟨q⟩⟩
  refine ⟨S.mul (S.mul y.1 y.2) (S.mul s t), ⟨pathOfEqChain ?_⟩⟩
  have hp := p.toEq
  have hq := q.toEq
  simp only [abelian_mul] at hp hq ⊢
  have h := congr (_root_.congrArg (abMul S) hp) hq
  refine Eq.trans ?_ (h.trans ?_) <;> ac_rfl

/-- Two formal differences are equal in `K0` exactly if they are related. -/
theorem k0_eq_iff {M : Type u} {S : StrictMonoid M} {x y : Virtual M} :
    (Quot.mk _ x : K0 S) = Quot.mk _ y ↔ K0Rel S x y :=
  ⟨fun h => Quotient.exact (s := ⟨K0Rel S, ⟨k0rel_refl S, k0rel_symm, k0rel_trans⟩⟩) h,
    fun h => Quot.sound h⟩

/-! ## The group structure -/

/-- Addition: `(a - b) + (c - d) = (a + c) - (b + d)`. -/
noncomputable def add {M : Type u} {S : StrictMonoid M} (x y : K0 S) : K0 S :=
  Quot.lift (fun a => Quot.lift (fun b => (Quot.mk _ (S.mul a.1 b.1, S.mul a.2 b.2) : K0 S))
    (by
      rintro b b' ⟨s, ⟨p⟩⟩
      refine Quot.sound ⟨s, ⟨pathOfEqChain ?_⟩⟩
      have hp := p.toEq
      simp only [abelian_mul] at hp ⊢
      refine Eq.trans ?_ ((_root_.congrArg (abMul S (abMul S (abelian S a.1) (abelian S a.2)))
        hp).trans ?_) <;> ac_rfl) y)
    (by
      rintro a a' ⟨s, ⟨p⟩⟩
      induction y using Quot.ind with | _ b => ?_
      refine Quot.sound ⟨s, ⟨pathOfEqChain ?_⟩⟩
      have hp := p.toEq
      simp only [abelian_mul] at hp ⊢
      refine Eq.trans ?_ ((_root_.congrArg (abMul S (abMul S (abelian S b.1) (abelian S b.2)))
        hp).trans ?_) <;> ac_rfl) x

/-- Negation exchanges the two parts of a difference. -/
noncomputable def neg {M : Type u} {S : StrictMonoid M} (x : K0 S) : K0 S :=
  Quot.liftOn x (fun a => Quot.mk _ (a.2, a.1)) (by
    rintro a b ⟨s, ⟨p⟩⟩
    refine Quot.sound ⟨s, ⟨pathOfEqChain ?_⟩⟩
    have hp := p.toEq
    simp only [abelian_mul] at hp ⊢
    refine Eq.trans ?_ (hp.symm.trans ?_) <;> ac_rfl)

theorem mk_ext {M : Type u} {S : StrictMonoid M} {a b c d : M} (h : a = c) (h' : b = d) :
    (Quot.mk _ (a, b) : K0 S) = Quot.mk _ (c, d) := by
  rw [h, h']

/-- Representatives that agree up to order give the same class. -/
theorem mk_eq_of_abelian {M : Type u} {S : StrictMonoid M} {x y : Virtual M}
    (h1 : abelian S x.1 = abelian S y.1) (h2 : abelian S x.2 = abelian S y.2) :
    (Quot.mk _ x : K0 S) = Quot.mk _ y :=
  Quot.sound ⟨S.one, ⟨pathOfEqChain (by simp only [abelian_mul, h1, h2])⟩⟩

theorem add_assoc {M : Type u} {S : StrictMonoid M} (x y z : K0 S) :
    add (add x y) z = add x (add y z) := by
  induction x using Quot.ind
  induction y using Quot.ind
  induction z using Quot.ind
  exact mk_ext (S.mul_assoc _ _ _) (S.mul_assoc _ _ _)

theorem add_comm {M : Type u} {S : StrictMonoid M} (x y : K0 S) : add x y = add y x := by
  induction x using Quot.ind
  induction y using Quot.ind
  exact mk_eq_of_abelian (Quotient.sound (CommEq.swap _ _)) (Quotient.sound (CommEq.swap _ _))

theorem zero_add {M : Type u} {S : StrictMonoid M} (x : K0 S) : add (zero S) x = x := by
  induction x using Quot.ind
  exact mk_ext (S.one_mul _) (S.one_mul _)

theorem add_zero {M : Type u} {S : StrictMonoid M} (x : K0 S) : add x (zero S) = x := by
  rw [add_comm, zero_add]

theorem neg_add {M : Type u} {S : StrictMonoid M} (x : K0 S) : add (neg x) x = zero S := by
  induction x using Quot.ind with
  | _ a =>
    refine Quot.sound ⟨S.one, ⟨pathOfEqChain ?_⟩⟩
    show abelian S (S.mul (S.mul (S.mul a.2 a.1) S.one) S.one) =
      abelian S (S.mul (S.mul S.one (S.mul a.1 a.2)) S.one)
    simp only [abelian_mul]
    ac_rfl

/-- `toK0` turns the monoid operation into addition. -/
theorem toK0_mul {M : Type u} (S : StrictMonoid M) (x y : M) :
    toK0 S (S.mul x y) = add (toK0 S x) (toK0 S y) :=
  mk_ext rfl (S.one_mul _).symm

/-- Every class is a difference of classes of the monoid. -/
theorem exists_sub {M : Type u} {S : StrictMonoid M} (x : K0 S) :
    ∃ a b, x = add (toK0 S a) (neg (toK0 S b)) := by
  induction x using Quot.ind with
  | _ a =>
    exact ⟨a.1, a.2, mk_ext (S.mul_one _).symm (S.one_mul _).symm⟩

/-- An element that equals its double is zero. -/
theorem eq_zero_of_add_self {M : Type u} {S : StrictMonoid M} {x : K0 S} (h : add x x = x) :
    x = zero S := by
  have h1 := _root_.congrArg (add (neg x)) h
  rwa [← add_assoc, neg_add, zero_add] at h1

/-! ### The natural numbers -/

/-- The additive monoid of the natural numbers. -/
def natMonoid : StrictMonoid Nat where
  mul := fun a b => a + b
  one := 0
  mul_assoc := Nat.add_assoc
  one_mul := Nat.zero_add
  mul_one := Nat.add_zero

/-- `K0` of the natural numbers is `ℤ`. -/
noncomputable def k0Nat : SimpleEquiv (K0 natMonoid) Int where
  toFun := Quot.lift (fun a => (a.1 : Int) - a.2) (by
    intro a b h
    obtain ⟨s, hs⟩ := (k0rel_iff natMonoid Nat.add_comm a b).1 h
    have hs' : a.1 + b.2 + s = b.1 + a.2 + s := hs
    show (a.1 : Int) - a.2 = b.1 - b.2
    omega)
  invFun := fun n => Quot.mk _ (n.toNat, (-n).toNat)
  left_inv := by
    intro x
    induction x using Quot.ind with
    | _ a =>
      refine Quot.sound ((k0rel_iff natMonoid Nat.add_comm _ _).2 ⟨0, ?_⟩)
      show ((a.1 : Int) - a.2).toNat + a.2 + 0 = a.1 + (-((a.1 : Int) - a.2)).toNat + 0
      omega
  right_inv := by
    intro n
    show ((n.toNat : Int)) - ((-n).toNat : Int) = n
    omega

/-- The equivalence respects addition. -/
theorem k0Nat_add (x y : K0 natMonoid) :
    k0Nat.toFun (add x y) = k0Nat.toFun x + k0Nat.toFun y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      show ((a.1 + b.1 : Nat) : Int) - ((a.2 + b.2 : Nat) : Int) = (a.1 - a.2) + (b.1 - b.2)
      omega

/-- The differences `1 - 1` and `0 - 0` are equal, and `1 - 0` is not. -/
theorem natDifferences :
    (Quot.mk _ (1, 1) : K0 natMonoid) = zero natMonoid ∧
      toK0 natMonoid 1 ≠ zero natMonoid := by
  refine ⟨Quot.sound ((k0rel_iff natMonoid Nat.add_comm _ _).2 ⟨0, rfl⟩), fun h => ?_⟩
  have h' : (1 : Int) - 0 = 0 - 0 := _root_.congrArg k0Nat.toFun h
  omega

/-! ## Pointed-set wrapper -/

/-- Package K0 as a pointed set. -/
noncomputable def K0PointedSet {M : Type u} (S : StrictMonoid M) : PointedSet.{u} where
  carrier := K0 S
  zero := zero S

/-! ## Summary

We formed the Grothendieck group of a strict monoid, computed it for the natural numbers, and
packaged it as a pointed set.
-/

end KTheory
end Algebra
end Path
end ComputationalPaths
