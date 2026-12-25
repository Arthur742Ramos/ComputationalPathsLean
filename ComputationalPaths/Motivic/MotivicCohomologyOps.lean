/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Operations in motivic cohomology

Three algebraic structures of motivic cohomology in low degrees, with examples.

A symbol on a field is a map from pairs of units that is multiplicative in both variables
and is trivial on `(a, b)` if `a + b = 1`. The universal one takes its values in the second
Milnor K-group, which is the motivic cohomology in degree 2 and weight 2. The
Grothendieck-Witt ring is the ring of operations in degree zero, and the formal group law
describes the first Chern class of a tensor product.

## Key Results

- `Symbol.neg_self`, `Symbol.symm`, `Symbol.self_eq`: the relations `{a, -a} = 1`,
  `{a, b} {b, a} = 1` and `{a, a} = {a, -1}`
- `signSymbol`: the symbol of the signs, which isn't trivial at `(-1, -1)`
- `sign_not_symbol`: the sign of the first variable isn't a symbol
- `realForms`: classes of real quadratic forms, `hyperbolicPath`: the product with the hyperbolic
  form depends only on the rank
- `multiplicative`: the formal group law `x + y + b x y` of K-theory, `toMultiplicativePath`:
  its relation with the multiplication, and `no_law`: a law that isn't commutative

## References

- Milnor, "Algebraic K-theory and quadratic forms"
- Morel, "A¹-Algebraic Topology over a Field"
-/

namespace ComputationalPaths
namespace MotivicOps

open Path

universe u v

/-! ## Symbols -/

/-- A symbol on a field with values in a commutative group. -/
structure Symbol (k : Type u) [Field k] (A : Type v) [CommGroup A] where
  /-- The value at a pair of units. -/
  symbol : kˣ → kˣ → A
  mulLeftPath : ∀ a b c, Path (symbol (a * b) c) (symbol a c * symbol b c)
  mulRightPath : ∀ a b c, Path (symbol a (b * c)) (symbol a b * symbol a c)
  /-- The relation of Steinberg. -/
  steinbergPath : ∀ a b : kˣ, (a : k) + b = 1 → Path (symbol a b) 1

namespace Symbol

variable {k : Type u} [Field k] {A : Type v} [CommGroup A] (S : Symbol k A)

theorem one_right (a : kˣ) : S.symbol a 1 = 1 := by
  have h := (S.mulRightPath a 1 1).toEq
  rw [mul_one] at h
  exact mul_eq_left.1 h.symm

theorem one_left (a : kˣ) : S.symbol 1 a = 1 := by
  have h := (S.mulLeftPath 1 1 a).toEq
  rw [mul_one] at h
  exact mul_eq_left.1 h.symm

theorem inv_left (a b : kˣ) : S.symbol a⁻¹ b = (S.symbol a b)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← (S.mulLeftPath _ _ _).toEq, inv_mul_cancel, one_left]

theorem inv_right (a b : kˣ) : S.symbol a b⁻¹ = (S.symbol a b)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← (S.mulRightPath _ _ _).toEq, inv_mul_cancel, one_right]

/-- The relation `{a, -a} = 1`. It follows from the relation of Steinberg for `a` and for `a⁻¹`,
because `-a` is `(1 - a) / (1 - a⁻¹)`. -/
theorem neg_self (a : kˣ) : S.symbol a (-a) = 1 := by
  by_cases h : (a : k) = 1
  · have e : a = 1 := Units.ext h
    rw [e, one_left]
  · have ha : (a : k) ≠ 0 := a.ne_zero
    have h1 : 1 - (a : k) ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have h2 : 1 - (a : k)⁻¹ ≠ 0 := by
      intro e
      exact h (inv_eq_one.1 (sub_eq_zero.1 e).symm)
    have e : -a = Units.mk0 _ h1 * (Units.mk0 _ h2)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      refine Units.ext ?_
      show -(a : k) * (1 - (a : k)⁻¹) = 1 - a
      rw [mul_sub, mul_one, neg_mul, mul_inv_cancel₀ ha]
      ring
    have s1 : S.symbol a (Units.mk0 _ h1) = 1 :=
      (S.steinbergPath _ _ (add_sub_cancel _ _)).toEq
    have s2 : S.symbol a⁻¹ (Units.mk0 _ h2) = 1 :=
      (S.steinbergPath _ _ (by
        rw [Units.val_inv_eq_inv_val]
        exact add_sub_cancel _ _)).toEq
    rw [inv_left, inv_eq_one] at s2
    rw [e, (S.mulRightPath _ _ _).toEq, inv_right, s1, s2, inv_one, mul_one]

/-- The relation `{a, b} {b, a} = 1`: symbols of degree 1 anticommute. -/
noncomputable def symm (a b : kˣ) : Path (S.symbol a b * S.symbol b a) 1 :=
  Path.stepChain (by
    have h := S.neg_self (a * b)
    have e1 : -(a * b) = -a * b := (neg_mul a b).symm
    have e2 : -(a * b) = a * -b := (mul_neg a b).symm
    rw [(S.mulLeftPath _ _ _).toEq] at h
    nth_rewrite 1 [e1] at h
    rw [e2, (S.mulRightPath _ _ _).toEq, (S.mulRightPath _ _ _).toEq, neg_self, neg_self, one_mul,
      mul_one] at h
    exact h)

/-- The relation `{a, a} = {a, -1}`. -/
noncomputable def self_eq (a : kˣ) : Path (S.symbol a a) (S.symbol a (-1)) :=
  Path.stepChain (by
    have h : a = -1 * -a := by rw [neg_mul_neg, one_mul]
    calc S.symbol a a = S.symbol a (-1 * -a) := by rw [← h]
      _ = S.symbol a (-1) := by rw [(S.mulRightPath _ _ _).toEq, neg_self, mul_one])

end Symbol

/-- The symbol of the signs on the rational numbers: -1 if both numbers are negative. -/
def signValue (a b : ℚˣ) : ℤˣ := if (a : ℚ) < 0 ∧ (b : ℚ) < 0 then -1 else 1

theorem signValue_symm (a b : ℚˣ) : signValue a b = signValue b a := by
  unfold signValue
  simp only [and_comm]

theorem signValue_mul (a b c : ℚˣ) : signValue (a * b) c = signValue a c * signValue b c := by
  unfold signValue
  rw [Units.val_mul]
  rcases lt_or_gt_of_ne a.ne_zero with ha | ha <;> rcases lt_or_gt_of_ne b.ne_zero with hb | hb
  · simp only [ha, hb, not_lt.2 (mul_pos_of_neg_of_neg ha hb).le, true_and, false_and, if_false]
    split_ifs <;> rfl
  · simp only [ha, not_lt.2 hb.le, mul_neg_of_neg_of_pos ha hb, true_and, false_and, if_false,
      mul_one]
  · simp only [hb, not_lt.2 ha.le, mul_neg_of_pos_of_neg ha hb, true_and, false_and, if_false,
      one_mul]
  · simp only [not_lt.2 ha.le, not_lt.2 hb.le, not_lt.2 (mul_pos ha hb).le, false_and, if_false,
      mul_one]

/-- The signs satisfy the relation of Steinberg, because two negative numbers don't have the
sum 1. -/
noncomputable def signSymbol : Symbol ℚ ℤˣ where
  symbol := signValue
  mulLeftPath := fun a b c => Path.stepChain (signValue_mul a b c)
  mulRightPath := fun a b c => Path.stepChain (by
    rw [signValue_symm, signValue_mul, signValue_symm b, signValue_symm c])
  steinbergPath := fun a b h => Path.stepChain (if_neg fun h' => by
    have h1 := add_neg h'.1 h'.2
    rw [h] at h1
    exact absurd h1 (by norm_num))

/-- The symbol of -1 and -1 isn't trivial. -/
theorem signSymbol_ne : signSymbol.symbol (-1) (-1) ≠ 1 := by
  show signValue (-1) (-1) ≠ 1
  rw [signValue, if_pos (by norm_num)]
  decide

/-- The sign of the first number isn't a symbol. -/
theorem sign_not_symbol :
    ¬ ∃ S : Symbol ℚ ℤˣ, S.symbol = fun (a _ : ℚˣ) => if (a : ℚ) < 0 then -1 else 1 := by
  rintro ⟨S, h⟩
  have h1 := S.one_right (-1)
  rw [h] at h1
  have h2 : (if ((-1 : ℚˣ) : ℚ) < 0 then (-1 : ℤˣ) else 1) = 1 := h1
  rw [if_pos (by norm_num)] at h2
  exact absurd h2 (by decide)

/-! ## Quadratic forms -/

/-- A commutative ring of classes of quadratic forms, whose laws are paths, with the class of the
form `-x²`. -/
structure GrothendieckWitt where
  GW : Type u
  zero : GW
  one : GW
  add : GW → GW → GW
  neg : GW → GW
  mul : GW → GW → GW
  /-- The class of the form `-x²`. -/
  minusOne : GW
  add_zero : ∀ x : GW, Path (add x zero) x
  add_comm : ∀ x y : GW, Path (add x y) (add y x)
  add_assoc : ∀ x y z : GW, Path (add (add x y) z) (add x (add y z))
  add_neg : ∀ x : GW, Path (add x (neg x)) zero
  mul_assoc : ∀ x y z : GW, Path (mul (mul x y) z) (mul x (mul y z))
  mul_one : ∀ x : GW, Path (mul x one) x
  mul_comm : ∀ x y : GW, Path (mul x y) (mul y x)
  mul_add : ∀ x y z : GW, Path (mul x (add y z)) (add (mul x y) (mul x z))
  minusOne_sq : Path (mul minusOne minusOne) one

namespace GrothendieckWitt

variable (G : GrothendieckWitt)

/-- The hyperbolic form `x² - y²`. -/
def hyperbolic : G.GW := G.add G.one G.minusOne

/-- The hyperbolic form doesn't change if it is multiplied by -1. -/
noncomputable def minusOne_hyperbolic : Path (G.mul G.minusOne G.hyperbolic) G.hyperbolic :=
  Path.trans (G.mul_add G.minusOne G.one G.minusOne)
    (Path.trans (Path.congrArg (fun t => G.add t (G.mul G.minusOne G.minusOne)) (G.mul_one _))
      (Path.trans (Path.congrArg (G.add G.minusOne) G.minusOne_sq) (G.add_comm _ _)))

end GrothendieckWitt

/-- Classes of real quadratic forms: the numbers of positive and of negative squares, and their
differences. -/
noncomputable def realForms : GrothendieckWitt where
  GW := Int × Int
  zero := (0, 0)
  one := (1, 0)
  add := fun x y => (x.1 + y.1, x.2 + y.2)
  neg := fun x => (-x.1, -x.2)
  mul := fun x y => (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)
  minusOne := (0, 1)
  add_zero := fun x => Path.stepChain (Prod.ext (_root_.add_zero _) (_root_.add_zero _))
  add_comm := fun x y => Path.stepChain (Prod.ext (_root_.add_comm _ _) (_root_.add_comm _ _))
  add_assoc := fun x y z =>
    Path.stepChain (Prod.ext (_root_.add_assoc _ _ _) (_root_.add_assoc _ _ _))
  add_neg := fun x => Path.stepChain (Prod.ext (add_neg_cancel _) (add_neg_cancel _))
  mul_assoc := fun x y z => Path.stepChain (by ext <;> dsimp only <;> ring)
  mul_one := fun x => Path.stepChain (by ext <;> dsimp only <;> ring)
  mul_comm := fun x y => Path.stepChain (by ext <;> dsimp only <;> ring)
  mul_add := fun x y z => Path.stepChain (by ext <;> dsimp only <;> ring)
  minusOne_sq := Path.stepChain rfl

/-- The product of a real form with the hyperbolic form is a multiple of the hyperbolic form by
the rank. -/
noncomputable def hyperbolicPath (x : Int × Int) :
    Path (realForms.mul x realForms.hyperbolic) (x.1 + x.2, x.1 + x.2) :=
  Path.stepChain (by
    show (x.1 * (1 + 0) + x.2 * (0 + 1), x.1 * (0 + 1) + x.2 * (1 + 0)) = _
    ext <;> dsimp only <;> ring)

/-- The ring has zero divisors: `1 - ⟨-1⟩` times the hyperbolic form is zero. -/
theorem zero_divisors : realForms.mul (1, -1) realForms.hyperbolic = realForms.zero ∧
    ((1, -1) : Int × Int) ≠ (0, 0) ∧ realForms.hyperbolic ≠ realForms.zero := by
  refine ⟨rfl, by decide, fun h => ?_⟩
  have h1 : ((1 + 0, 0 + 1) : Int × Int) = (0, 0) := h
  exact absurd h1 (by decide)

/-! ## Formal group laws -/

/-- A commutative operation with a unit, as given by a formal group law. -/
structure MotivicFGL where
  R : Type u
  zero : R
  add : R → R → R
  add_zero : ∀ x : R, Path (add x zero) x
  zero_add : ∀ x : R, Path (add zero x) x
  add_comm : ∀ x y : R, Path (add x y) (add y x)
  add_assoc : ∀ x y z : R, Path (add (add x y) z) (add x (add y z))

/-- The law `x + y + b x y`. For `b = 0` it is the additive law of motivic cohomology. -/
noncomputable def multiplicative {R : Type u} [CommRing R] (b : R) : MotivicFGL where
  R := R
  zero := 0
  add := fun x y => x + y + b * x * y
  add_zero := fun x => Path.stepChain (by ring)
  zero_add := fun x => Path.stepChain (by ring)
  add_comm := fun x y => Path.stepChain (by ring)
  add_assoc := fun x y z => Path.stepChain (by ring)

/-- The operation of the multiplicative law. -/
theorem multiplicative_add {R : Type u} [CommRing R] (b x y : R) :
    (multiplicative b).add x y = x + y + b * x * y := rfl

/-- The map `x ↦ 1 + b x` sends the multiplicative law to the multiplication. -/
noncomputable def toMultiplicativePath {R : Type u} [CommRing R] (b x y : R) :
    Path (1 + b * (show R from (multiplicative b).add x y)) ((1 + b * x) * (1 + b * y)) :=
  Path.stepChain (by
    show 1 + b * (x + y + b * x * y) = _
    ring)

/-- The operation `x + y + x² y` isn't commutative, so it isn't a formal group law. -/
theorem no_law : ¬ ∃ F : MotivicFGL, ∃ e : Int → F.R, Function.Injective e ∧
    ∀ x y : Int, F.add (e x) (e y) = e (x + y + x * x * y) := by
  rintro ⟨F, e, he, h⟩
  have h1 := he ((h 1 2).symm.trans ((F.add_comm _ _).toEq.trans (h 2 1)))
  exact absurd h1 (by decide)

end MotivicOps
end ComputationalPaths
