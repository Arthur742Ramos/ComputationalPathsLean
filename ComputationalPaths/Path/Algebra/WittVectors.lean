/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.Basic.Core
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Witt Vectors

A p-typical Witt vector over a commutative ring is a sequence of coefficients.
Its ghost components are the numbers `w_n = ∑ p ^ i * a_i ^ (p ^ (n - i))`.  The
ring operations, Frobenius and Verschiebung are described by what they do to the
ghost components.

## Key Constructions
- `PTypicalWittVector`, `BigWittVector`, `TruncatedWittVector`: the vectors.
- `ghostComponent`, `ghost_injective`: the ghost components, which determine a
  vector if `p` is not a zero divisor.
- `WittGhostOps`: operations with the right ghost components.  If `p` is not a zero
  divisor they are unique and satisfy the laws of a ring (`WittGhostOps.toRingOps`);
  in general they need not (`exists_ghostOps_add_zero_ne`).
- `WittRingOps`, `wittRingOps`: operations that also satisfy the laws of a
  commutative ring; they exist over every commutative ring, by Mathlib's construction.
- `FrobeniusOp`, `verschiebungMap`: Frobenius and Verschiebung, with `F V = p`.
- `teichmueller`: the Teichmüller lift, which is multiplicative and not additive.
- `add_coeff_one`: the second coefficient of a sum for `p = 2`.
- `wittMap`: functoriality.

## References
- Serre, "Local Fields"
- Hazewinkel, "Formal Groups and Applications"
- Rabinoff, "The Theory of Witt Vectors"
-/

namespace ComputationalPaths
namespace Path
namespace Algebra
namespace WittVectors

universe u v

/-! ## p-typical Witt vectors -/

/-- A p-typical Witt vector: a sequence of coefficients. -/
structure PTypicalWittVector (p : Nat) (R : Type u) where
  /-- The coefficients. -/
  coeff : Nat → R

/-- Witt vectors with the same coefficients are equal. -/
noncomputable def ptypical_ext {p : Nat} {R : Type u} (a b : PTypicalWittVector p R)
    (h : ∀ n, Path (a.coeff n) (b.coeff n)) : Path a b :=
  Path.mk [] (by cases a; cases b; congr; funext n; exact (h n).proof)

variable {p : Nat} {R : Type u} [CommRing R]

/-! ## The ghost components -/

/-- The ghost component `w_n = ∑ p ^ i * a_i ^ (p ^ (n - i))`, for `i ≤ n`. -/
def ghostComponent (n : Nat) (a : PTypicalWittVector p R) : R :=
  ∑ i ∈ Finset.range (n + 1), (p : R) ^ i * a.coeff i ^ p ^ (n - i)

/-- The ghost component of index zero is the first coefficient. -/
noncomputable def ghost_at_zero (a : PTypicalWittVector p R) :
    Path (ghostComponent 0 a) (a.coeff 0) :=
  Path.stepChain (by simp [ghostComponent])

/-- The ghost component of index one. -/
noncomputable def ghost_at_one (a : PTypicalWittVector p R) :
    Path (ghostComponent 1 a) (a.coeff 0 ^ p + p * a.coeff 1) :=
  Path.stepChain (by simp [ghostComponent, Finset.sum_range_succ])

/-- The last coefficient enters a ghost component linearly. -/
theorem ghost_last (n : Nat) (a : PTypicalWittVector p R) :
    ghostComponent n a =
      (∑ i ∈ Finset.range n, (p : R) ^ i * a.coeff i ^ p ^ (n - i)) + p ^ n * a.coeff n := by
  rw [ghostComponent, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one]

/-- If `p` is not a zero divisor, the ghost components determine the vector. -/
theorem ghost_injective (hp : ∀ x : R, (p : R) * x = 0 → x = 0) {a b : PTypicalWittVector p R}
    (h : ∀ n, ghostComponent n a = ghostComponent n b) : a = b := by
  have hpow : ∀ (n : Nat) (x : R), (p : R) ^ n * x = 0 → x = 0 := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      rw [pow_succ, mul_assoc] at hx
      exact hp x (ih _ hx)
  have hc : ∀ n, a.coeff n = b.coeff n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hn := h n
      rw [ghost_last, ghost_last] at hn
      have hs : (∑ i ∈ Finset.range n, (p : R) ^ i * a.coeff i ^ p ^ (n - i)) =
          ∑ i ∈ Finset.range n, (p : R) ^ i * b.coeff i ^ p ^ (n - i) :=
        Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.mp hi)]
      rw [hs, add_right_inj] at hn
      refine sub_eq_zero.mp (hpow n _ ?_)
      rw [mul_sub, hn, sub_self]
  exact (ptypical_ext a b fun n => Path.stepChain (hc n)).toEq

/-! ## Big Witt vectors -/

/-- A big Witt vector: a coefficient for every positive number.  The one at zero is
not used. -/
structure BigWittVector (R : Type u) where
  /-- The coefficients. -/
  coeff : Nat → R

/-- Big Witt vectors with the same coefficients are equal. -/
noncomputable def bigWitt_ext {R : Type u} (a b : BigWittVector R)
    (h : ∀ n, Path (a.coeff n) (b.coeff n)) : Path a b :=
  Path.mk [] (by cases a; cases b; congr; funext n; exact (h n).proof)

/-- The big Witt vector of a p-typical one: the coefficient of index `n` is put at
`p ^ n`, and the other coefficients are zero. -/
def ptypicalToBig (a : PTypicalWittVector p R) : BigWittVector R where
  coeff m := if p ^ Nat.log p m = m then a.coeff (Nat.log p m) else 0

/-- The coefficients at the powers of `p`. -/
noncomputable def ptypicalToBig_pow (hp : 1 < p) (a : PTypicalWittVector p R) (n : Nat) :
    Path ((ptypicalToBig a).coeff (p ^ n)) (a.coeff n) :=
  Path.stepChain (by simp [ptypicalToBig, Nat.log_pow hp])

/-- The other coefficients are zero. -/
theorem ptypicalToBig_eq_zero (a : PTypicalWittVector p R) {m : Nat} (hm : ∀ n, p ^ n ≠ m) :
    (ptypicalToBig a).coeff m = 0 := by
  simp [ptypicalToBig, hm]

/-- For `p = 2` the coefficient at `4` is the third one, and the one at `6` is zero. -/
theorem ptypicalToBig_two (a : PTypicalWittVector 2 R) :
    (ptypicalToBig a).coeff 4 = a.coeff 2 ∧ (ptypicalToBig a).coeff 6 = 0 := by
  constructor
  · exact (ptypicalToBig_pow (p := 2) (by decide) a 2).toEq
  · have h : Nat.log 2 6 = 2 := by decide
    show (if 2 ^ Nat.log 2 6 = 6 then a.coeff (Nat.log 2 6) else (0 : R)) = 0
    rw [h]
    exact if_neg (by decide)

/-! ## Ring operations

Sums and products of Witt vectors are the ones of the ghost components.  They are
given by universal polynomials; we take them from Mathlib. -/

/-- Operations on Witt vectors that become the operations of `R` on every ghost
component.  If `p` is a zero divisor in `R`, this doesn't determine them, and they
need not satisfy the laws of a ring: see `exists_ghostOps_add_zero_ne`. -/
structure WittGhostOps (p : Nat) (R : Type u) [CommRing R] where
  zero : PTypicalWittVector p R
  one : PTypicalWittVector p R
  add : PTypicalWittVector p R → PTypicalWittVector p R → PTypicalWittVector p R
  mul : PTypicalWittVector p R → PTypicalWittVector p R → PTypicalWittVector p R
  neg : PTypicalWittVector p R → PTypicalWittVector p R
  ghost_zero : ∀ n, Path (ghostComponent n zero) 0
  ghost_one : ∀ n, Path (ghostComponent n one) 1
  ghost_add : ∀ n a b,
    Path (ghostComponent n (add a b)) (ghostComponent n a + ghostComponent n b)
  ghost_mul : ∀ n a b,
    Path (ghostComponent n (mul a b)) (ghostComponent n a * ghostComponent n b)
  ghost_neg : ∀ n a, Path (ghostComponent n (neg a)) (-ghostComponent n a)

/-- Operations with the right ghost components that satisfy the laws of a
commutative ring. -/
structure WittRingOps (p : Nat) (R : Type u) [CommRing R] extends WittGhostOps p R where
  add_assoc : ∀ a b c, Path (add (add a b) c) (add a (add b c))
  add_comm : ∀ a b, Path (add a b) (add b a)
  add_zero : ∀ a, Path (add a zero) a
  add_neg : ∀ a, Path (add a (neg a)) zero
  mul_assoc : ∀ a b c, Path (mul (mul a b) c) (mul a (mul b c))
  mul_comm : ∀ a b, Path (mul a b) (mul b a)
  mul_one : ∀ a, Path (mul a one) a
  mul_add : ∀ a b c, Path (mul a (add b c)) (add (mul a b) (mul a c))

section Mathlib

variable [hp : Fact p.Prime]

/-- The Witt vector of Mathlib with the same coefficients. -/
def toMathlib (a : PTypicalWittVector p R) : WittVector p R := WittVector.mk p a.coeff

/-- The vector with the coefficients of a Witt vector of Mathlib. -/
def ofMathlib (x : WittVector p R) : PTypicalWittVector p R := ⟨x.coeff⟩

/-- The ghost components defined here are the ones of Mathlib. -/
theorem ghost_ofMathlib (n : Nat) (x : WittVector p R) :
    ghostComponent n (ofMathlib x) = WittVector.ghostComponent n x := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow]
  simp [ghostComponent, ofMathlib]

/-- The same in the other direction. -/
theorem ghost_toMathlib (n : Nat) (a : PTypicalWittVector p R) :
    WittVector.ghostComponent n (toMathlib a) = ghostComponent n a :=
  (ghost_ofMathlib n (toMathlib a)).symm

/-- The ring operations exist over every commutative ring, with all the laws. -/
noncomputable def wittRingOps : WittRingOps p R where
  zero := ofMathlib 0
  one := ofMathlib 1
  add a b := ofMathlib (toMathlib a + toMathlib b)
  mul a b := ofMathlib (toMathlib a * toMathlib b)
  neg a := ofMathlib (-toMathlib a)
  ghost_zero n := Path.stepChain (by rw [ghost_ofMathlib, map_zero])
  ghost_one n := Path.stepChain (by rw [ghost_ofMathlib, map_one])
  ghost_add n a b := Path.stepChain (by
    rw [ghost_ofMathlib, map_add, ghost_toMathlib, ghost_toMathlib])
  ghost_mul n a b := Path.stepChain (by
    rw [ghost_ofMathlib, map_mul, ghost_toMathlib, ghost_toMathlib])
  ghost_neg n a := Path.stepChain (by
    rw [ghost_ofMathlib, map_neg, ghost_toMathlib])
  add_assoc a b c := Path.stepChain (_root_.congrArg ofMathlib
    (_root_.add_assoc (toMathlib a) (toMathlib b) (toMathlib c)))
  add_comm a b := Path.stepChain (_root_.congrArg ofMathlib
    (_root_.add_comm (toMathlib a) (toMathlib b)))
  add_zero a := Path.stepChain (_root_.congrArg ofMathlib (_root_.add_zero (toMathlib a)))
  add_neg a := Path.stepChain (_root_.congrArg ofMathlib (add_neg_cancel (toMathlib a)))
  mul_assoc a b c := Path.stepChain (_root_.congrArg ofMathlib
    (_root_.mul_assoc (toMathlib a) (toMathlib b) (toMathlib c)))
  mul_comm a b := Path.stepChain (_root_.congrArg ofMathlib
    (_root_.mul_comm (toMathlib a) (toMathlib b)))
  mul_one a := Path.stepChain (_root_.congrArg ofMathlib (_root_.mul_one (toMathlib a)))
  mul_add a b c := Path.stepChain (_root_.congrArg ofMathlib
    (_root_.mul_add (toMathlib a) (toMathlib b) (toMathlib c)))

end Mathlib

namespace WittGhostOps

variable (W : WittGhostOps p R)

/-- If `p` is not a zero divisor, there is only one addition. -/
theorem add_unique (W' : WittGhostOps p R) (hp : ∀ x : R, (p : R) * x = 0 → x = 0)
    (a b : PTypicalWittVector p R) : W.add a b = W'.add a b :=
  ghost_injective hp fun n => by rw [(W.ghost_add n a b).toEq, (W'.ghost_add n a b).toEq]

/-- If `p` is not a zero divisor, there is only one multiplication. -/
theorem mul_unique (W' : WittGhostOps p R) (hp : ∀ x : R, (p : R) * x = 0 → x = 0)
    (a b : PTypicalWittVector p R) : W.mul a b = W'.mul a b :=
  ghost_injective hp fun n => by rw [(W.ghost_mul n a b).toEq, (W'.ghost_mul n a b).toEq]

/-- If `p` is not a zero divisor, the laws of a ring follow from the ones of `R`,
because the ghost components determine a vector. -/
noncomputable def toRingOps (hp : ∀ x : R, (p : R) * x = 0 → x = 0) : WittRingOps p R where
  toWittGhostOps := W
  add_assoc a b c := Path.stepChain (ghost_injective hp fun n => by
    simp only [(W.ghost_add n _ _).toEq, _root_.add_assoc])
  add_comm a b := Path.stepChain (ghost_injective hp fun n => by
    rw [(W.ghost_add n a b).toEq, (W.ghost_add n b a).toEq, _root_.add_comm])
  add_zero a := Path.stepChain (ghost_injective hp fun n => by
    rw [(W.ghost_add n _ _).toEq, (W.ghost_zero n).toEq, _root_.add_zero])
  add_neg a := Path.stepChain (ghost_injective hp fun n => by
    rw [(W.ghost_add n _ _).toEq, (W.ghost_neg n a).toEq, (W.ghost_zero n).toEq,
      add_neg_cancel])
  mul_assoc a b c := Path.stepChain (ghost_injective hp fun n => by
    simp only [(W.ghost_mul n _ _).toEq, _root_.mul_assoc])
  mul_comm a b := Path.stepChain (ghost_injective hp fun n => by
    rw [(W.ghost_mul n a b).toEq, (W.ghost_mul n b a).toEq, _root_.mul_comm])
  mul_one a := Path.stepChain (ghost_injective hp fun n => by
    rw [(W.ghost_mul n _ _).toEq, (W.ghost_one n).toEq, _root_.mul_one])
  mul_add a b c := Path.stepChain (ghost_injective hp fun n => by
    simp only [(W.ghost_mul n _ _).toEq, (W.ghost_add n _ _).toEq, _root_.mul_add])

end WittGhostOps

/-! ## Verschiebung -/

/-- Verschiebung shifts the coefficients by one and puts a zero in front. -/
def verschiebungMap (a : PTypicalWittVector p R) : PTypicalWittVector p R where
  coeff
    | 0 => 0
    | n + 1 => a.coeff n

/-- The first ghost component of a shifted vector is zero. -/
noncomputable def ghost_verschiebung_zero (a : PTypicalWittVector p R) :
    Path (ghostComponent 0 (verschiebungMap a)) 0 :=
  Path.trans (ghost_at_zero _) (Path.stepChain rfl)

/-- The others are `p` times the ones of the vector. -/
noncomputable def ghost_verschiebung (hp : p ≠ 0) (n : Nat) (a : PTypicalWittVector p R) :
    Path (ghostComponent (n + 1) (verschiebungMap a)) (p * ghostComponent n a) :=
  Path.stepChain (by
    rw [ghostComponent, Finset.sum_range_succ', ghostComponent, Finset.mul_sum]
    have h₀ : (p : R) ^ 0 * (verschiebungMap a).coeff 0 ^ p ^ (n + 1 - 0) = 0 := by
      show (p : R) ^ 0 * (0 : R) ^ p ^ (n + 1 - 0) = 0
      rw [zero_pow (pow_ne_zero _ hp), mul_zero]
    rw [h₀, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_add_right, pow_succ']
    exact mul_assoc _ _ _)

/-! ## Frobenius -/

/-- A map that shifts the ghost components by one, as Frobenius does.  If `p` is not
a zero divisor there is only one (`FrobeniusOp.frob_unique`); otherwise the ghost
components don't determine it. -/
structure FrobeniusOp (p : Nat) (R : Type u) [CommRing R] where
  frob : PTypicalWittVector p R → PTypicalWittVector p R
  ghost_frob : ∀ n a, Path (ghostComponent n (frob a)) (ghostComponent (n + 1) a)

/-- If `p` is not a zero divisor, there is only one Frobenius map. -/
theorem FrobeniusOp.frob_unique (F F' : FrobeniusOp p R)
    (hp : ∀ x : R, (p : R) * x = 0 → x = 0) (a : PTypicalWittVector p R) :
    F.frob a = F'.frob a :=
  ghost_injective hp fun n => by rw [(F.ghost_frob n a).toEq, (F'.ghost_frob n a).toEq]

/-- Frobenius exists over every commutative ring, by Mathlib's construction. -/
noncomputable def frobeniusOp [Fact p.Prime] : FrobeniusOp p R where
  frob a := ofMathlib (WittVector.frobenius (toMathlib a))
  ghost_frob n a := Path.stepChain (by
    rw [ghost_ofMathlib, WittVector.ghostComponent_frobenius, ghost_toMathlib])

/-- The first coefficient of the image, computed from the ghost components. -/
noncomputable def frob_coeff_zero (F : FrobeniusOp p R) (a : PTypicalWittVector p R) :
    Path ((F.frob a).coeff 0) (a.coeff 0 ^ p + p * a.coeff 1) :=
  Path.trans (Path.symm (ghost_at_zero _)) (Path.trans (F.ghost_frob 0 a) (ghost_at_one a))

/-- The iterates of a Frobenius map. -/
def iterFrob (F : FrobeniusOp p R) : Nat → PTypicalWittVector p R → PTypicalWittVector p R
  | 0 => id
  | n + 1 => F.frob ∘ iterFrob F n

/-- The `k`-th iterate shifts the ghost components by `k`. -/
theorem ghost_iterFrob (F : FrobeniusOp p R) (k n : Nat) (a : PTypicalWittVector p R) :
    ghostComponent n (iterFrob F k a) = ghostComponent (n + k) a := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    show ghostComponent n (F.frob (iterFrob F k a)) = _
    rw [(F.ghost_frob n _).toEq, ih, Nat.add_right_comm, Nat.add_assoc]

/-- Frobenius after Verschiebung is multiplication by `p`. -/
noncomputable def ghost_frob_verschiebung (F : FrobeniusOp p R) (hp : p ≠ 0) (n : Nat)
    (a : PTypicalWittVector p R) :
    Path (ghostComponent n (F.frob (verschiebungMap a))) (p * ghostComponent n a) :=
  Path.trans (F.ghost_frob n _) (ghost_verschiebung hp n a)

/-! ## Teichmüller lift -/

/-- The Teichmüller representative `(r, 0, 0, …)`. -/
def teichmueller (p : Nat) (r : R) : PTypicalWittVector p R where
  coeff
    | 0 => r
    | _ + 1 => 0

/-- Its ghost components are powers of `r`. -/
noncomputable def ghost_teichmueller (n : Nat) (r : R) :
    Path (ghostComponent n (teichmueller p r)) (r ^ p ^ n) :=
  Path.stepChain (by
    rw [ghostComponent, Finset.sum_range_succ',
      Finset.sum_eq_zero (fun i hi => ?_), zero_add]
    · simp [teichmueller]
    · have h : p ^ (n - (i + 1)) ≠ 0 ∨ (p : R) ^ (i + 1) = 0 := by
        rcases Nat.eq_zero_or_pos p with h | h
        · right; simp [h]
        · left; exact (Nat.pow_pos h).ne'
      show (p : R) ^ (i + 1) * (0 : R) ^ p ^ (n - (i + 1)) = 0
      rcases h with h | h
      · rw [zero_pow h, mul_zero]
      · rw [h, zero_mul])

/-- If `2 = 0` in `R`, a ghost component only sees the first coefficient. -/
theorem ghost_of_two_eq_zero (h2 : (2 : R) = 0) (n : Nat) (a : PTypicalWittVector 2 R) :
    ghostComponent n a = a.coeff 0 ^ 2 ^ n := by
  have h2' : ((2 : Nat) : R) = 0 := by exact_mod_cast h2
  rw [ghostComponent, Finset.sum_range_succ', Finset.sum_eq_zero (fun i _ => ?_)]
  · simp
  · rw [h2', zero_pow (Nat.succ_ne_zero i), zero_mul]

/-- The laws of a ring don't follow from the ghost components.  If `2 = 0` in `R`, as
in `ZMod 2`, computing with the first coefficients and putting zeros behind them has
the right ghost components for `p = 2`, but adding zero then erases the other
coefficients. -/
theorem exists_ghostOps_add_zero_ne [Nontrivial R] (h2 : (2 : R) = 0) :
    ∃ (W : WittGhostOps 2 R) (a : PTypicalWittVector 2 R), W.add a W.zero ≠ a := by
  have hadd : ∀ (n : Nat) (x y : R), (x + y) ^ 2 ^ n = x ^ 2 ^ n + y ^ 2 ^ n := by
    intro n x y
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
      calc (x ^ 2 ^ n + y ^ 2 ^ n) ^ 2
          = (x ^ 2 ^ n) ^ 2 + (y ^ 2 ^ n) ^ 2 + 2 * (x ^ 2 ^ n * y ^ 2 ^ n) := by ring
        _ = (x ^ 2 ^ n) ^ 2 + (y ^ 2 ^ n) ^ 2 := by rw [h2, zero_mul, _root_.add_zero]
  have hneg : ∀ x : R, -x = x := fun x => by
    rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
  refine ⟨
    { zero := teichmueller 2 0
      one := teichmueller 2 1
      add := fun a b => teichmueller 2 (a.coeff 0 + b.coeff 0)
      mul := fun a b => teichmueller 2 (a.coeff 0 * b.coeff 0)
      neg := fun a => teichmueller 2 (a.coeff 0)
      ghost_zero := fun n => Path.stepChain (by
        rw [(ghost_teichmueller n _).toEq, zero_pow (pow_ne_zero n two_ne_zero)])
      ghost_one := fun n => Path.stepChain (by rw [(ghost_teichmueller n _).toEq, one_pow])
      ghost_add := fun n a b => Path.stepChain (by
        rw [(ghost_teichmueller n _).toEq, ghost_of_two_eq_zero h2, ghost_of_two_eq_zero h2,
          hadd])
      ghost_mul := fun n a b => Path.stepChain (by
        rw [(ghost_teichmueller n _).toEq, ghost_of_two_eq_zero h2, ghost_of_two_eq_zero h2,
          mul_pow])
      ghost_neg := fun n a => Path.stepChain (by
        rw [(ghost_teichmueller n _).toEq, ghost_of_two_eq_zero h2, hneg]) },
    ⟨fun _ => 1⟩, fun h => ?_⟩
  exact zero_ne_one (_root_.congrArg (fun v => PTypicalWittVector.coeff v 1) h)

/-- The Teichmüller lift is multiplicative. -/
theorem teichmueller_mul (W : WittRingOps p R) (hp : ∀ x : R, (p : R) * x = 0 → x = 0)
    (r s : R) : teichmueller p (r * s) = W.mul (teichmueller p r) (teichmueller p s) :=
  ghost_injective hp fun n => by
    rw [(W.ghost_mul n _ _).toEq, (ghost_teichmueller n _).toEq, (ghost_teichmueller n _).toEq,
      (ghost_teichmueller n _).toEq, mul_pow]

/-- It is not additive: over the integers and for `p = 2` the lift of `2` differs
from the sum of two lifts of `1`. -/
theorem teichmueller_not_additive (W : WittRingOps 2 Int) :
    teichmueller 2 (1 + 1 : Int) ≠ W.add (teichmueller 2 1) (teichmueller 2 1) := by
  intro h
  have h' := _root_.congrArg (ghostComponent 1) h
  rw [(W.ghost_add 1 _ _).toEq, (ghost_teichmueller 1 _).toEq,
    (ghost_teichmueller 1 _).toEq] at h'
  exact absurd h' (by decide)

/-- The second coefficient of a sum for `p = 2`.  It has a term from the first
coefficients, so the sum is not the one of the coefficients. -/
theorem add_coeff_one (W : WittRingOps 2 Int) (a b : PTypicalWittVector 2 Int) :
    (W.add a b).coeff 0 = a.coeff 0 + b.coeff 0 ∧
      (W.add a b).coeff 1 = a.coeff 1 + b.coeff 1 - a.coeff 0 * b.coeff 0 := by
  have h₀ := (W.ghost_add 0 a b).toEq
  rw [(ghost_at_zero _).toEq, (ghost_at_zero _).toEq, (ghost_at_zero _).toEq] at h₀
  refine ⟨h₀, ?_⟩
  have h₁ := (W.ghost_add 1 a b).toEq
  rw [(ghost_at_one _).toEq, (ghost_at_one _).toEq, (ghost_at_one _).toEq, h₀] at h₁
  push_cast at h₁
  have h₂ : (a.coeff 0 + b.coeff 0) ^ 2 =
      a.coeff 0 ^ 2 + 2 * (a.coeff 0 * b.coeff 0) + b.coeff 0 ^ 2 := by ring
  rw [h₂] at h₁
  linarith

/-! ## Truncated Witt vectors -/

/-- A Witt vector of length `n`. -/
structure TruncatedWittVector (p : Nat) (n : Nat) (R : Type u) where
  /-- The coefficients. -/
  coeff : Fin n → R

/-- The first `n` coefficients. -/
def truncate {n : Nat} {R : Type u} (a : PTypicalWittVector p R) :
    TruncatedWittVector p n R where
  coeff i := a.coeff i.val

/-- The ghost component of index `n` only depends on the first `n + 1` coefficients. -/
theorem ghost_eq_of_truncate {n : Nat} {a b : PTypicalWittVector p R}
    (h : (truncate a : TruncatedWittVector p (n + 1) R) = truncate b) :
    ghostComponent n a = ghostComponent n b := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := congrFun (_root_.congrArg TruncatedWittVector.coeff h)
    ⟨i, Finset.mem_range.mp hi⟩
  rw [show a.coeff i = b.coeff i from hi']

/-- It does depend on the last of them: shifting `1` by one gives a vector with the
same truncation to length one as zero, and another ghost component of index one. -/
theorem truncate_not_enough :
    ∃ a b : PTypicalWittVector 2 Int,
      (truncate a : TruncatedWittVector 2 1 Int) = truncate b ∧
        ghostComponent 1 a ≠ ghostComponent 1 b := by
  refine ⟨verschiebungMap (teichmueller 2 1), ⟨fun _ => 0⟩, ?_, ?_⟩
  · show TruncatedWittVector.mk _ = TruncatedWittVector.mk _
    congr 1
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  · decide

/-! ## Functoriality -/

/-- The map on Witt vectors given by a map of coefficients. -/
def wittMap {S : Type v} (f : R → S) (a : PTypicalWittVector p R) :
    PTypicalWittVector p S where
  coeff n := f (a.coeff n)

/-- A ring homomorphism commutes with the ghost components. -/
noncomputable def ghost_wittMap {S : Type v} [CommRing S] (f : R →+* S) (n : Nat)
    (a : PTypicalWittVector p R) :
    Path (ghostComponent n (wittMap f a)) (f (ghostComponent n a)) :=
  Path.stepChain (by simp [ghostComponent, wittMap])

/-- It commutes with Verschiebung.  This needs `f 0 = 0`. -/
theorem wittMap_verschiebung {S : Type v} [CommRing S] (f : R →+* S)
    (a : PTypicalWittVector p R) :
    wittMap f (verschiebungMap a) = verschiebungMap (wittMap f a) := by
  refine (ptypical_ext _ _ fun n => Path.stepChain ?_).toEq
  cases n with
  | zero => exact map_zero f
  | succ n => rfl

end WittVectors
end Algebra
end Path
end ComputationalPaths
