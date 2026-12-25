/-
Copyright (c) 2025 Computational Paths contributors.
Released under the MIT license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz
-/
import ComputationalPaths.Path.CompPath.PushoutPaths.Amalgamation

/-!
# Free groups as words

Words in generators and their inverses, the free group, and winding numbers of words in one
generator.
-/

namespace ComputationalPaths
namespace Path
namespace CompPath

open Pushout
open Wedge
universe u v
variable {A : Type u} {B : Type u} {C : Type u}
variable {f : C → A} {g : C → B}

/-! ## Words in Generators and their Inverses, and Free Groups

`GeneratorWord α` consists of words in the letters `a` and `a⁻¹` for `a : α`, with no
cancellation.  Its quotient by cancellation is the free group on `α`, `FreeGroupOn α`,
with the universal property `FreeGroupOn.lift` and `FreeGroupOn.lift_unique`.  The
free group on one generator is `ℤ` (`OneGeneratorWord.freeGroupOnUnitEquivInt`).
-/

/-- Words in generators and their inverses: a left letter `a` stands for `a`, a right
letter `a` for `a⁻¹`.  This is an alias for `FreeProductWord α α`.

Words are not reduced, so this is not the free group on `α`: the word `a a⁻¹` is not
the empty word (`GeneratorWord.genTimesGenInv_ne_nil`).  The free group is the quotient
`FreeGroupOn α`. -/
noncomputable def GeneratorWord (α : Type u) : Type u := FreeProductWord α α

namespace GeneratorWord

variable {α : Type u}

/-- Empty word (identity element). -/
noncomputable def nil : GeneratorWord α := FreeProductWord.nil

/-- A positive generator (g⁺). -/
noncomputable def gen (a : α) : GeneratorWord α := FreeProductWord.singleLeft a

/-- An inverse generator (g⁻¹). -/
noncomputable def genInv (a : α) : GeneratorWord α := FreeProductWord.singleRight a

/-- Concatenation of words, without cancellation. -/
noncomputable def mul (w₁ w₂ : GeneratorWord α) : GeneratorWord α :=
  FreeProductWord.concat w₁ w₂

/-- Length of a word. -/
noncomputable def length : GeneratorWord α → Nat := FreeProductWord.length

/-- The word for a⁺ ⋅ a⁻¹. -/
noncomputable def genTimesGenInv (a : α) : GeneratorWord α :=
  mul (gen a) (genInv a)

/-- The word for a⁻¹ ⋅ a⁺. -/
noncomputable def genInvTimesGen (a : α) : GeneratorWord α :=
  mul (genInv a) (gen a)

noncomputable instance : One (GeneratorWord α) := ⟨nil⟩
noncomputable instance : Mul (GeneratorWord α) := ⟨mul⟩

@[simp] theorem one_def : (1 : GeneratorWord α) = nil := rfl
@[simp] theorem mul_def (w₁ w₂ : GeneratorWord α) : w₁ * w₂ = mul w₁ w₂ := rfl

@[simp] theorem one_mul (w : GeneratorWord α) : 1 * w = w := rfl

@[simp] theorem mul_one (w : GeneratorWord α) : w * 1 = w :=
  FreeProductWord.concat_nil_right w

theorem mul_assoc (w₁ w₂ w₃ : GeneratorWord α) : (w₁ * w₂) * w₃ = w₁ * (w₂ * w₃) :=
  FreeProductWord.concat_assoc w₁ w₂ w₃

/-- Words in one generator and its inverse.

This is not the free group on one generator, since `a a⁻¹` is not the empty word.  The
free group on one generator is `FreeGroupOn Unit`, which is equivalent to `ℤ`
(`OneGeneratorWord.freeGroupOnUnitEquivInt`). -/
abbrev OneGeneratorWord := GeneratorWord Unit

/-- Words in two generators and their inverses.

This is not the free group on two generators, which is `FreeGroupOn Bool`. -/
abbrev TwoGeneratorWord := GeneratorWord Bool

/-- The word `a`. -/
noncomputable def genA : TwoGeneratorWord := gen false

/-- The word `b`. -/
noncomputable def genB : TwoGeneratorWord := gen true

/-- The word `a⁻¹`. -/
noncomputable def genAInv : TwoGeneratorWord := genInv false

/-- The word `b⁻¹`. -/
noncomputable def genBInv : TwoGeneratorWord := genInv true

/-- The word `a b a⁻¹ b⁻¹`. -/
noncomputable def commutator : TwoGeneratorWord :=
  genA * genB * genAInv * genBInv

/-- The commutator has length 4. -/
theorem commutator_length : commutator.length = 4 := rfl

/-- The word `a a⁻¹` is not the empty word. -/
theorem genTimesGenInv_ne_nil (a : α) : genTimesGenInv a ≠ nil := by
  intro h
  exact absurd (_root_.congrArg FreeProductWord.length h)
    (show ¬ (2 = 0) by decide)

/-! ### Cancellation -/

/-- One cancellation of `a a⁻¹` or `a⁻¹ a` at some place in a word. -/
inductive Cancel : GeneratorWord α → GeneratorWord α → Prop where
  | genGenInv (a : α) (rest : GeneratorWord α) :
      Cancel (.consLeft a (.consRight a rest)) rest
  | genInvGen (a : α) (rest : GeneratorWord α) :
      Cancel (.consRight a (.consLeft a rest)) rest
  | consLeft (a : α) {w w' : GeneratorWord α} :
      Cancel w w' → Cancel (.consLeft a w) (.consLeft a w')
  | consRight (a : α) {w w' : GeneratorWord α} :
      Cancel w w' → Cancel (.consRight a w) (.consRight a w')

/-- A word is freely reduced if nothing cancels in it.  This is different from
`FreeProductWord.isReduced`, which accepts `a a⁻¹` and rejects `a a`. -/
def IsFreelyReduced (w : GeneratorWord α) : Prop := ∀ w', ¬ Cancel w w'

/-- The word with sides exchanged and order reversed, which represents the inverse. -/
noncomputable def formalInv : GeneratorWord α → GeneratorWord α
  | .nil => .nil
  | .consLeft a rest => mul (formalInv rest) (genInv a)
  | .consRight a rest => mul (formalInv rest) (gen a)

end GeneratorWord

/-- The free group on `α`: words in generators and their inverses, up to
cancellation. -/
def FreeGroupOn (α : Type u) : Type u := Quot (GeneratorWord.Cancel (α := α))

namespace FreeGroupOn

open GeneratorWord

variable {α : Type u}

/-- The class of a word. -/
def ofWord (w : GeneratorWord α) : FreeGroupOn α := Quot.mk _ w

/-- The class of a generator. -/
noncomputable def of (a : α) : FreeGroupOn α := ofWord (gen a)

/-- The class of the empty word. -/
noncomputable def one : FreeGroupOn α := ofWord nil

private theorem cancel_mul_right {w w' : GeneratorWord α} (h : Cancel w w')
    (v : GeneratorWord α) : Cancel (GeneratorWord.mul w v) (GeneratorWord.mul w' v) := by
  induction h with
  | genGenInv a rest => exact .genGenInv a (GeneratorWord.mul rest v)
  | genInvGen a rest => exact .genInvGen a (GeneratorWord.mul rest v)
  | consLeft a _ ih => exact .consLeft a ih
  | consRight a _ ih => exact .consRight a ih

private theorem cancel_mul_left (v : GeneratorWord α) {w w' : GeneratorWord α}
    (h : Cancel w w') : Cancel (GeneratorWord.mul v w) (GeneratorWord.mul v w') := by
  induction v with
  | nil => exact h
  | consLeft a _ ih => exact .consLeft a ih
  | consRight a _ ih => exact .consRight a ih

/-- Multiplication is concatenation of representatives. -/
noncomputable def mul (x y : FreeGroupOn α) : FreeGroupOn α :=
  Quot.lift
    (fun w => Quot.lift (fun v => ofWord (GeneratorWord.mul w v))
      (fun _ _ h => Quot.sound (cancel_mul_left w h)) y)
    (fun w w' h => by
      induction y using Quot.ind with
      | _ v => exact Quot.sound (cancel_mul_right h v)) x

theorem one_mul (x : FreeGroupOn α) : mul one x = x := by
  induction x using Quot.ind with
  | _ w => rfl

theorem mul_one (x : FreeGroupOn α) : mul x one = x := by
  induction x using Quot.ind with
  | _ w => exact _root_.congrArg ofWord (GeneratorWord.mul_one w)

theorem mul_assoc (x y z : FreeGroupOn α) : mul (mul x y) z = mul x (mul y z) := by
  induction x using Quot.ind with
  | _ w₁ =>
    induction y using Quot.ind with
    | _ w₂ =>
      induction z using Quot.ind with
      | _ w₃ => exact _root_.congrArg ofWord (GeneratorWord.mul_assoc w₁ w₂ w₃)

private theorem formalInv_mul_self (w : GeneratorWord α) :
    mul (ofWord (formalInv w)) (ofWord w) = one := by
  induction w with
  | nil => rfl
  | consLeft a rest ih =>
      refine Eq.trans ?_ ih
      show mul (mul (ofWord (formalInv rest)) (ofWord (genInv a)))
        (ofWord (.consLeft a rest)) = _
      rw [mul_assoc]
      exact _root_.congrArg (mul (ofWord (formalInv rest)))
        (Quot.sound (Cancel.genInvGen a rest))
  | consRight a rest ih =>
      refine Eq.trans ?_ ih
      show mul (mul (ofWord (formalInv rest)) (ofWord (gen a)))
        (ofWord (.consRight a rest)) = _
      rw [mul_assoc]
      exact _root_.congrArg (mul (ofWord (formalInv rest)))
        (Quot.sound (Cancel.genGenInv a rest))

private theorem self_mul_formalInv (w : GeneratorWord α) :
    mul (ofWord w) (ofWord (formalInv w)) = one := by
  induction w with
  | nil => rfl
  | consLeft a rest ih =>
      show mul (mul (ofWord (gen a)) (ofWord rest))
        (mul (ofWord (formalInv rest)) (ofWord (genInv a))) = one
      rw [mul_assoc, ← mul_assoc (ofWord rest), ih, one_mul]
      exact Quot.sound (Cancel.genGenInv a .nil)
  | consRight a rest ih =>
      show mul (mul (ofWord (genInv a)) (ofWord rest))
        (mul (ofWord (formalInv rest)) (ofWord (gen a))) = one
      rw [mul_assoc, ← mul_assoc (ofWord rest), ih, one_mul]
      exact Quot.sound (Cancel.genInvGen a .nil)

/-- The inverse: reverse a representative and exchange generators with inverses. -/
noncomputable def inv (x : FreeGroupOn α) : FreeGroupOn α :=
  Quot.lift (fun w => ofWord (formalInv w))
    (fun w w' h => by
      -- inverses in a monoid are unique
      have hw : ofWord w = ofWord w' := Quot.sound h
      calc ofWord (formalInv w)
          = mul (ofWord (formalInv w)) (mul (ofWord w') (ofWord (formalInv w'))) := by
            rw [self_mul_formalInv, mul_one]
        _ = mul (mul (ofWord (formalInv w)) (ofWord w)) (ofWord (formalInv w')) := by
            rw [hw, mul_assoc]
        _ = ofWord (formalInv w') := by rw [formalInv_mul_self, one_mul]) x

theorem inv_mul_cancel (x : FreeGroupOn α) : mul (inv x) x = one := by
  induction x using Quot.ind with
  | _ w => exact formalInv_mul_self w

theorem mul_inv_cancel (x : FreeGroupOn α) : mul x (inv x) = one := by
  induction x using Quot.ind with
  | _ w => exact self_mul_formalInv w

section Lift

variable {K : Type u} [One K] [Mul K] [Inv K]
variable (hone_mul : ∀ x : K, 1 * x = x)
variable (hmul_assoc : ∀ x y z : K, (x * y) * z = x * (y * z))
variable (hinv_mul : ∀ x : K, x⁻¹ * x = 1) (hmul_inv : ∀ x : K, x * x⁻¹ = 1)

/-- The homomorphism from the free group to a group `K` with given values on the
generators. -/
noncomputable def lift (φ : α → K) : FreeGroupOn α → K :=
  Quot.lift (FreeProductUniversal.wordLift φ (fun a => (φ a)⁻¹))
    (fun _ _ h => by
      induction h with
      | genGenInv a rest =>
          exact (hmul_assoc _ _ _).symm.trans (by rw [hmul_inv, hone_mul])
      | genInvGen a rest =>
          exact (hmul_assoc _ _ _).symm.trans (by rw [hinv_mul, hone_mul])
      | consLeft a _ ih => exact _root_.congrArg (φ a * ·) ih
      | consRight a _ ih => exact _root_.congrArg ((φ a)⁻¹ * ·) ih)

theorem lift_mul (φ : α → K) (x y : FreeGroupOn α) :
    lift hone_mul hmul_assoc hinv_mul hmul_inv φ (mul x y) =
      lift hone_mul hmul_assoc hinv_mul hmul_inv φ x *
        lift hone_mul hmul_assoc hinv_mul hmul_inv φ y := by
  induction x using Quot.ind with
  | _ w =>
    induction y using Quot.ind with
    | _ v => exact FreeProductUniversal.wordLift_concat hone_mul hmul_assoc _ _ w v

theorem lift_of (hmul_one : ∀ x : K, x * 1 = x) (φ : α → K) (a : α) :
    lift hone_mul hmul_assoc hinv_mul hmul_inv φ (of a) = φ a :=
  hmul_one (φ a)

/-- The induced homomorphism is the only one with the given values on the
generators. -/
theorem lift_unique (hmul_one : ∀ x : K, x * 1 = x) (φ : α → K)
    (ψ : FreeGroupOn α → K) (ψ_one : ψ one = 1)
    (ψ_mul : ∀ x y, ψ (mul x y) = ψ x * ψ y) (ψ_of : ∀ a, ψ (of a) = φ a) :
    ψ = lift hone_mul hmul_assoc hinv_mul hmul_inv φ := by
  have ψ_inv (a : α) : ψ (ofWord (genInv a)) = (φ a)⁻¹ := by
    have h : ψ (ofWord (genInv a)) * φ a = 1 := by
      rw [← ψ_of a, ← ψ_mul, ← ψ_one]
      exact _root_.congrArg ψ (Quot.sound (Cancel.genInvGen a .nil))
    rw [← hmul_one (ψ _), ← hmul_inv (φ a), ← hmul_assoc, h, hone_mul]
  funext x
  induction x using Quot.ind with
  | _ w =>
    induction w with
    | nil => exact ψ_one
    | consLeft a rest ih =>
        refine (ψ_mul (of a) (ofWord rest)).trans ?_
        rw [ψ_of]
        exact _root_.congrArg (φ a * ·) ih
    | consRight a rest ih =>
        refine (ψ_mul (ofWord (genInv a)) (ofWord rest)).trans ?_
        rw [ψ_inv]
        exact _root_.congrArg ((φ a)⁻¹ * ·) ih

end Lift
end FreeGroupOn

/-! ## Winding Numbers of Words in One Generator

A word in one generator and its inverse has a winding number: +1 for each occurrence
of the generator and -1 for each occurrence of its inverse.  The winding number
determines the word up to cancellation (`OneGeneratorWord.toInt_eq_iff`), and it
determines a freely reduced word (`OneGeneratorWord.eq_of_toInt_eq`), but not an arbitrary
word (`OneGeneratorWord.toInt_not_injective`).  Hence the free group on one generator is
`ℤ`.
-/

namespace OneGeneratorWord

/-- The winding number of a word in one generator and its inverse. -/
noncomputable def toInt : GeneratorWord.OneGeneratorWord → Int
  | .nil => 0
  | .consLeft () rest => 1 + toInt rest
  | .consRight () rest => -1 + toInt rest

/-- The word `aⁿ`. -/
noncomputable def ofNat : Nat → GeneratorWord.OneGeneratorWord
  | 0 => .nil
  | n + 1 => .consLeft () (ofNat n)

/-- The word `(a⁻¹)ⁿ`. -/
noncomputable def ofNegNat : Nat → GeneratorWord.OneGeneratorWord
  | 0 => .nil
  | n + 1 => .consRight () (ofNegNat n)

/-- toInt of the generator is 1. -/
@[simp] theorem toInt_gen : toInt (GeneratorWord.gen ()) = 1 := by
  simp [GeneratorWord.gen, FreeProductWord.singleLeft, toInt]

/-- toInt of the inverse generator is -1. -/
@[simp] theorem toInt_genInv : toInt (GeneratorWord.genInv ()) = -1 := by
  simp [GeneratorWord.genInv, FreeProductWord.singleRight, toInt]

/-- Helper: toInt is additive with respect to FreeProductWord.concat. -/
theorem toInt_concat (w₁ w₂ : GeneratorWord.OneGeneratorWord) :
    toInt (FreeProductWord.concat w₁ w₂) = toInt w₁ + toInt w₂ := by
  induction w₁ with
  | nil => simp [FreeProductWord.concat, toInt]
  | consLeft x rest ih =>
      simp only [FreeProductWord.concat, toInt]
      rw [ih, Int.add_assoc]
  | consRight y rest ih =>
      simp only [FreeProductWord.concat, toInt]
      rw [ih, Int.add_assoc]

/-- toInt is additive with respect to multiplication. -/
theorem toInt_mul (w₁ w₂ : GeneratorWord.OneGeneratorWord) :
    toInt (w₁ * w₂) = toInt w₁ + toInt w₂ :=
  toInt_concat w₁ w₂

/-- toInt of ofNat n is n. -/
theorem toInt_ofNat (n : Nat) : toInt (ofNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [ofNat, toInt]
      rw [ih]
      -- 1 + n = n + 1
      exact Int.add_comm 1 n

/-- toInt of ofNegNat n is -n. -/
theorem toInt_ofNegNat (n : Nat) : toInt (ofNegNat n) = -n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [ofNegNat, toInt]
      rw [ih]
      -- -1 + -n = -(n + 1)
      rw [← Int.neg_add, Int.add_comm]
      rfl

/-- On unreduced words the winding number is not injective: `a a⁻¹` and the empty word
both have winding number zero. -/
theorem toInt_not_injective : ¬ Function.Injective toInt := fun h =>
  GeneratorWord.genTimesGenInv_ne_nil () (h (show toInt _ = toInt GeneratorWord.nil from by decide))

/-- The word `aᵏ`, for an integer `k`. -/
noncomputable def ofInt : Int → GeneratorWord.OneGeneratorWord
  | .ofNat n => ofNat n
  | .negSucc n => ofNegNat (n + 1)

@[simp] theorem toInt_ofInt (k : Int) : toInt (ofInt k) = k := by
  cases k with
  | ofNat n => exact toInt_ofNat n
  | negSucc n => exact toInt_ofNegNat (n + 1)

/-- Cancellation does not change the winding number. -/
theorem toInt_cancel {w w' : GeneratorWord.OneGeneratorWord}
    (h : GeneratorWord.Cancel w w') : toInt w = toInt w' := by
  induction h with
  | genGenInv a rest => simp only [toInt]; omega
  | genInvGen a rest => simp only [toInt]; omega
  | consLeft a _ ih => simp only [toInt, ih]
  | consRight a _ ih => simp only [toInt, ih]

private theorem gen_mul_ofInt (k : Int) :
    FreeGroupOn.mul (FreeGroupOn.of ()) (FreeGroupOn.ofWord (ofInt k)) =
      FreeGroupOn.ofWord (ofInt (1 + k)) := by
  cases k with
  | ofNat n =>
      rw [show (1 : Int) + Int.ofNat n = Int.ofNat (n + 1) from Int.add_comm _ _]
      rfl
  | negSucc n =>
      refine (Quot.sound (GeneratorWord.Cancel.genGenInv () (ofNegNat n))).trans ?_
      cases n with
      | zero => rfl
      | succ n =>
          rw [show (1 : Int) + Int.negSucc (n + 1) = Int.negSucc n by omega]
          rfl

private theorem genInv_mul_ofInt (k : Int) :
    FreeGroupOn.mul (FreeGroupOn.ofWord (GeneratorWord.genInv ()))
        (FreeGroupOn.ofWord (ofInt k)) =
      FreeGroupOn.ofWord (ofInt (-1 + k)) := by
  cases k with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
          refine (Quot.sound (GeneratorWord.Cancel.genInvGen () (ofNat n))).trans ?_
          rw [show (-1 : Int) + Int.ofNat (n + 1) = Int.ofNat n by
            simp only [Int.ofNat_eq_natCast]; omega]
          rfl
  | negSucc n =>
      rw [show (-1 : Int) + Int.negSucc n = Int.negSucc (n + 1) by omega]
      rfl

/-- Every word cancels to the power given by its winding number. -/
theorem ofWord_eq_ofInt (w : GeneratorWord.OneGeneratorWord) :
    FreeGroupOn.ofWord w = FreeGroupOn.ofWord (ofInt (toInt w)) := by
  induction w with
  | nil => rfl
  | consLeft a rest ih =>
      exact (_root_.congrArg (FreeGroupOn.mul (FreeGroupOn.of ())) ih).trans
        (gen_mul_ofInt _)
  | consRight a rest ih =>
      exact (_root_.congrArg
        (FreeGroupOn.mul (FreeGroupOn.ofWord (GeneratorWord.genInv ()))) ih).trans
        (genInv_mul_ofInt _)

/-- **The free group on one generator is `ℤ`.** -/
noncomputable def freeGroupOnUnitEquivInt : SimpleEquiv (FreeGroupOn Unit) Int where
  toFun := Quot.lift toInt (fun _ _ => toInt_cancel)
  invFun := fun k => FreeGroupOn.ofWord (ofInt k)
  left_inv := by
    intro x
    induction x using Quot.ind with
    | _ w => exact (ofWord_eq_ofInt w).symm
  right_inv := toInt_ofInt

/-- The equivalence with `ℤ` sends products to sums. -/
theorem freeGroupOnUnitEquivInt_mul (x y : FreeGroupOn Unit) :
    freeGroupOnUnitEquivInt.toFun (FreeGroupOn.mul x y) =
      freeGroupOnUnitEquivInt.toFun x + freeGroupOnUnitEquivInt.toFun y := by
  induction x using Quot.ind with
  | _ w =>
    induction y using Quot.ind with
    | _ v => exact toInt_concat w v

/-- Two words have the same winding number exactly when they are equal in the free
group on one generator. -/
theorem toInt_eq_iff (w w' : GeneratorWord.OneGeneratorWord) :
    toInt w = toInt w' ↔ FreeGroupOn.ofWord w = FreeGroupOn.ofWord w' :=
  ⟨fun h => by rw [ofWord_eq_ofInt w, ofWord_eq_ofInt w', h],
    fun h => _root_.congrArg freeGroupOnUnitEquivInt.toFun h⟩

/-- A freely reduced word in one generator is a power of the generator. -/
theorem eq_ofInt_of_isFreelyReduced (w : GeneratorWord.OneGeneratorWord)
    (h : GeneratorWord.IsFreelyReduced w) : w = ofInt (toInt w) := by
  induction w with
  | nil => rfl
  | consLeft a rest ih =>
      have ih := ih fun w' hw' => h _ (.consLeft a hw')
      cases rest with
      | nil => rfl
      | consRight b rest => exact absurd (.genGenInv a rest) (h rest)
      | consLeft b rest =>
          show _ = ofInt (1 + toInt _)
          generalize toInt (FreeProductWord.consLeft b rest) = k at ih ⊢
          cases k with
          | ofNat n =>
              rw [ih, show (1 : Int) + Int.ofNat n = Int.ofNat (n + 1) from Int.add_comm _ _]
              rfl
          | negSucc n => exact absurd ih (by simp [ofInt, ofNegNat])
  | consRight a rest ih =>
      have ih := ih fun w' hw' => h _ (.consRight a hw')
      cases rest with
      | nil => rfl
      | consLeft b rest => exact absurd (.genInvGen a rest) (h rest)
      | consRight b rest =>
          show _ = ofInt (-1 + toInt _)
          generalize toInt (FreeProductWord.consRight b rest) = k at ih ⊢
          cases k with
          | ofNat n =>
              cases n with
              | zero =>
                  exact nomatch show FreeProductWord.consRight b rest = .nil from ih
              | succ n =>
                  exact nomatch
                    show FreeProductWord.consRight b rest = .consLeft () (ofNat n) from ih
          | negSucc n =>
              rw [ih, show (-1 : Int) + Int.negSucc n = Int.negSucc (n + 1) by omega]
              rfl

/-- On freely reduced words the winding number is injective. -/
theorem eq_of_toInt_eq {w w' : GeneratorWord.OneGeneratorWord}
    (hw : GeneratorWord.IsFreelyReduced w) (hw' : GeneratorWord.IsFreelyReduced w')
    (h : toInt w = toInt w') : w = w' := by
  rw [eq_ofInt_of_isFreelyReduced w hw, eq_ofInt_of_isFreelyReduced w' hw', h]

end OneGeneratorWord
end CompPath
end Path
end ComputationalPaths
