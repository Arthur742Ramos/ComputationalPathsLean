/-
# Crystalline Cohomology via Computational Paths

Crystalline cohomology, divided power structures, PD-envelopes, de Rham-Witt
complex, comparison with de Rham, F-crystals, Dieudonné modules, with laws given by
computational paths.  Several records hold only part of the usual definition; their
docstrings say which part.

The operators satisfy `F V = p` (`fv_witt`, `fv_relation`, `fv_identity`), where `p · x` is
the sum of `p` copies of `x`, and divided powers satisfy
`γ_n(x) γ_m(x) = C(n+m, n) γ_{n+m}(x)`.  Mathlib's Witt vectors and divided power ideals are
examples (`WittVectors.ofPrime`, `DieudonneModule.wittModule`, `DividedPower.ofIdeal`), and
for them the versions of these laws without the numerical factor are false
(`WittVectors.ofPrime_fv_ne`, `DividedPower.padic_gamma_one_mul_ne`).

## References

- Berthelot, "Cohomologie cristalline des schémas de caractéristique p > 0"
- Illusie, "Complexe de de Rham-Witt et cohomologie cristalline"
- Fontaine, "Groupes p-divisibles sur les corps locaux"
-/

import ComputationalPaths.Path.Basic
import Mathlib.RingTheory.DividedPowers.Padic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller

namespace ComputationalPaths
namespace Path
namespace Algebra

universe u v w

/-! ## Natural multiples -/

/-- The multiple `n · x`: the sum of `n` copies of `x`. -/
def natMul {M : Type u} (add : M → M → M) (zero : M) : Nat → M → M
  | 0, _ => zero
  | n + 1, x => add (natMul add zero n x) x

/-- In a ring, `natMul` is multiplication by the image of `n`. -/
theorem natMul_eq_mul {A : Type u} [CommRing A] (n : Nat) (x : A) :
    natMul (· + ·) 0 n x = x * n := by
  induction n with
  | zero => simp [natMul]
  | succ n ih => simp only [natMul, ih]; push_cast; ring

/-- The sum `f 0 + ... + f (n - 1)`. -/
def sumBelow {M : Type u} (add : M → M → M) (zero : M) (f : Nat → M) : Nat → M
  | 0 => zero
  | n + 1 => add (sumBelow add zero f n) (f n)

/-- In a ring, `sumBelow` is the sum over `Finset.range n`. -/
theorem sumBelow_eq_sum {A : Type u} [CommRing A] (f : Nat → A) (n : Nat) :
    sumBelow (· + ·) 0 f n = (Finset.range n).sum f := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih => simp only [sumBelow, ih, Finset.sum_range_succ]

/-- The power `a ^ n`: the product of `n` copies of `a`. -/
def natPow {M : Type u} (mul : M → M → M) (one : M) (a : M) : Nat → M
  | 0 => one
  | n + 1 => mul (natPow mul one a n) a

/-- In a ring, `natPow` is the usual power. -/
theorem natPow_eq_pow {A : Type u} [CommRing A] (a : A) (n : Nat) :
    natPow (· * ·) 1 a n = a ^ n := by
  induction n with
  | zero => simp [natPow]
  | succ n ih => simp only [natPow, ih, pow_succ]

/-! ## Divided Power Structures -/

/-- A divided power (PD) structure on an ideal of a commutative semiring: the laws of the
semiring, closure of the ideal, and the laws of Berthelot for the operations `γ_n`. -/
structure DividedPower (R : Type u) where
  add : R → R → R
  mul : R → R → R
  zero : R
  one : R
  ideal : R → Prop
  ideal_zero : ideal zero
  ideal_add : ∀ x y : R, ideal x → ideal y → ideal (add x y)
  ideal_mul : ∀ a x : R, ideal x → ideal (mul a x)
  gamma : Nat → R → R  -- divided power operations γ_n
  gamma_mem : ∀ n : Nat, n ≠ 0 → ∀ x : R, ideal x → ideal (gamma n x)
  gamma_zero : ∀ x : R, ideal x → Path (gamma 0 x) one
  gamma_one : ∀ x : R, ideal x → Path (gamma 1 x) x
  gamma_add : ∀ n m : Nat, ∀ x : R, ideal x →
    Path (mul (gamma n x) (gamma m x))
      (natMul add zero ((n + m).choose n) (gamma (n + m) x))  -- binomial law
  gamma_comp : ∀ n m : Nat, m ≠ 0 → ∀ x : R, ideal x →
    Path (gamma n (gamma m x))
      (natMul add zero (Nat.uniformBell n m) (gamma (n * m) x))  -- (nm)!/(n!(m!)^n)
  gamma_sum : ∀ n : Nat, ∀ x y : R, ideal x → ideal y →
    Path (gamma n (add x y))
      (sumBelow add zero (fun i => mul (gamma i x) (gamma (n - i) y)) (n + 1))
  gamma_mul : ∀ n : Nat, ∀ a x : R, ideal x →
    Path (gamma n (mul a x)) (mul (natPow mul one a n) (gamma n x))
  add_assoc : ∀ a b c : R, Path (add (add a b) c) (add a (add b c))
  add_comm : ∀ a b : R, Path (add a b) (add b a)
  mul_assoc : ∀ a b c : R, Path (mul (mul a b) c) (mul a (mul b c))
  add_zero : ∀ a : R, Path (add a zero) a
  zero_add : ∀ a : R, Path (add zero a) a
  mul_one : ∀ a : R, Path (mul a one) a
  one_mul : ∀ a : R, Path (mul one a) a
  mul_comm : ∀ a b : R, Path (mul a b) (mul b a)
  add_mul : ∀ a b c : R, Path (mul (add a b) c) (add (mul a c) (mul b c))
  zero_mul : ∀ a : R, Path (mul zero a) zero

namespace DividedPower

variable {R : Type u} (DP : DividedPower R)

theorem gamma_zero_eq (x : R) (h : DP.ideal x) : DP.gamma 0 x = DP.one :=
  (DP.gamma_zero x h).toEq

theorem gamma_one_eq (x : R) (h : DP.ideal x) : DP.gamma 1 x = x :=
  (DP.gamma_one x h).toEq

noncomputable def gamma_add_eq (n m : Nat) (x : R) (h : DP.ideal x) :
    DP.mul (DP.gamma n x) (DP.gamma m x) =
      natMul DP.add DP.zero ((n + m).choose n) (DP.gamma (n + m) x) :=
  (DP.gamma_add n m x h).toEq

noncomputable def add_assoc_eq (a b c : R) :
    DP.add (DP.add a b) c = DP.add a (DP.add b c) :=
  (DP.add_assoc a b c).toEq

noncomputable def mul_assoc_eq (a b c : R) :
    DP.mul (DP.mul a b) c = DP.mul a (DP.mul b c) :=
  (DP.mul_assoc a b c).toEq

theorem mul_comm_eq (a b : R) : DP.mul a b = DP.mul b a :=
  (DP.mul_comm a b).toEq

noncomputable def add_four_assoc (a b c d : R) :
    Path (DP.add (DP.add (DP.add a b) c) d)
         (DP.add a (DP.add b (DP.add c d))) :=
  Path.trans (DP.add_assoc (DP.add a b) c d)
             (DP.add_assoc a b (DP.add c d))

noncomputable def mul_four_assoc (a b c d : R) :
    Path (DP.mul (DP.mul (DP.mul a b) c) d)
         (DP.mul a (DP.mul b (DP.mul c d))) :=
  Path.trans (DP.mul_assoc (DP.mul a b) c d)
             (DP.mul_assoc a b (DP.mul c d))

noncomputable def zero_neutral_both (a : R) :
    Path (DP.add (DP.add DP.zero a) DP.zero) a :=
  Path.trans (DP.add_zero (DP.add DP.zero a)) (DP.zero_add a)

noncomputable def one_neutral_both (a : R) :
    Path (DP.mul (DP.mul DP.one a) DP.one) a :=
  Path.trans (DP.mul_one (DP.mul DP.one a)) (DP.one_mul a)

/-- A multiple can be taken after multiplying: `(n · a) b ⤳ n · (a b)`. -/
noncomputable def natMul_mul (a b : R) :
    ∀ n : Nat, Path (DP.mul (natMul DP.add DP.zero n a) b)
      (natMul DP.add DP.zero n (DP.mul a b))
  | 0 => DP.zero_mul b
  | n + 1 =>
      Path.trans (DP.add_mul (natMul DP.add DP.zero n a) a b)
        (congrArg (fun y => DP.add y (DP.mul a b)) (natMul_mul a b n))

/-- Triple gamma product: `γ_n γ_m γ_l = C(n+m, n) · C(n+m+l, n+m) · γ_{n+m+l}`. -/
noncomputable def gamma_triple (n m l : Nat) (x : R) (h : DP.ideal x) :
    Path (DP.mul (DP.mul (DP.gamma n x) (DP.gamma m x)) (DP.gamma l x))
         (natMul DP.add DP.zero ((n + m).choose n)
           (natMul DP.add DP.zero ((n + m + l).choose (n + m)) (DP.gamma (n + m + l) x))) :=
  Path.trans
    (congrArg (fun y => DP.mul y (DP.gamma l x)) (DP.gamma_add n m x h))
    (Path.trans (DP.natMul_mul (DP.gamma (n + m) x) (DP.gamma l x) ((n + m).choose n))
      (congrArg (natMul DP.add DP.zero ((n + m).choose n)) (DP.gamma_add (n + m) l x h)))

/-- A divided power structure on an ideal, in Mathlib's sense, is one here. -/
noncomputable def ofIdeal {A : Type u} [CommRing A] {I : Ideal A} (hI : DividedPowers I) :
    DividedPower A where
  add := (· + ·)
  mul := (· * ·)
  zero := 0
  one := 1
  ideal := (· ∈ I)
  ideal_zero := I.zero_mem
  ideal_add := fun _ _ hx hy => I.add_mem hx hy
  ideal_mul := fun a _ hx => I.mul_mem_left a hx
  gamma := hI.dpow
  gamma_mem := fun _ hn _ hx => hI.dpow_mem hn hx
  gamma_zero := fun _ h => Path.stepChain (hI.dpow_zero h)
  gamma_one := fun _ h => Path.stepChain (hI.dpow_one h)
  gamma_add := fun n m x h => Path.stepChain (by
    rw [natMul_eq_mul, hI.mul_dpow h, _root_.mul_comm])
  gamma_comp := fun n m hm x h => Path.stepChain (by
    rw [natMul_eq_mul, hI.dpow_comp hm h, _root_.mul_comm])
  gamma_sum := fun _ _ _ hx hy => Path.stepChain (by
    rw [sumBelow_eq_sum, hI.dpow_add' hx hy])
  gamma_mul := fun _ _ _ hx => Path.stepChain (by rw [natPow_eq_pow, hI.dpow_mul hx])
  add_assoc := fun a b c => Path.stepChain (_root_.add_assoc a b c)
  add_comm := fun a b => Path.stepChain (_root_.add_comm a b)
  mul_assoc := fun a b c => Path.stepChain (_root_.mul_assoc a b c)
  add_zero := fun a => Path.stepChain (_root_.add_zero a)
  zero_add := fun a => Path.stepChain (_root_.zero_add a)
  mul_one := fun a => Path.stepChain (_root_.mul_one a)
  one_mul := fun a => Path.stepChain (_root_.one_mul a)
  mul_comm := fun a b => Path.stepChain (_root_.mul_comm a b)
  add_mul := fun a b c => Path.stepChain (_root_.add_mul a b c)
  zero_mul := fun a => Path.stepChain (MulZeroClass.zero_mul a)

/-- The ideal `(p)` of the `p`-adic integers with its divided powers `x ^ n / n!`. -/
noncomputable def padic (p : Nat) [Fact p.Prime] : DividedPower ℤ_[p] :=
  ofIdeal (PadicInt.dividedPowers p)

/-- The binomial factor is needed: for `x = p` in the `p`-adic integers, `γ₁(x) γ₁(x)` is
`2 · γ₂(x)`, which differs from `γ₂(x)`. -/
theorem padic_gamma_one_mul_ne (p : Nat) [Fact p.Prime] :
    (padic p).mul ((padic p).gamma 1 (p : ℤ_[p])) ((padic p).gamma 1 (p : ℤ_[p])) ≠
      (padic p).gamma 2 (p : ℤ_[p]) := by
  have hmem : (padic p).ideal (p : ℤ_[p]) := Ideal.mem_span_singleton_self _
  have hp : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  intro h
  have h2 := ((padic p).gamma_add 1 1 (p : ℤ_[p]) hmem).toEq
  have h1 : (padic p).gamma 1 (p : ℤ_[p]) = p := ((padic p).gamma_one _ hmem).toEq
  rw [h] at h2
  have h3 : (padic p).gamma 2 (p : ℤ_[p]) = (padic p).gamma 2 (p : ℤ_[p]) * ((2 : Nat) : ℤ_[p]) :=
    h2.trans (natMul_eq_mul 2 _)
  rw [h1] at h
  change (p : ℤ_[p]) * p = _ at h
  rw [← h] at h3
  have h4 : (p : ℤ_[p]) * p = 0 := by push_cast at h3; linear_combination -h3
  exact hp (mul_self_eq_zero.mp h4)

end DividedPower

/-! ## PD-Envelopes -/

/-- A map of a ring with divided powers to itself that commutes with the `γ_n`.  A PD-envelope
is a new ring with a universal property; that is not recorded here (the fields `inclusion`
and `universal` only say that a value equals itself). -/
structure PDEnvelope (R : Type u) where
  base_ring : DividedPower R
  envelope : R → R
  inclusion : ∀ x : R, Path (envelope x) (envelope x)  -- canonical map
  universal : ∀ x : R, base_ring.ideal x →
    Path (envelope x) (envelope x)
  envelope_gamma : ∀ n : Nat, ∀ x : R, base_ring.ideal x →
    Path (base_ring.gamma n (envelope x)) (envelope (base_ring.gamma n x))

namespace PDEnvelope

variable {R : Type u} (PDE : PDEnvelope R)

noncomputable def envelope_gamma_eq (n : Nat) (x : R) (h : PDE.base_ring.ideal x) :
    PDE.base_ring.gamma n (PDE.envelope x) = PDE.envelope (PDE.base_ring.gamma n x) :=
  (PDE.envelope_gamma n x h).toEq

noncomputable def envelope_self (x : R) : Path (PDE.envelope x) (PDE.envelope x) :=
  Path.refl _

end PDEnvelope

/-! ## Crystalline Site and Cohomology -/

/-- The crystalline site data. -/
structure CrystallineSite (S : Type u) where
  base : S
  thickening : S → S
  pd_structure : S → Prop
  morphism : S → S → Type u
  comp_morph : ∀ a b c : S, morphism a b → morphism b c → morphism a c
  id_morph : ∀ a : S, morphism a a
  comp_assoc_morph : ∀ a b c d : S,
    ∀ (f : morphism a b) (g : morphism b c) (h : morphism c d),
    Path (comp_morph a c d (comp_morph a b c f g) h)
         (comp_morph a b d f (comp_morph b c d g h))
  id_left_morph : ∀ a b : S, ∀ f : morphism a b,
    Path (comp_morph a a b (id_morph a) f) f
  id_right_morph : ∀ a b : S, ∀ f : morphism a b,
    Path (comp_morph a b b f (id_morph b)) f

namespace CrystallineSite

variable {S : Type u} (CS : CrystallineSite S)

noncomputable def comp_assoc_eq (a b c d : S) (f : CS.morphism a b) (g : CS.morphism b c) (h : CS.morphism c d) :
    CS.comp_morph a c d (CS.comp_morph a b c f g) h =
    CS.comp_morph a b d f (CS.comp_morph b c d g h) :=
  (CS.comp_assoc_morph a b c d f g h).toEq

noncomputable def id_left_eq (a b : S) (f : CS.morphism a b) :
    CS.comp_morph a a b (CS.id_morph a) f = f :=
  (CS.id_left_morph a b f).toEq

noncomputable def id_right_eq (a b : S) (f : CS.morphism a b) :
    CS.comp_morph a b b f (CS.id_morph b) = f :=
  (CS.id_right_morph a b f).toEq

noncomputable def id_both_sides (a b : S) (f : CS.morphism a b) :
    Path (CS.comp_morph a a b (CS.id_morph a) (CS.comp_morph a b b f (CS.id_morph b))) f :=
  Path.trans
    (congrArg (CS.comp_morph a a b (CS.id_morph a)) (CS.id_right_morph a b f))
    (CS.id_left_morph a b f)

end CrystallineSite

/-! ## Crystalline Cohomology Groups -/

/-- Crystalline cohomology. -/
structure CrystallineCohomology (X : Type u) where
  group : Int → Type u
  zero_elem : ∀ n : Int, group n
  add : ∀ n : Int, group n → group n → group n
  add_assoc : ∀ n : Int, ∀ a b c : group n,
    Path (add n (add n a b) c) (add n a (add n b c))
  add_zero : ∀ n : Int, ∀ a : group n, Path (add n a (zero_elem n)) a
  zero_add : ∀ n : Int, ∀ a : group n, Path (add n (zero_elem n) a) a
  frobenius : ∀ n : Int, group n → group n
  frobenius_additive : ∀ n : Int, ∀ a b : group n,
    Path (frobenius n (add n a b)) (add n (frobenius n a) (frobenius n b))
  -- Cup product
  cup : ∀ n m : Int, group n → group m → group (n + m)

namespace CrystallineCohomology

variable {X : Type u} (CC : CrystallineCohomology X)

noncomputable def add_assoc_eq (n : Int) (a b c : CC.group n) :
    CC.add n (CC.add n a b) c = CC.add n a (CC.add n b c) :=
  (CC.add_assoc n a b c).toEq

theorem add_zero_eq (n : Int) (a : CC.group n) : CC.add n a (CC.zero_elem n) = a :=
  (CC.add_zero n a).toEq

noncomputable def frobenius_additive_eq (n : Int) (a b : CC.group n) :
    CC.frobenius n (CC.add n a b) = CC.add n (CC.frobenius n a) (CC.frobenius n b) :=
  (CC.frobenius_additive n a b).toEq

noncomputable def frobenius_zero (n : Int) :
    Path (CC.frobenius n (CC.zero_elem n)) (CC.frobenius n (CC.zero_elem n)) :=
  Path.refl _

noncomputable def add_four_assoc (n : Int) (a b c d : CC.group n) :
    Path (CC.add n (CC.add n (CC.add n a b) c) d)
         (CC.add n a (CC.add n b (CC.add n c d))) :=
  Path.trans (CC.add_assoc n (CC.add n a b) c d)
             (CC.add_assoc n a b (CC.add n c d))

noncomputable def zero_neutral_both (n : Int) (a : CC.group n) :
    Path (CC.add n (CC.add n (CC.zero_elem n) a) (CC.zero_elem n)) a :=
  Path.trans (CC.add_zero n (CC.add n (CC.zero_elem n) a))
             (CC.zero_add n a)

/-- Adding zero before applying Frobenius changes nothing. -/
noncomputable def frobenius_add_zero (n : Int) (a : CC.group n) :
    Path (CC.frobenius n (CC.add n a (CC.zero_elem n))) (CC.frobenius n a) :=
  congrArg (CC.frobenius n) (CC.add_zero n a)

end CrystallineCohomology

/-! ## de Rham-Witt Complex -/

/-- The operators of a de Rham-Witt complex, with all degrees of a level taken together:
`d² = 0`, `F d V = d` and `F V = p`.  The grading, the product, the additivity of `d`, `F`
and `V`, and the laws of the restriction are not recorded. -/
structure DeRhamWittComplex (R : Type u) where
  p : Nat
  prime : p.Prime
  witt_vec : Nat → Type u  -- W_nΩ, all degrees together
  differential : ∀ n : Nat, witt_vec n → witt_vec n  -- d
  frobenius_op : ∀ n : Nat, witt_vec (n + 1) → witt_vec n  -- F
  verschiebung : ∀ n : Nat, witt_vec n → witt_vec (n + 1)  -- V
  restriction : ∀ n : Nat, witt_vec (n + 1) → witt_vec n  -- R
  add_witt : ∀ n : Nat, witt_vec n → witt_vec n → witt_vec n
  zero_witt : ∀ n : Nat, witt_vec n
  add_assoc : ∀ n : Nat, ∀ a b c : witt_vec n,
    Path (add_witt n (add_witt n a b) c) (add_witt n a (add_witt n b c))
  add_zero : ∀ n : Nat, ∀ a : witt_vec n, Path (add_witt n a (zero_witt n)) a
  zero_add : ∀ n : Nat, ∀ a : witt_vec n, Path (add_witt n (zero_witt n) a) a
  -- d² = 0
  d_squared : ∀ n : Nat, ∀ x : witt_vec n,
    Path (differential n (differential n x)) (zero_witt n)
  -- FdV = d
  fdv_eq_d : ∀ n : Nat, ∀ x : witt_vec n,
    Path (frobenius_op n (differential (n + 1) (verschiebung n x))) (differential n x)
  -- FV = p
  fv_identity : ∀ n : Nat, ∀ x : witt_vec n,
    Path (frobenius_op n (verschiebung n x)) (natMul (add_witt n) (zero_witt n) p x)

namespace DeRhamWittComplex

variable {R : Type u} (DRW : DeRhamWittComplex R)

noncomputable def d_squared_eq (n : Nat) (x : DRW.witt_vec n) :
    DRW.differential n (DRW.differential n x) = DRW.zero_witt n :=
  (DRW.d_squared n x).toEq

noncomputable def fdv_eq_d_eq (n : Nat) (x : DRW.witt_vec n) :
    DRW.frobenius_op n (DRW.differential (n + 1) (DRW.verschiebung n x)) = DRW.differential n x :=
  (DRW.fdv_eq_d n x).toEq

noncomputable def fv_identity_eq (n : Nat) (x : DRW.witt_vec n) :
    DRW.frobenius_op n (DRW.verschiebung n x) =
      natMul (DRW.add_witt n) (DRW.zero_witt n) DRW.p x :=
  (DRW.fv_identity n x).toEq

noncomputable def add_assoc_eq (n : Nat) (a b c : DRW.witt_vec n) :
    DRW.add_witt n (DRW.add_witt n a b) c = DRW.add_witt n a (DRW.add_witt n b c) :=
  (DRW.add_assoc n a b c).toEq

/-- Triple d is zero. -/
noncomputable def d_cubed (n : Nat) (x : DRW.witt_vec n) :
    Path (DRW.differential n (DRW.differential n (DRW.differential n x)))
         (DRW.zero_witt n) :=
  DRW.d_squared n (DRW.differential n x)

/-- FV applied twice is multiplication by `p` twice. -/
noncomputable def fv_twice (n : Nat) (x : DRW.witt_vec n) :
    Path (DRW.frobenius_op n (DRW.verschiebung n
      (DRW.frobenius_op n (DRW.verschiebung n x))))
      (natMul (DRW.add_witt n) (DRW.zero_witt n) DRW.p
        (natMul (DRW.add_witt n) (DRW.zero_witt n) DRW.p x)) :=
  Path.trans
    (congrArg (fun y => DRW.frobenius_op n (DRW.verschiebung n y)) (DRW.fv_identity n x))
    (DRW.fv_identity n _)

noncomputable def add_four_assoc (n : Nat) (a b c d : DRW.witt_vec n) :
    Path (DRW.add_witt n (DRW.add_witt n (DRW.add_witt n a b) c) d)
         (DRW.add_witt n a (DRW.add_witt n b (DRW.add_witt n c d))) :=
  Path.trans (DRW.add_assoc n (DRW.add_witt n a b) c d)
             (DRW.add_assoc n a b (DRW.add_witt n c d))

end DeRhamWittComplex

/-! ## Comparison with de Rham Cohomology -/

/-- Comparison isomorphism between crystalline and de Rham. -/
structure CrystallineDeRhamComparison (X : Type u) where
  crys : ∀ n : Int, Type u
  dr : ∀ n : Int, Type u
  comparison : ∀ n : Int, crys n → dr n
  comparison_inv : ∀ n : Int, dr n → crys n
  comp_inv : ∀ n : Int, ∀ x : crys n,
    Path (comparison_inv n (comparison n x)) x
  inv_comp : ∀ n : Int, ∀ y : dr n,
    Path (comparison n (comparison_inv n y)) y

namespace CrystallineDeRhamComparison

variable {X : Type u} (CMP : CrystallineDeRhamComparison X)

noncomputable def comp_inv_eq (n : Int) (x : CMP.crys n) :
    CMP.comparison_inv n (CMP.comparison n x) = x :=
  (CMP.comp_inv n x).toEq

noncomputable def inv_comp_eq (n : Int) (y : CMP.dr n) :
    CMP.comparison n (CMP.comparison_inv n y) = y :=
  (CMP.inv_comp n y).toEq

noncomputable def triple_comp (n : Int) (x : CMP.crys n) :
    Path (CMP.comparison_inv n (CMP.comparison n
      (CMP.comparison_inv n (CMP.comparison n x)))) x :=
  Path.trans
    (congrArg (CMP.comparison_inv n) (CMP.inv_comp n (CMP.comparison n x)))
    (CMP.comp_inv n x)

noncomputable def triple_inv (n : Int) (y : CMP.dr n) :
    Path (CMP.comparison n (CMP.comparison_inv n
      (CMP.comparison n (CMP.comparison_inv n y)))) y :=
  Path.trans
    (congrArg (CMP.comparison n) (CMP.comp_inv n (CMP.comparison_inv n y)))
    (CMP.inv_comp n y)

end CrystallineDeRhamComparison

/-! ## F-Crystals -/

/-- An F-crystal over a ring with a Frobenius: a module with an additive map that is
semilinear over the ring endomorphism `sigma`.  The condition that `F` is invertible after
inverting `p` is not recorded. -/
structure FCrystal (R : Type u) [CommRing R] where
  module : Type u
  add : module → module → module
  zero : module
  smul : R → module → module
  sigma : R →+* R  -- the Frobenius of the base
  frobenius : module → module
  add_assoc : ∀ a b c, Path (add (add a b) c) (add a (add b c))
  add_zero : ∀ a, Path (add a zero) a
  zero_add : ∀ a, Path (add zero a) a
  frob_additive : ∀ a b, Path (frobenius (add a b)) (add (frobenius a) (frobenius b))
  frob_linear : ∀ (r : R) (m : module),
    Path (frobenius (smul r m)) (smul (sigma r) (frobenius m))  -- semilinearity
  one_smul : ∀ a, Path (smul 1 a) a
  zero_smul : ∀ a, Path (smul 0 a) zero
  mul_smul : ∀ r s a, Path (smul (r * s) a) (smul r (smul s a))
  add_smul : ∀ r s a, Path (smul (r + s) a) (add (smul r a) (smul s a))
  smul_add : ∀ r a b, Path (smul r (add a b)) (add (smul r a) (smul r b))

namespace FCrystal

variable {R : Type u} [CommRing R] (FC : FCrystal R)

noncomputable def add_assoc_eq (a b c : FC.module) :
    FC.add (FC.add a b) c = FC.add a (FC.add b c) :=
  (FC.add_assoc a b c).toEq

theorem add_zero_eq (a : FC.module) : FC.add a FC.zero = a :=
  (FC.add_zero a).toEq

noncomputable def frob_additive_eq (a b : FC.module) :
    FC.frobenius (FC.add a b) = FC.add (FC.frobenius a) (FC.frobenius b) :=
  (FC.frob_additive a b).toEq

/-- Frobenius keeps zero: `F(0) = F(0 • 0) = σ(0) • F(0) = 0 • F(0) = 0`. -/
noncomputable def frob_zero : Path (FC.frobenius FC.zero) FC.zero :=
  Path.trans (congrArg FC.frobenius (Path.symm (FC.zero_smul FC.zero)))
    (Path.trans (FC.frob_linear 0 FC.zero)
      (Path.trans (congrArg (fun r => FC.smul r (FC.frobenius FC.zero))
          (Path.stepChain (map_zero FC.sigma)))
        (FC.zero_smul _)))

/-- The unit F-crystal: the base ring with its Frobenius. -/
noncomputable def unit (σ : R →+* R) : FCrystal R where
  module := R
  add := (· + ·)
  zero := 0
  smul := (· * ·)
  sigma := σ
  frobenius := σ
  add_assoc := fun a b c => Path.stepChain (_root_.add_assoc a b c)
  add_zero := fun a => Path.stepChain (_root_.add_zero a)
  zero_add := fun a => Path.stepChain (_root_.zero_add a)
  frob_additive := fun a b => Path.stepChain (map_add σ a b)
  frob_linear := fun r m => Path.stepChain (map_mul σ r m)
  one_smul := fun a => Path.stepChain (_root_.one_mul a)
  zero_smul := fun a => Path.stepChain (MulZeroClass.zero_mul a)
  mul_smul := fun r s a => Path.stepChain (_root_.mul_assoc r s a)
  add_smul := fun r s a => Path.stepChain (_root_.add_mul r s a)
  smul_add := fun r a b => Path.stepChain (_root_.mul_add r a b)

noncomputable def add_four_assoc (a b c d : FC.module) :
    Path (FC.add (FC.add (FC.add a b) c) d)
         (FC.add a (FC.add b (FC.add c d))) :=
  Path.trans (FC.add_assoc (FC.add a b) c d)
             (FC.add_assoc a b (FC.add c d))

noncomputable def zero_neutral_both (a : FC.module) :
    Path (FC.add (FC.add FC.zero a) FC.zero) a :=
  Path.trans (FC.add_zero (FC.add FC.zero a)) (FC.zero_add a)

/-- Frobenius of sum with zero. -/
noncomputable def frob_add_zero (a : FC.module) :
    Path (FC.frobenius (FC.add a FC.zero)) (FC.frobenius a) :=
  congrArg FC.frobenius (FC.add_zero a)

/-- Frobenius distributes over triple sum. -/
noncomputable def frob_triple_add (a b c : FC.module) :
    Path (FC.frobenius (FC.add (FC.add a b) c))
         (FC.add (FC.add (FC.frobenius a) (FC.frobenius b)) (FC.frobenius c)) :=
  Path.trans
    (FC.frob_additive (FC.add a b) c)
    (congrArg (fun x => FC.add x (FC.frobenius c)) (FC.frob_additive a b))

end FCrystal

/-! ## F-Isocrystals and Newton Polygons -/

/-- An F-isocrystal with slopes. -/
structure FIsocrystal (K : Type u) where
  space : Type u
  add : space → space → space
  zero : space
  frobenius : space → space
  slope : space → Int  -- simplified: single slope
  add_assoc : ∀ a b c, Path (add (add a b) c) (add a (add b c))
  add_zero : ∀ a, Path (add a zero) a
  zero_add : ∀ a, Path (add zero a) a
  frob_additive : ∀ a b, Path (frobenius (add a b)) (add (frobenius a) (frobenius b))

namespace FIsocrystal

variable {K : Type u} (FI : FIsocrystal K)

noncomputable def add_assoc_eq (a b c : FI.space) :
    FI.add (FI.add a b) c = FI.add a (FI.add b c) :=
  (FI.add_assoc a b c).toEq

noncomputable def frob_additive_eq (a b : FI.space) :
    FI.frobenius (FI.add a b) = FI.add (FI.frobenius a) (FI.frobenius b) :=
  (FI.frob_additive a b).toEq

noncomputable def frob_add_zero (a : FI.space) :
    Path (FI.frobenius (FI.add a FI.zero)) (FI.frobenius a) :=
  congrArg FI.frobenius (FI.add_zero a)

noncomputable def add_four_assoc (a b c d : FI.space) :
    Path (FI.add (FI.add (FI.add a b) c) d)
         (FI.add a (FI.add b (FI.add c d))) :=
  Path.trans (FI.add_assoc (FI.add a b) c d)
             (FI.add_assoc a b (FI.add c d))

end FIsocrystal

/-! ## Dieudonné Modules -/

/-- The operators of a Dieudonné module: additive maps `F` and `V` with `F V = V F = p`.
The action of the Witt vectors of `k`, and the semilinearity of `F` and `V` over it, are not
recorded. -/
structure DieudonneModule (k : Type u) where
  p : Nat
  prime : p.Prime
  module : Type u
  add : module → module → module
  zero : module
  frobenius : module → module   -- F operator
  verschiebung : module → module -- V operator
  add_assoc : ∀ a b c, Path (add (add a b) c) (add a (add b c))
  add_zero : ∀ a, Path (add a zero) a
  zero_add : ∀ a, Path (add zero a) a
  frob_additive : ∀ a b, Path (frobenius (add a b)) (add (frobenius a) (frobenius b))
  versch_additive : ∀ a b, Path (verschiebung (add a b)) (add (verschiebung a) (verschiebung b))
  -- FV = p
  fv_relation : ∀ x, Path (frobenius (verschiebung x)) (natMul add zero p x)
  -- VF = p
  vf_relation : ∀ x, Path (verschiebung (frobenius x)) (natMul add zero p x)

namespace DieudonneModule

variable {k : Type u} (DM : DieudonneModule k)

/-- Multiplication by `p`. -/
def timesP (x : DM.module) : DM.module := natMul DM.add DM.zero DM.p x

noncomputable def add_assoc_eq (a b c : DM.module) :
    DM.add (DM.add a b) c = DM.add a (DM.add b c) :=
  (DM.add_assoc a b c).toEq

theorem fv_relation_eq (x : DM.module) : DM.frobenius (DM.verschiebung x) = DM.timesP x :=
  (DM.fv_relation x).toEq

theorem vf_relation_eq (x : DM.module) : DM.verschiebung (DM.frobenius x) = DM.timesP x :=
  (DM.vf_relation x).toEq

noncomputable def fv_twice (x : DM.module) :
    Path (DM.frobenius (DM.verschiebung (DM.frobenius (DM.verschiebung x))))
      (DM.timesP (DM.timesP x)) :=
  Path.trans
    (congrArg (fun y => DM.frobenius (DM.verschiebung y)) (DM.fv_relation x))
    (DM.fv_relation _)

noncomputable def vf_twice (x : DM.module) :
    Path (DM.verschiebung (DM.frobenius (DM.verschiebung (DM.frobenius x))))
      (DM.timesP (DM.timesP x)) :=
  Path.trans
    (congrArg (fun y => DM.verschiebung (DM.frobenius y)) (DM.vf_relation x))
    (DM.vf_relation _)

noncomputable def fvfv_triple (x : DM.module) :
    Path (DM.frobenius (DM.verschiebung (DM.frobenius (DM.verschiebung
      (DM.frobenius (DM.verschiebung x))))))
      (DM.timesP (DM.timesP (DM.timesP x))) :=
  Path.trans
    (congrArg (fun y => DM.frobenius (DM.verschiebung y)) (DM.fv_twice x))
    (DM.fv_relation _)

noncomputable def frob_additive_eq (a b : DM.module) :
    DM.frobenius (DM.add a b) = DM.add (DM.frobenius a) (DM.frobenius b) :=
  (DM.frob_additive a b).toEq

noncomputable def versch_additive_eq (a b : DM.module) :
    DM.verschiebung (DM.add a b) = DM.add (DM.verschiebung a) (DM.verschiebung b) :=
  (DM.versch_additive a b).toEq

noncomputable def frob_add_zero (a : DM.module) :
    Path (DM.frobenius (DM.add a DM.zero)) (DM.frobenius a) :=
  congrArg DM.frobenius (DM.add_zero a)

noncomputable def versch_add_zero (a : DM.module) :
    Path (DM.verschiebung (DM.add a DM.zero)) (DM.verschiebung a) :=
  congrArg DM.verschiebung (DM.add_zero a)

noncomputable def add_four_assoc (a b c d : DM.module) :
    Path (DM.add (DM.add (DM.add a b) c) d)
         (DM.add a (DM.add b (DM.add c d))) :=
  Path.trans (DM.add_assoc (DM.add a b) c d)
             (DM.add_assoc a b (DM.add c d))

noncomputable def zero_neutral_both (a : DM.module) :
    Path (DM.add (DM.add DM.zero a) DM.zero) a :=
  Path.trans (DM.add_zero (DM.add DM.zero a)) (DM.zero_add a)

/-- Frobenius distributes over triple sum. -/
noncomputable def frob_triple_add (a b c : DM.module) :
    Path (DM.frobenius (DM.add (DM.add a b) c))
         (DM.add (DM.add (DM.frobenius a) (DM.frobenius b)) (DM.frobenius c)) :=
  Path.trans
    (DM.frob_additive (DM.add a b) c)
    (congrArg (fun x => DM.add x (DM.frobenius c)) (DM.frob_additive a b))

/-- Verschiebung distributes over triple sum. -/
noncomputable def versch_triple_add (a b c : DM.module) :
    Path (DM.verschiebung (DM.add (DM.add a b) c))
         (DM.add (DM.add (DM.verschiebung a) (DM.verschiebung b)) (DM.verschiebung c)) :=
  Path.trans
    (DM.versch_additive (DM.add a b) c)
    (congrArg (fun x => DM.add x (DM.verschiebung c)) (DM.versch_additive a b))

/-- The Witt vectors of a ring of characteristic `p`, with their Frobenius and
Verschiebung.  For a perfect field this is the Dieudonné module of `ℚ_p / ℤ_p` up to the
usual conventions; here only the relations are used. -/
noncomputable def wittModule (p : Nat) [Fact p.Prime] (k : Type u) [CommRing k] [CharP k p] :
    DieudonneModule k where
  p := p
  prime := Fact.out
  module := WittVector p k
  add := (· + ·)
  zero := 0
  frobenius := WittVector.frobenius
  verschiebung := WittVector.verschiebung
  add_assoc := fun a b c => Path.stepChain (_root_.add_assoc a b c)
  add_zero := fun a => Path.stepChain (_root_.add_zero a)
  zero_add := fun a => Path.stepChain (_root_.zero_add a)
  frob_additive := fun a b => Path.stepChain (map_add _ a b)
  versch_additive := fun a b => Path.stepChain (map_add _ a b)
  fv_relation := fun x => Path.stepChain (by
    rw [natMul_eq_mul, WittVector.frobenius_verschiebung])
  vf_relation := fun x => Path.stepChain (by
    rw [natMul_eq_mul, WittVector.verschiebung_frobenius])

end DieudonneModule

/-! ## Witt Vectors -/

/-- The ring of Witt vectors with Frobenius and Verschiebung: the laws of a commutative ring,
`F` additive and multiplicative, `V` additive, `V(x F(y)) = V(x) y` and `F V = p`.  No law is
recorded for the Teichmüller map. -/
structure WittVectors (k : Type u) where
  p : Nat
  prime : p.Prime
  witt : Type u
  add : witt → witt → witt
  mul : witt → witt → witt
  zero : witt
  one : witt
  neg : witt → witt
  frobenius : witt → witt
  verschiebung : witt → witt
  teichmuller : k → witt
  add_assoc : ∀ a b c, Path (add (add a b) c) (add a (add b c))
  mul_assoc : ∀ a b c, Path (mul (mul a b) c) (mul a (mul b c))
  add_zero : ∀ a, Path (add a zero) a
  zero_add : ∀ a, Path (add zero a) a
  mul_one : ∀ a, Path (mul a one) a
  one_mul : ∀ a, Path (mul one a) a
  add_comm : ∀ a b, Path (add a b) (add b a)
  mul_comm : ∀ a b, Path (mul a b) (mul b a)
  neg_add : ∀ a, Path (add (neg a) a) zero
  add_mul : ∀ a b c, Path (mul (add a b) c) (add (mul a c) (mul b c))
  frob_additive : ∀ a b, Path (frobenius (add a b)) (add (frobenius a) (frobenius b))
  frob_mul : ∀ a b, Path (frobenius (mul a b)) (mul (frobenius a) (frobenius b))
  versch_additive : ∀ a b, Path (verschiebung (add a b)) (add (verschiebung a) (verschiebung b))
  versch_mul_frob : ∀ a b,
    Path (verschiebung (mul a (frobenius b))) (mul (verschiebung a) b)
  -- FV = p
  fv_witt : ∀ x, Path (frobenius (verschiebung x)) (natMul add zero p x)

namespace WittVectors

variable {k : Type u} (WV : WittVectors k)

/-- Multiplication by `p`. -/
def timesP (x : WV.witt) : WV.witt := natMul WV.add WV.zero WV.p x

noncomputable def add_assoc_eq (a b c : WV.witt) :
    WV.add (WV.add a b) c = WV.add a (WV.add b c) :=
  (WV.add_assoc a b c).toEq

noncomputable def mul_assoc_eq (a b c : WV.witt) :
    WV.mul (WV.mul a b) c = WV.mul a (WV.mul b c) :=
  (WV.mul_assoc a b c).toEq

theorem add_comm_eq (a b : WV.witt) : WV.add a b = WV.add b a :=
  (WV.add_comm a b).toEq

theorem mul_comm_eq (a b : WV.witt) : WV.mul a b = WV.mul b a :=
  (WV.mul_comm a b).toEq

theorem fv_witt_eq (x : WV.witt) : WV.frobenius (WV.verschiebung x) = WV.timesP x :=
  (WV.fv_witt x).toEq

noncomputable def add_four_assoc (a b c d : WV.witt) :
    Path (WV.add (WV.add (WV.add a b) c) d)
         (WV.add a (WV.add b (WV.add c d))) :=
  Path.trans (WV.add_assoc (WV.add a b) c d)
             (WV.add_assoc a b (WV.add c d))

noncomputable def mul_four_assoc (a b c d : WV.witt) :
    Path (WV.mul (WV.mul (WV.mul a b) c) d)
         (WV.mul a (WV.mul b (WV.mul c d))) :=
  Path.trans (WV.mul_assoc (WV.mul a b) c d)
             (WV.mul_assoc a b (WV.mul c d))

noncomputable def zero_neutral_both (a : WV.witt) :
    Path (WV.add (WV.add WV.zero a) WV.zero) a :=
  Path.trans (WV.add_zero (WV.add WV.zero a)) (WV.zero_add a)

noncomputable def one_neutral_both (a : WV.witt) :
    Path (WV.mul (WV.mul WV.one a) WV.one) a :=
  Path.trans (WV.mul_one (WV.mul WV.one a)) (WV.one_mul a)

noncomputable def fv_twice (x : WV.witt) :
    Path (WV.frobenius (WV.verschiebung (WV.frobenius (WV.verschiebung x))))
      (WV.timesP (WV.timesP x)) :=
  Path.trans
    (congrArg (fun y => WV.frobenius (WV.verschiebung y)) (WV.fv_witt x))
    (WV.fv_witt _)

/-- Mathlib's `p`-typical Witt vectors. -/
noncomputable def ofPrime (p : Nat) [Fact p.Prime] (k : Type u) [CommRing k] :
    WittVectors k where
  p := p
  prime := Fact.out
  witt := WittVector p k
  add := (· + ·)
  mul := (· * ·)
  zero := 0
  one := 1
  neg := fun a => -a
  frobenius := WittVector.frobenius
  verschiebung := WittVector.verschiebung
  teichmuller := WittVector.teichmuller p
  add_assoc := fun a b c => Path.stepChain (_root_.add_assoc a b c)
  mul_assoc := fun a b c => Path.stepChain (_root_.mul_assoc a b c)
  add_zero := fun a => Path.stepChain (_root_.add_zero a)
  zero_add := fun a => Path.stepChain (_root_.zero_add a)
  mul_one := fun a => Path.stepChain (_root_.mul_one a)
  one_mul := fun a => Path.stepChain (_root_.one_mul a)
  add_comm := fun a b => Path.stepChain (_root_.add_comm a b)
  mul_comm := fun a b => Path.stepChain (_root_.mul_comm a b)
  neg_add := fun a => Path.stepChain (neg_add_cancel a)
  add_mul := fun a b c => Path.stepChain (_root_.add_mul a b c)
  frob_additive := fun a b => Path.stepChain (map_add _ a b)
  frob_mul := fun a b => Path.stepChain (map_mul _ a b)
  versch_additive := fun a b => Path.stepChain (map_add _ a b)
  versch_mul_frob := fun a b => Path.stepChain (WittVector.verschiebung_mul_frobenius a b)
  fv_witt := fun x => Path.stepChain (by
    rw [natMul_eq_mul, WittVector.frobenius_verschiebung])

/-- Over a nontrivial ring of characteristic `p`, `F(V(1)) = p` is not `1`, so `F V` is not
the identity. -/
theorem ofPrime_fv_ne (p : Nat) [Fact p.Prime] (k : Type u) [CommRing k] [CharP k p]
    [Nontrivial k] :
    (ofPrime p k).frobenius ((ofPrime p k).verschiebung (ofPrime p k).one) ≠
      (ofPrime p k).one := by
  intro h
  have h1 : (1 : WittVector p k) * (p : WittVector p k) = 1 :=
    (WittVector.frobenius_verschiebung (1 : WittVector p k)).symm.trans h
  have h2 := _root_.congrArg (WittVector.constantCoeff (p := p) (R := k)) h1
  simp at h2

end WittVectors

end Algebra
end Path
end ComputationalPaths
